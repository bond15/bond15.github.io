#!/usr/bin/env python3
"""Build the Fresh Parametricity proof map from committed sources.

Usage: python3 build.py /path/to/Fresh-Parametricity [--rev HEAD] [--output DIR]
The overview.html fragment beside this script uses <!-- excerpt: FILE#NAME -->,
@@REVISION@@ and @@SHORT@@. The default output is the site's published directory.
"""
import argparse
from collections import defaultdict
from dataclasses import dataclass
from html import escape
from pathlib import Path
import re
import subprocess
from urllib.parse import quote


HERE = Path(__file__).resolve().parent
PUBLISHED = HERE.parent.parent / '202d261f1d760d6d'
IDENT = r"[^\W\d][\w']*"
LEX = re.compile(r'\(\*|\*\)|--|"(?:[^"]|"")*"|' + IDENT)
DECL = re.compile(r'^\s*(?P<kind>(?:Combined\s+)?Scheme|Inductive|CoInductive|'
                  r'Fixpoint|CoFixpoint|Definition|Lemma|Theorem|Corollary|Example|'
                  r'Proposition|Fact|Remark|Ltac|Record|Class|with)\s+(?P<name>' + IDENT + ')')
CONSTRUCTOR = re.compile(r'^\s*\|\s*(' + IDENT + ')')
SIG_DECL = re.compile(r'^\s*(' + IDENT + r')\s*:')
INLINE_CTOR = re.compile(r'(?::=|\|)\s*(' + IDENT + ')')
EXCERPT = re.compile(r'<!--\s*excerpt:\s*(?P<file>[^#\s]+)#(?P<name>' + IDENT + r')\s*-->')
KEYWORDS = set('Definition Inductive CoInductive Fixpoint CoFixpoint Lemma Theorem Proof Qed '
               'Defined Type Prop Set forall exists match end with fun let in if then else '
               'as return where and Scheme Combined Require Import Export From Notation '
               'Reserved Ltac for Sort at level'.split())
TACTICS = set('apply eapply exact intros intro destruct induction inversion split constructor '
              'econstructor rewrite cbn reflexivity assumption congruence discriminate auto '
              'eauto f_equal subst specialize pose unfold simpl repeat'.split())


def git(repo, *args):
    return subprocess.check_output(['git', '-C', str(repo), *args])


def page_name(path):
    return path.replace('/', '.') + '.html'


@dataclass
class Source:
    path: str
    lines: list
    tokens: list
    code: list
    symbols: dict  # name -> (zero-based line, character column)


def read_source(path, text):
    """Mask comments and strings for indexing, and retain their exact spelling for display."""
    lines = text.splitlines(keepends=True)
    all_tokens, all_code, symbols = [], [], {}
    depth = 0
    inductive = False
    for number, line in enumerate(lines):
        tokens = []
        code = list(line)
        pos = 0
        while pos < len(line):
            if depth:
                start = pos
                while pos < len(line) and depth:
                    delimiter = re.search(r'\(\*|\*\)', line[pos:])
                    if not delimiter:
                        pos = len(line)
                        break
                    pos += delimiter.end()
                    depth += 1 if delimiter[0] == '(*' else -1
                tokens.append((start, pos, 'com'))
                continue
            token = LEX.search(line, pos)
            if not token:
                break
            start, pos = token.span()
            word = token[0]
            if word == '(*' and path.endswith('.v'):
                tokens.append((start, pos, 'com'))
                depth = 1
            elif word == '--' and path.endswith('.sig'):
                pos = len(line)
                tokens.append((start, pos, 'com'))
            elif word.startswith('"'):
                tokens.append((start, pos, 'str'))
            elif word[0].isidentifier():
                tokens.append((start, pos, 'word'))
        for start, end, kind in tokens:
            if kind != 'word':
                code[start:end] = ' ' * (end - start)
        mask = ''.join(code)
        if path.endswith('.sig'):
            declaration = SIG_DECL.match(mask)
            if declaration:
                symbols[declaration[1]] = (number, declaration.start(1))
        else:
            declaration = DECL.match(mask)
            if declaration:
                kind = declaration['kind']
                symbols[declaration['name']] = (number, declaration.start('name'))
                if kind != 'with':
                    inductive = kind in {'Inductive', 'CoInductive'}
                if inductive:
                    for ctor in INLINE_CTOR.finditer(mask):
                        symbols[ctor[1]] = (number, ctor.start(1))
            elif inductive:
                ctor = CONSTRUCTOR.match(mask)
                if ctor:
                    symbols[ctor[1]] = (number, ctor.start(1))
            if mask.rstrip().endswith('.'):
                inductive = False
        all_tokens.append(tokens)
        all_code.append(mask)
    return Source(path, lines, all_tokens, all_code, symbols)


def symbol_locations(sources):
    found = defaultdict(list)
    for source in sources.values():
        for name in source.symbols:
            found[name].append(source.path)
    return {name: paths[0] for name, paths in found.items() if len(paths) == 1}


def render_line(source, number, locations, *, excerpt=False):
    line = source.lines[number]
    parts = []
    pos = 0
    for start, end, kind in source.tokens[number]:
        parts.append(escape(line[pos:start]))
        word = line[start:end]
        label = escape(word)
        if kind == 'word':
            if source.symbols.get(word) == (number, start):
                anchor = '' if excerpt else f' id="{escape(word)}"'
                target = page_name(source.path) if excerpt else ''
                label = f'<a{anchor} class="def" href="{quote(target)}#{quote(word)}">{label}</a>'
            elif word in KEYWORDS or (source.path.endswith('.sig') and word == 'bind'):
                label = f'<span class="kw">{label}</span>'
            elif word in TACTICS:
                label = f'<span class="tac">{label}</span>'
            else:
                target = source.path if word in source.symbols else locations.get(word)
                if target:
                    label = f'<a class="ref" href="{quote(page_name(target))}#{quote(word)}">{label}</a>'
        else:
            label = f'<span class="{kind}">{label}</span>'
        parts.append(label)
        pos = end
    parts.append(escape(line[pos:]))
    return ''.join(parts)


def excerpt_html(source, name, locations):
    start, _ = source.symbols[name]
    next_line = min((line for line, _ in source.symbols.values() if line > start),
                    default=len(source.lines))
    end = start + 1
    if source.path.endswith('.v'):
        while end < next_line and not source.code[end - 1].rstrip().endswith('.'):
            if re.match(r'^\s*(Proof\b|where\b)', source.code[end]):
                break
            end += 1
    code = ''.join(render_line(source, i, locations, excerpt=True) for i in range(start, end))
    return '<pre>' + code.rstrip('\n') + '</pre>'


def document(title, body):
    return f'''<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>{escape(title)} · Fresh Parametricity</title><link rel="stylesheet" href="style.css"></head>
<body><nav><a href="index.html">Home</a><a href="modules.html">Modules</a></nav>
<main>{body}</main></body></html>
'''


def build(repo, revision, output):
    commit = git(repo, 'rev-parse', '--verify', '--end-of-options', revision + '^{commit}').decode().strip()
    paths = git(repo, 'ls-tree', '-rz', '--name-only', commit, '--', 'src').decode().split('\0')
    sources = {}
    for path in filter(lambda p: p.endswith(('.v', '.sig')), paths):
        relative = path.removeprefix('src/')
        sources[relative] = read_source(relative, git(repo, 'show', f'{commit}:{path}').decode())
    if not sources:
        raise ValueError(f'No Rocq or Autosubst sources at {commit}')
    if len({page_name(path) for path in sources}) != len(sources):
        raise ValueError('Two source paths would generate the same page name.')
    locations = symbol_locations(sources)

    def expand(match):
        path, name = match['file'].removeprefix('src/'), match['name']
        if path not in sources or name not in sources[path].symbols:
            raise ValueError(f'Unknown excerpt {path}#{name} at {commit}')
        return excerpt_html(sources[path], name, locations)

    overview = (HERE / 'overview.html').read_text(encoding='utf-8')
    overview = EXCERPT.sub(expand, overview)
    if '<!-- excerpt:' in overview:
        raise ValueError('Invalid excerpt marker in overview.html')
    overview = overview.replace('@@REVISION@@', commit).replace('@@SHORT@@', commit[:7])
    pages = {'index.html': document('Proof map', overview)}
    items = []
    for path, source in sources.items():
        items.append(f'<li><a href="{quote(page_name(path))}">src/{escape(path)}</a></li>')
        code = []
        for i in range(len(source.lines)):
            line_id = f'L{i+1}'
            code.append(f'<span class="ln" id="{line_id}"><a href="#{line_id}">{i+1}</a></span>')
            code.append(render_line(source, i, locations))
        heading = f'<h1>src/{escape(path)}</h1>'
        pages[page_name(path)] = document(path, heading + '<pre class="src">' + ''.join(code) + '</pre>')
    pages['modules.html'] = document('Modules', '<h1>Modules</h1><ul>' + ''.join(items) + '</ul>')
    output.mkdir(parents=True, exist_ok=True)
    if output.resolve() != PUBLISHED.resolve():
        (output / 'style.css').write_bytes((PUBLISHED / 'style.css').read_bytes())
    for name, content in pages.items():
        (output / name).write_text(content, encoding='utf-8')
    print(f'Generated {len(pages)} pages from {commit}.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source_checkout', type=Path)
    parser.add_argument('--rev', default='HEAD')
    parser.add_argument('--output', type=Path, default=PUBLISHED)
    args = parser.parse_args()
    build(args.source_checkout, args.rev, args.output)
