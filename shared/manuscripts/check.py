#!/usr/bin/env python3
"""Check a clean TeX build, its published PDF, citation targets and reviewed scope."""
import argparse
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import urllib.parse

ROOT = Path(__file__).resolve().parents[2]
EPOCH = "1797897600"  # 2026-12-22 00:00 UTC
INPUT = re.compile(r'\\(?:input|include)\s*\{([^{}]+)\}')
URL = re.compile(r'\\(?:href|url)\s*\{(https?://[^}]+)\}')
ERROR = re.compile(r'undefined (?:references|citations)|(?:Citation|Reference).*undefined|'
                   r'multiply defined|Missing character|Overfull \\[hv]box|'
                   r'Rerun to get cross-references|No file .*\.bbl', re.I)


def require(test, message):
    if not test:
        raise ValueError(message)


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def inventory():
    rows = re.findall(r'^\| \[[^\]]+\]\(([^)]+/README\.md)\)', (ROOT / 'README.md').read_text(), re.M)
    counts = {'tex': 0, 'pdf': 0}
    for rank, rel in enumerate(rows, 1):
        doc = ROOT / rel
        targets = re.findall(r'\]\((?!\w+://)([^)#]+\.(?:tex|pdf))(?:#[^)]*)?\)', doc.read_text())
        for ext in counts:
            counts[ext] += any(name.endswith('.' + ext) for name in targets)
        print(rank, rel, ', '.join(targets) or 'no local manuscript links')
        for name in targets:
            require((doc.parent / name).is_file(), f'{doc}: missing {name}')
    print(len(rows), 'ranked rows with', counts, 'local format links')


def sources(paper):
    files = {}
    def visit(p):
        if p in files:
            return
        require(p.is_relative_to(paper.parent) and p.is_file(), f'missing or nonlocal input {p}')
        files[p] = p.read_text()
        for name in INPUT.findall(re.sub(r'(?m)(?<!\\)%.*$', '', files[p])):
            child = paper.parent / name
            visit((child if child.suffix else child.with_suffix('.tex')).resolve())
    visit(paper)
    return files


def target(url):
    """Check immutable repository paths from Git when possible, otherwise use HTTPS."""
    url = re.sub(r'\\([#%&_])', r'\1', url)
    parts = urllib.parse.urlsplit(url)
    loc = re.fullmatch(r'/ProgramComputer/open-math-research/(?:blob|tree)/([0-9a-f]{40})/(.+)', parts.path)
    if loc and parts.netloc == 'github.com' and not parts.fragment:
        revision, name = loc.groups()
        def exists(obj):
            return subprocess.run(['git', 'cat-file', '-e', obj], cwd=ROOT,
                                  stderr=subprocess.DEVNULL).returncode == 0
        if exists(revision):
            return ('git' if exists(revision + ':' + urllib.parse.unquote(name)) else 'FAILED'), url
    proc = subprocess.run(['curl', '-sSL', '--max-time', '35', '--retry', '2', '--proto', '=https',
                           '-A', 'OpenMathResearch/1.0 (manuscript citation check)',
                           '-w', '\n%{http_code}', url], capture_output=True)
    body, _, status = proc.stdout.rpartition(b'\n')
    if proc.returncode or status[:1] != b'2':
        return 'inspect HTTP ' + status.decode(errors='replace'), url
    if parts.fragment and parts.netloc.endswith('symmetricfunctions.com'):
        if not re.search(r'(id|name)=["\']' + re.escape(parts.fragment) + r'["\']', body.decode(errors='replace')):
            return 'FAILED anchor', url
    return 'HTTP ' + status.decode(), url


def check(paper, args):
    files = sources(paper)
    body = '\n'.join(files.values())
    pdf = paper.with_suffix('.pdf')
    record = paper.with_suffix('.review.json')
    if args.links:
        with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
            results = list(pool.map(target, sorted(set(URL.findall(body)))))
        for status, url in results:
            print(status, url)
        require(all(s in ('git', 'HTTP 200') for s, _ in results),
                'Unconfirmed links need individual inspection. An access error does not establish a dead link.')
    if args.build or args.write:
        with tempfile.TemporaryDirectory() as tmp:
            for p in files:
                path = Path(tmp) / p.relative_to(paper.parent)
                path.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(p, path)
            r = subprocess.run(['tectonic', '--keep-logs', paper.name], cwd=tmp,
                               env=dict(os.environ, SOURCE_DATE_EPOCH=EPOCH), capture_output=True, text=True)
            require(r.returncode == 0, r.stdout + r.stderr)
            log = (Path(tmp) / paper.with_suffix('.log').name).read_text(errors='replace')
            errors = [line for line in log.splitlines() if ERROR.search(line)]
            require(not errors, (paper, errors))
            output = Path(tmp) / pdf.name
            if args.write:
                shutil.copyfile(output, pdf)
            require(output.read_bytes() == pdf.read_bytes(),
                    f'{pdf} differs from clean output. Check Tectonic, bundle and inputs before replacing it.')
    if args.write:
        print('Built', pdf)
        return
    info = json.loads(record.read_text())
    for term in info['required']:
        require(term in body, f'{paper}: missing reviewed text {term!r}')
    for term in info['excluded']:
        require(term.casefold() not in body.casefold(), f'{paper}: obsolete text {term!r}')
    for item in info['records']:
        doc = paper.parent / item
        require(digest(doc) == info['records'][item],
                f'{doc} changed. Recheck attribution, scope and verification against the manuscript.')
    for doc in info['landing']:
        page = paper.parent / doc
        links = {(page.parent / v).resolve() for v in re.findall(r'\]\(([^)#]+)', page.read_text())}
        require({paper, pdf} <= links, f'{page} must link both formats')
    observed = {str(p.relative_to(paper.parent)): digest(p) for p in [*files, pdf]}
    require(observed == info['files'], f'{paper}: changes since layout and source review')
    print('PASS', paper.relative_to(ROOT), len(files), 'TeX inputs including the root')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('papers', nargs='*', type=Path)
    parser.add_argument('--inventory', action='store_true')
    parser.add_argument('--build', action='store_true', help='compare with a clean Tectonic build')
    parser.add_argument('--write', action='store_true', help='replace PDF from clean build before review')
    parser.add_argument('--links', action='store_true', help='also test TeX bibliography and external links')
    args = parser.parse_args()
    if args.write and not args.papers:
        parser.error('--write requires an explicit TeX file')
    if args.inventory:
        inventory()
    elif not args.papers:
        records = sorted((ROOT / 'topics').rglob('*.review.json'))
        args.papers = [p.with_suffix('').with_suffix('.tex') for p in records]
        require(args.papers, 'No reviewed manuscripts found')
    for paper in args.papers:
        check(paper.resolve(), args)
