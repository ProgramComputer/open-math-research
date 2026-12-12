"""Recompute all contact classes and cross-check them with the independent census."""
from gzip import decompress
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import subprocess
import sys

if not __debug__:
    raise RuntimeError("Run with Python assertions enabled")

here = Path(__file__).resolve().parent
review = here / 'independent'
python = [sys.executable, '-B']

def run(*args, cwd):
    return subprocess.run(list(args), cwd=cwd, check=True, capture_output=True).stdout

with TemporaryDirectory() as location:
    work = Path(location)
    summary = run(*python, here / 'pages.py', cwd=work)
    if summary != (here / 'summary.json').read_bytes():
        raise ValueError('contact census summary differs')
    if (work / 'classes.jsonl').read_bytes() != decompress((here / 'classes.jsonl.gz').read_bytes()):
        raise ValueError('per-pattern decisions differ')
    print(summary.decode(), end='')
    run(os.environ.get('CXX','c++'), '-std=c++17', '-O2', review / 'census.cpp', '-o',work / 'census', cwd=work)
    runs = [
        run(work / 'census', '--dump', 'orbits.txt', cwd=work),
        run(work / 'census', '--repeat-triples', cwd=work),
        run(*python, review / 'compare.py', 'orbits.txt', 'classes.jsonl', cwd=work),
    ]
    output = b''.join(runs)
    if output != (review / 'census.txt').read_bytes():
        raise ValueError('independent census or comparison differs')
    print(output.decode(), end='')
    print(run(*python, review / 'check.py', cwd=review).decode(),end='')
    print(run(*python, here / 'shared-vertex/check.py', cwd=work).decode(),end='')
    print(run(*python, here / 'shared-vertex/independent.py', cwd=work).decode(),end='')
