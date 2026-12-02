#!/usr/bin/env python3
"""Check the selected Tuza package's hashes, local links and source dependencies."""
import ast
from hashlib import sha256
import json
from pathlib import Path
import re
import sys


def main():
    here = Path(__file__).resolve().parent
    root = here.parents[2]
    record = json.loads((here.parent / 'verification.json').read_text())
    entries = record['package_sha256']
    assert 'README.md' not in entries, 'root index must not be frozen by the topic manifest'
    assert '(topics/tuza/book-four-eleven/README.md)' in (root / 'README.md').read_text(), 'missing result-folder index link'
    for name, digest in entries.items():
        path = root / name
        assert path.is_file(), f'missing package file: {name}'
        assert sha256(path.read_bytes()).hexdigest() == digest, f'changed package file: {name}'
    for name in entries:
        path = root / name
        if path.suffix == '.md' and name != 'README.md':
            for target in re.findall(r'\[[^\]]*\]\(([^)]+)\)', path.read_text()):
                target = target.strip('<>')
                if target.startswith(('https:', 'http:', 'mailto:', '#')):
                    continue
                link = (path.parent / target.split('#', 1)[0]).resolve()
                assert link.is_relative_to(root) and link.exists(), f'broken local link: {name}: {target}'
        if path.suffix in ('.cpp', '.hpp'):
            for target in re.findall(r'^\s*#include\s+"([^"]+)"', path.read_text(), re.M):
                assert (path.parent / target).is_file(), f'missing C++ include: {name}: {target}'
        if path.suffix == '.py':
            tree = ast.parse(path.read_text(), filename=name)
            for node in ast.walk(tree):
                imports = ([node.module] if isinstance(node, ast.ImportFrom) else
                           [alias.name for alias in node.names] if isinstance(node, ast.Import) else [])
                for module in imports:
                    if not module:
                        continue
                    first = module.split('.')[0]
                    if first in sys.stdlib_module_names or first == '__future__':
                        continue
                    candidates = [path.parent / (first + '.py'), root / 'topics/tuza/code' / (first + '.py')]
                    assert any(p.is_file() for p in candidates), f'unavailable Python module: {name}: {module}'
    for name in record['required_runtime_paths']:
        assert (root / name).is_file(), f'missing runtime input: {name}'
    assert record['formal_verification'] == {'Lean': 'None', 'Rocq': 'None'}
    print(json.dumps({'status': 'selected dependency closure passed', 'files': len(entries),
                      'antecedent_commit': record['antecedent_commit'],
                      'formal_verification': record['formal_verification']}, indent=2))


if __name__ == '__main__':
    main()
