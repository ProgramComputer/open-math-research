"""Reconstruct the entire missing-fork decision from its finite certificates."""
import argparse
import json
from pathlib import Path
import shutil
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
PAW = HERE.parent / 'adaptive-missing-paw' / 'review'
sys.path.insert(0, str(PAW))
import geometry
from core import check_templates
from residual import catalogue, check_all


def compare_sites(cxx, scratch, name, missing, template_file):
    def compile_cpp(source, name, *flags):
        program = scratch / name
        subprocess.run([cxx, '-O3', '-std=c++20', *flags, str(source), '-o', str(program)], check=True)
        return program

    geometry.SHAPES[name] = missing
    _, _, _, _, permutations, _ = geometry.shape_data(name)
    mask = sum(1 << i for i, edge in enumerate(geometry.PAIRS) if edge in missing)
    domain, counts = geometry.column_domain(name)
    print('Canonical site domain:', counts, flush=True)
    singleton = compile_cpp(HERE / 'singleton.cpp', 'singleton', '-I',
                            str(HERE.parents[1] / 'book-four-eleven' / 'incidence'))
    data = ''.join(' '.join(map(str, r)) + '\n' for r in domain)
    output = subprocess.check_output([str(singleton), str(mask)], input=data, text=True)
    retained = [tuple(map(int, line.split())) for line in output.splitlines()]
    if len(retained) != len(set(retained)) or not set(retained) <= set(domain):
        raise ValueError('invalid singleton filter')
    print(f'{len(domain) - len(retained):,} single-center reductions, {len(retained):,} sites retained',
          flush=True)

    # Specialize the previously reviewed four-tip oracle to five tips in the
    # scratch directory. Its actual packing/cover expansion is preserved.
    local_source = scratch / 'local.cpp'
    shutil.copyfile(PAW / 'local.cpp', local_source)
    with (HERE / 'five-tip.patch').open('rb') as patch:
        subprocess.run(['patch', '-s', str(local_source)], stdin=patch, check=True)
    local = compile_cpp(local_source, 'local')
    site_input = scratch / 'sites.txt'
    site_input.write_text(output)
    core_file = scratch / 'cores.txt'
    absent = {(a + 2, b + 2) for a, b in missing}
    print('Verified core templates:', check_templates(template_file, core_file, absent), flush=True)
    pairs = compile_cpp(HERE / 'pairs.cpp', 'pairs')
    orders = scratch / 'orders.txt'
    orders.write_text(''.join(' '.join(map(str, p)) + '\n' for p in permutations))
    exceptions = scratch / 'exceptions.txt'
    pair_command = [str(pairs), '-', str(core_file), str(exceptions), str(orders)]
    with subprocess.Popen(pair_command, stdin=subprocess.PIPE) as pair_test, site_input.open() as sites:
        with subprocess.Popen([str(local), '--generate'], stdin=sites, stdout=subprocess.PIPE, text=True) as p:
            for row in retained:
                parts = tuple(map(int, p.stdout.readline().split()))
                if len(parts) != 1031 or parts[:7] != (*row, 0):
                    raise ValueError('missing or misaligned five-tip price row')
                pair_test.stdin.write(struct.pack('1024b', *parts[7:]))
            if p.stdout.readline() or p.wait() != 0:
                raise ValueError('unexpected output or failure in local recipe generation')
        pair_test.stdin.close()
        if pair_test.wait() != 0:
            raise ValueError('pair comparison failed')
    return retained, counts, exceptions


def check(cxx, scratch):
    retained, counts, exceptions = compare_sites(
        cxx, scratch, 'fork', ((0, 1), (0, 2), (0, 3), (3, 4)),
        HERE / 'certificates/core-templates.txt.gz')
    residual = catalogue(retained, exceptions)
    checked = check_all(residual)
    return dict(domain=counts, retained=len(retained), exceptional_orbits=len(residual),
                pivot_assignments=checked[0], pivot_conditions=checked[1])


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cxx', default='c++')
    args = parser.parse_args()
    with TemporaryDirectory(prefix='tuza-fork-') as directory:
        print(json.dumps(check(args.cxx, Path(directory)), sort_keys=True))
