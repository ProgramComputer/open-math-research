"""Reify the mixed projection partition using the Fourier and occupation leaves."""
from argparse import ArgumentParser
from pathlib import Path
import json
from math import isqrt

from check_boxes import BANDS, HERE, Region, build, checked_slabs


def tuple_code(region):
    return '⟨' + ','.join(str(x) for x in (
        region.first, region.last, region.k_lo, region.k_hi, region.s2_lo, region.s2_hi,
    )) + '⟩'


def box_arguments(region, aspect):
    return f'(b:={tuple_code(region)}) (aspect:={aspect})'


def tight_box(region, aspect):
    return Region(max(region.first, aspect*region.k_lo),
                  min(region.last, (aspect+1)*region.k_hi-1),
                  region.k_lo, region.k_hi, region.s2_lo, region.s2_hi)


def slab_namespace(name):
    if name == 'ProjectionSlab10':
        return 'OpenMathResearch.LongCycleExcedances.OccupationCertificate.ProjectionTen'
    if name.startswith('OccupationSlab'):
        number = int(name.removeprefix('OccupationSlab'))
        return f'OpenMathResearch.LongCycleExcedances.OccupationCertificate.Row{number:03}'
    raise ValueError(f'Unknown occupation slab {name}')


def prove_leaf(node, region, aspect, ordinal, slab_modules):
    case = node['case']
    args = box_arguments(region, aspect)
    if case == 'fourier':
        return f'(Projection{aspect}Fourier.leaf{ordinal:03} frequency)'
    if case == 'empty_size':
        return f'(ProjectionBox.sound_empty_size {args} (by decide +kernel))'
    if case == 'empty_phase':
        return f'(ProjectionBox.sound_empty_phase {args} (by decide +kernel))'
    if case == 'before_middle':
        rank = node['rank_floor'] - 1
        return (f'(ProjectionBox.sound_before_middle {args} (r:={rank}) '
                '(by decide +kernel) (by decide +kernel))')
    if case == 'occupation':
        name = node['slab']
        slab_modules.add(name)
        return (f'(ProjectionBox.sound_occupation {args} {slab_namespace(name)}.certificate '
                'rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel))')
    raise ValueError(f'Unresolved projection leaf {ordinal}: {case}')


def split_regions(region, kind, cut):
    a,b = region.first,region.last
    c,d = region.k_lo,region.k_hi
    e,f = region.s2_lo,region.s2_hi
    if kind == 'cutoff':
        return Region(a,b,c,cut,e,f), Region(a,b,cut+1,d,e,f)
    if kind == 'height':
        return Region(a,b,c,d,e,cut), Region(a,b,c,d,cut,f)
    if kind == 'size':
        return Region(a,cut,c,d,e,f), Region(cut+1,b,c,d,e,f)
    raise ValueError(f'Unknown projection split {kind}')


def emit_aspect(output, aspect, root, tree):
    ordinal = 0
    slab_modules = set()

    def prove(node, region, depth):
        nonlocal ordinal
        tight = tight_box(region, aspect)
        indent = ' '*depth
        if 'case' in node:
            if node['bounds'] != region.__dict__:
                raise ValueError(f'Leaf {ordinal} bounds disagree with its parent path')
            proof = prove_leaf(node, tight, aspect, ordinal, slab_modules)
            ordinal += 1
        else:
            kind = node['split']
            cut = node['at']
            left,right = split_regions(tight,kind,cut)
            lproof = prove(node['children'][0],left,depth+2)
            rproof = prove(node['children'][1],right,depth+2)
            proof = (f'(ProjectionBox.sound_split_{kind} {box_arguments(tight,aspect)} (m:={cut})'
                     f'\n{indent}{lproof}\n{indent}{rproof})')
        if region == tight:
            return proof
        return f'(ProjectionBox.sound_of_tighten {box_arguments(region,aspect)}\n{indent}{proof})'

    proof = prove(tree,root,4)
    header = ['import ProjectionBoxLeaves', f'import Projection{aspect}Fourier',
              *(f'import {name}' for name in sorted(slab_modules))]
    source = header + ['', 'set_option autoImplicit false', 'set_option maxHeartbeats 0',
                       'set_option maxRecDepth 60000', '', 'namespace RepositoryQuotientAudit',
                       'open OpenMathResearch.LongCycleExcedances.RationalAmplitude', '',
                       f'theorem projection{aspect}_sound (frequency : AllFrequencies) :',
                       f'    ProjectionBox.Sound {tuple_code(root)} {aspect} := by',
                       f'  exact {proof}', '', f'#print axioms projection{aspect}_sound',
                       'end RepositoryQuotientAudit', '']
    (output/f'Projection{aspect}Dispatch.lean').write_text('\n'.join(source))
    print(aspect, ordinal, 'leaves')


def generate(output, trees=None):
    output.mkdir(parents=True,exist_ok=True)
    rows=json.loads((HERE/'occupation-slabs.json').read_text())
    for aspect,(maximum,a,b) in BANDS.items():
        height=1+isqrt(484*(maximum-1)//49)
        root=Region(1000,maximum,a,b,0,2*height)
        if trees is None:
            tree=build(root,aspect,checked_slabs(rows,aspect))
        else:
            tree=json.loads((trees/f'aspect-{aspect}.json').read_bytes())
        emit_aspect(output,aspect,root,tree)
    (output/"ProjectionAllDispatch.lean").write_text(
        "".join(f"import Projection{aspect}Dispatch\n" for aspect in BANDS))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    parser.add_argument('--trees',type=Path,help='reuse the exact partition from check_boxes.py')
    args=parser.parse_args()
    generate(args.output,args.trees)


if __name__ == '__main__':
    main()
