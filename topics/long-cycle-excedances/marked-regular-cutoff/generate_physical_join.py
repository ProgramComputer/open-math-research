"""Attach the original signed intervals and their physical entrances at a fixed cutoff."""

import argparse
from bisect import bisect_right
from collections import defaultdict
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import runpy

from check_phase_entrances import first_rank
from check_physical_phases import entrances
from generate_physical_windows import GEN, HERE, PHYSICAL_SHA, selected_archive


GRID = runpy.run_path(str(HERE.parent / "lean/angular-interlacing/check-log-grid.py"))


def group_fences(records):
    bits = GRID["BITS"]
    unit = 1 << bits
    bounds = {}
    for n, j, a, ae, b, be in records:
        if not (0 <= ae <= bits and 0 <= be <= bits and 0 < (a << (bits-ae)) < (b << (bits-be)) < unit):
            raise ValueError((n,j,a,ae,b,be))
        lower = bounds.setdefault(Fraction(j,n), [0,unit])
        upper = bounds.setdefault(Fraction(j+1,n), [0,unit])
        lower[1] = min(lower[1], a << (bits-ae))
        upper[0] = max(upper[0], b << (bits-be))
    fences = {key: GRID["fence"](key,*value) for key,value in sorted(bounds.items())}
    for n,j,a,ae,b,be in records:
        lo = fences[Fraction(j,n)]
        hi = fences[Fraction(j+1,n)]
        if not (lo[0]*n == j*lo[1] and hi[0]*n == (j+1)*hi[1]
                and lo[6]*2**ae <= a*2**lo[7] and b*2**hi[5] <= hi[4]*2**be):
            raise ValueError(f"Angular fences do not contain the gap in its phase cell at {(n,j)}")
    return fences


def write(output, cutoff, work, tasks, *, high=False, row_ids=None, module_prefix=None):
    output.mkdir(parents=True,exist_ok=True)
    records = list(GEN["endpoint_groups"](work,64))
    if not tasks:
        raise ValueError("No root lists to certify")
    starts = [chunk[0][0] for chunk in records]
    if not starts:
        if any(first_rank(n) != e for n,e,_ in tasks):
            raise ValueError("An empty sign ledger cannot cover a positive rank interval")
        starts = [min(n for n,_,_ in tasks)]
        records = [[]]
    tasks_at = defaultdict(list)
    for n,e,v in tasks:
        position = max(0,bisect_right(starts,n)-1)
        tasks_at[starts[position]].append((n,e,v))
    prefix = (module_prefix or ("HighPhysicalCutoff" if high else "PhysicalLedgerCutoff")) + str(cutoff)
    namespace = f"RepositoryQuotientAudit.{prefix}"
    predicate = "t.checkRegion OccupationCertificate.highPhysicalRegion" if high else "t.OK"
    lemma = "original_interlacing_of_high_physical_task" if high else "original_interlacing_of_physical_task"
    support = "HighPhysicalRegion" if high else "OriginalPhysicalLedger"
    opts = "set_option maxRecDepth 20000\nset_option maxHeartbeats 0\n"
    opens = ("open RepositoryQuotientAudit OpenMathResearch.LongCycleExcedances WitnessLedger\n"
             "open LongCycles LongCycleFinite\n")
    hashes = {}
    def module(name, imports, body):
        data = ("".join(f"import {m}\n" for m in imports)+"\n"+opts+
                f"namespace {namespace}\n"+opens+body+f"\nend {namespace}\n").encode()
        (output/f"{name}.lean").write_bytes(data)
        hashes[name] = sha256(data).hexdigest()

    if row_ids is not None:
        ids = sorted(set(row_ids))
        if not ids or any(type(i) != int or i < 0 for i in ids):
            raise ValueError("Expected a nonempty set of numeric slab IDs")
        support = prefix+"Slabs"
        inputs = ["CertifiedPhysicalRows"]+[f"OccupationSlab{i:03d}" for i in ids]
        rows = ",".join(f"⟨Row{i:03d}.slab,Row{i:03d}.certificate⟩" for i in ids)
        module(support,inputs,"open OccupationCertificate\n"+
               f"def checkedSlabs : List (Sigma SlabCertificate) := [{rows}]\n")
        predicate = "t.checkRegion (certifiedPhysicalRegion checkedSlabs)"
        lemma = "original_interlacing_of_certified_rows checkedSlabs"

    modules=[]
    for n,group in zip(starts,records):
        fences = group_fences(group)
        index = {a:i for i,a in enumerate(fences)}
        fence_code = "\n".join(f"private def fence{i} : AngularFence := ⟨{','.join(map(str,value))}⟩"
                               for i,value in enumerate(fences.values()))
        pairs = ",\n  ".join(f"(fence{index[Fraction(j,m)]},fence{index[Fraction(j+1,m)]})"
                            for m,j,*_ in group)
        task_code = ",\n  ".join(f"⟨{m},{e},{v}⟩" for m,e,v in tasks_at[n])
        if any([g[1] for g in group if g[0]==m] != list(range(first_rank(m),e)) for m,e,_ in tasks_at[n]):
            raise ValueError(f"Incomplete rank list in group {n}")
        if len(starts)==1:
            member_proof="exact hg"
        else:
            member_proof=(f"change g ∈ ledgerTasks{n}.map Prod.fst at hg\n"
                          "    simp only [ledgerGaps,ledgerTasks,List.map_append,List.mem_append]\n"
                          "    tauto")
        name=prefix+f"Located{n}"
        modules.append(name)
        if not group:
            module(name,[support],f"""
def tasks{n} : List PhysicalLedgerTask := [
  {task_code}]

private theorem checked : tasks{n}.all (fun t => {predicate} {cutoff} [])=true := by decide +kernel

theorem original_block{n} (t : PhysicalLedgerTask) (ht : t ∈ tasks{n}) :
    StrictNegativeInterlacing (enumerator t.n {cutoff}).divX (enumerator (t.n+1) {cutoff}).divX (t.n-2) ∧
      WeakRealInterlacing (enumerator t.n {cutoff}) (enumerator (t.n+1) {cutoff}) := by
  apply {lemma} {cutoff} t [] (List.all_eq_true.mp checked t ht)
  all_goals intro g hg; simp at hg

#print axioms original_block{n}
""")
            continue
        module(name,[prefix+"Original",support],f"""
{fence_code}

private def witnesses : List (AngularFence × AngularFence) := [
  {pairs}]

private def blockGaps := ledgerTasks{n}.map Prod.fst
def tasks{n} : List PhysicalLedgerTask := [
  {task_code}]

private theorem located : angularGapTable blockGaps witnesses=true := by decide +kernel
private theorem checked : tasks{n}.all (fun t => {predicate} {cutoff} blockGaps)=true := by decide +kernel

theorem original_block{n} (t : PhysicalLedgerTask) (ht : t ∈ tasks{n}) :
    StrictNegativeInterlacing (enumerator t.n {cutoff}).divX (enumerator (t.n+1) {cutoff}).divX (t.n-2) ∧
      WeakRealInterlacing (enumerator t.n {cutoff}) (enumerator (t.n+1) {cutoff}) := by
  apply {lemma} {cutoff} t blockGaps (List.all_eq_true.mp checked t ht)
  · exact fun _ hg => originalGapPlacement_of_table located hg
  · intro g hg
    have mem : g ∈ ledgerGaps := by
      {member_proof.replace(chr(10),chr(10)+'  ')}
    exact (ledgerOriginalSigns g mem).2

#print axioms original_block{n}
""")
    joined=f"tasks{starts[-1]}"
    combined=f"original_block{starts[-1]}"
    for n in reversed(starts[:-1]):
        joined=f"tasks{n} ++ ({joined})"
        combined=f"appendBlocks original_block{n} ({combined})"
    helper=""
    if len(starts)==1:
        proof=f"  exact original_block{starts[0]} t ht"
    else:
        helper=f"""
private def ValidBlock (rows : List PhysicalLedgerTask) : Prop :=
  ∀ t ∈ rows, StrictNegativeInterlacing (enumerator t.n {cutoff}).divX
    (enumerator (t.n+1) {cutoff}).divX (t.n-2) ∧
    WeakRealInterlacing (enumerator t.n {cutoff}) (enumerator (t.n+1) {cutoff})

private theorem appendBlocks {{xs ys : List PhysicalLedgerTask}}
    (left : ValidBlock xs) (right : ValidBlock ys) : ValidBlock (xs ++ ys) := by
  intro t ht
  obtain h | h := List.mem_append.mp ht
  · exact left t h
  · exact right t h
"""
        proof=f"  exact ({combined}) t ht"
    ranges = []
    for n,_,_ in tasks:
        if ranges and n <= ranges[-1][1]:
            raise ValueError("The lower sizes must be strictly increasing")
        if ranges and n == ranges[-1][1]+1:
            ranges[-1] = ranges[-1][0], n
        else:
            ranges.append((n,n))
    interval_list = " ++ ".join(f"List.range' {lo} {hi-lo+1}" for lo,hi in ranges)
    domain = " ∨ ".join(f"({lo} ≤ n ∧ n ≤ {hi})" for lo,hi in ranges)
    membership = "List.mem_range'_1" if len(ranges)==1 else "List.mem_append,List.mem_range'_1"
    module(prefix+"RootLists",modules,f"""
def allTasks : List PhysicalLedgerTask := {joined}
def lowerSizes : List ℕ := allTasks.map PhysicalLedgerTask.n
{helper}
theorem original_selected_pair (n : ℕ) (hn : n ∈ lowerSizes) :
    StrictNegativeInterlacing (enumerator n {cutoff}).divX (enumerator (n+1) {cutoff}).divX (n-2) ∧
      WeakRealInterlacing (enumerator n {cutoff}) (enumerator (n+1) {cutoff}) := by
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hn
{proof}

private theorem lowerSizes_exact : lowerSizes = {interval_list} := by decide +kernel

theorem original_interlacing_in_ranges (n : ℕ) (hn : {domain}) :
    StrictNegativeInterlacing (enumerator n {cutoff}).divX (enumerator (n+1) {cutoff}).divX (n-2) ∧
      WeakRealInterlacing (enumerator n {cutoff}) (enumerator (n+1) {cutoff}) := by
  apply original_selected_pair
  rw [lowerSizes_exact]
  simp only [{membership}]
  omega

#print axioms original_selected_pair
#print axioms original_interlacing_in_ranges
""")
    (output/"join-hashes.json").write_text(json.dumps(hashes,sort_keys=True,indent=2)+"\n")
    return len(tasks),sum(map(len,records)),len(modules)



def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cutoff",type=int,required=True)
    parser.add_argument("--output",type=Path,required=True)
    args=parser.parse_args()
    data=(HERE/"occupancy-physical-results.json").read_bytes()
    if sha256(data).hexdigest()!=PHYSICAL_SHA:
        raise ValueError("Unexpected input slabs")
    tasks=[(n,e,v) for n,k,_,_,e,v,_ in entrances(json.loads(data)["slabs"]) if k==args.cutoff]
    work=selected_archive()
    if args.cutoff not in work:
        parser.error("This cutoff is outside the physical-window range")
    print("original pairs, lower windows, sign groups:",*write(args.output,args.cutoff,work[args.cutoff],tasks))


if __name__=="__main__":
    main()
