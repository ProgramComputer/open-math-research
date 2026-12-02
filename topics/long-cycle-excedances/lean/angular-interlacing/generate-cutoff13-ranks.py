"""Generate the exact rank check on the 239 authenticated cutoff-thirteen gaps."""

import argparse
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
ARCHIVE = runpy.run_path(str(HERE.parent / "intermediate-sign-reflection/generate.py"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    output = parser.parse_args().output
    rows = ARCHIVE["read_cutoff"](13)
    entries = ",\n".join(
        f"  ⟨{n}, 13, {j}, ⟨{a}, {ae}⟩, ⟨{b}, {be}⟩⟩"
        for n, records in sorted(rows.items()) for j, a, ae, b, be in records
    )
    output.write_text(f"""import Cutoff13Entrance

set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace CheckedArchiveRanks
open WitnessLedger RepositoryQuotientAudit OpenMathResearch.LongCycleExcedances

def cutoff13Gaps : List Gap := [
{entries}]

def cutoff13GapsAt (n : ℕ) : List Gap :=
  cutoff13Gaps.filter fun gap => decide (gap.n = n)

private theorem all_rank_checks : ∀ i : Fin 9,
    rankIntervalCheck 13 (251+i.val) 6 (cutoff13Entrance (251+i.val))
      (cutoff13GapsAt (251+i.val)) = true := by decide +kernel

theorem cutoff13_archive_ranks {{n : ℕ}} (first : 251 ≤ n) (last : n ≤ 259) :
    rankIntervalCheck 13 n (uniformJoinRank n + 1) (cutoff13Entrance n)
      (cutoff13GapsAt n) = true := by
  rw [cutoff13_first_middle_rank first last]
  have h := all_rank_checks ⟨n-251,by omega⟩
  simpa only [show 251+(n-251) = n by omega] using h

#print axioms cutoff13_archive_ranks
end CheckedArchiveRanks
""")


if __name__ == "__main__":
    main()
