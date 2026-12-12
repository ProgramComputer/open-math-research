import CapPositiveCorrection
import CapFreeQuarter
open CapPositiveCorrection CapMarkedGrowth LadderMark Polynomial
noncomputable section
namespace CapRationalEndpoint
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

private def q : Stage → ℝ
  | .before .empty => (3326140800/3182257)
  | .before .single => (9695700432/15911285)
  | .before .separate => (5704331472/15911285)
  | .before .joined => (615336048/691795)
  | .during .idle => (2344383/23855)
  | .during .active => (675243/23855)
  | .during .joined => (1517400/4771)
  | .during .separate => (2056077/23855)
  | .after .empty => 1
  | .after .single => (583/1000)
  | .after .separate => (343/1000)
  | .after .joined => (851/1000)

private theorem mark_quarter (n : ℕ) : (markedU ((1/4) : ℝ) n).eval (9/8) ≤ (409753385100/1046962553)*(329/50)^(n+1) := by
  refine marked_bound (t := (1/4)) (u := (9/8)) (L := (329/50)) (C := (409753385100/1046962553)) (by norm_num) (by norm_num) (by norm_num) q ?_ ?_ ?_ n
  · intro s
    cases s <;> rename_i i <;> cases i <;>
      norm_num [q, total, edge, stages, stepWeights, Stage.kind, Ordinary.kind, OpenMark.kind, table]
  · norm_num [q, total, edge, stages, startWeights, Stage.kind, Ordinary.kind, OpenMark.kind, initialTable]
  · intro s
    cases s <;> rename_i i <;> cases i <;>
      norm_num [q, total, edge, finishWeights, Stage.kind, Ordinary.kind, OpenMark.kind, terminalTable]

theorem capped_quarter {n s : ℕ} (hn : 107 ≤ n) (hs : 2*n ≤ s) :
    C_quarter*L_quarter^n ≤ (Six.poly s n).eval (1/4) := by
  cases n with
  | zero => omega
  | succ n =>
    apply capped_lower_from_weights (u := (9/8)) (L := (329/50)) (C := (409753385100/1046962553))
      (d := margin_quarter) hs hn (by norm_num) (by norm_num) (by norm_num [L_quarter])
      (by norm_num) (by norm_num)
    · norm_num [L_quarter]
    · norm_num [L_quarter, margin_quarter]
    · exact mark_quarter n
    · exact free_quarter (by omega)
#print axioms capped_quarter
end CapRationalEndpoint
