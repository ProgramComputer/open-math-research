import CapPositiveCorrection
import CapFreeHalf
open CapPositiveCorrection CapMarkedGrowth LadderMark Polynomial
noncomputable section
namespace CapRationalEndpoint
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

private def q : Stage → ℝ
  | .before .empty => (32557275/106492)
  | .before .single => (954579303/4259680)
  | .before .separate => (699330267/4259680)
  | .before .joined => (1188991683/4259680)
  | .during .idle => (161355/2696)
  | .during .active => (21861/674)
  | .during .joined => (130125/674)
  | .during .separate => (38517/674)
  | .after .empty => 1
  | .after .single => (733/1000)
  | .after .separate => (537/1000)
  | .after .joined => (913/1000)

private theorem mark_half (n : ℕ) : (markedU ((1/2) : ℝ) n).eval (5/4) ≤ (2373655235/19488036)*(1647/200)^(n+1) := by
  refine marked_bound (t := (1/2)) (u := (5/4)) (L := (1647/200)) (C := (2373655235/19488036)) (by norm_num) (by norm_num) (by norm_num) q ?_ ?_ ?_ n
  · intro s
    cases s <;> rename_i i <;> cases i <;>
      norm_num [q, total, edge, stages, stepWeights, Stage.kind, Ordinary.kind, OpenMark.kind, table]
  · norm_num [q, total, edge, stages, startWeights, Stage.kind, Ordinary.kind, OpenMark.kind, initialTable]
  · intro s
    cases s <;> rename_i i <;> cases i <;>
      norm_num [q, total, edge, finishWeights, Stage.kind, Ordinary.kind, OpenMark.kind, terminalTable]

theorem capped_half {n s : ℕ} (hn : 107 ≤ n) (hs : 2*n ≤ s) :
    C_half*L_half^n ≤ (Six.poly s n).eval (1/2) := by
  cases n with
  | zero => omega
  | succ n =>
    apply capped_lower_from_weights (u := (5/4)) (L := (1647/200)) (C := (2373655235/19488036))
      (d := margin_half) hs hn (by norm_num) (by norm_num) (by norm_num [L_half])
      (by norm_num) (by norm_num)
    · norm_num [L_half]
    · norm_num [L_half, margin_half]
    · exact mark_half n
    · exact free_half (by omega)
#print axioms capped_half
end CapRationalEndpoint
