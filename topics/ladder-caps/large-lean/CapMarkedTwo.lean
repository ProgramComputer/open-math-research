import CapPositiveCorrection
import CapFreeTwo
open CapPositiveCorrection CapMarkedGrowth LadderMark Polynomial
noncomputable section
namespace CapRationalEndpoint
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

private def q : Stage → ℝ
  | .before .empty => (311935104/458395)
  | .before .single => (90245376/91679)
  | .before .separate => (130790400/91679)
  | .before .joined => (345286656/458395)
  | .during .idle => (3588/49)
  | .during .active => (31928/245)
  | .during .joined => (10400/49)
  | .during .separate => (3536/49)
  | .after .empty => (477/250)
  | .after .single => (69/25)
  | .after .separate => 4
  | .after .joined => (264/125)

private theorem mark_two (n : ℕ) : (markedU (2 : ℝ) n).eval (3/2) ≤ (180674104000/1126826589)*(12291/1000)^(n+1) := by
  refine marked_bound (t := 2) (u := (3/2)) (L := (12291/1000)) (C := (180674104000/1126826589)) (by norm_num) (by norm_num) (by norm_num) q ?_ ?_ ?_ n
  · intro s
    cases s <;> rename_i i <;> cases i <;>
      norm_num [q, total, edge, stages, stepWeights, Stage.kind, Ordinary.kind, OpenMark.kind, table]
  · norm_num [q, total, edge, stages, startWeights, Stage.kind, Ordinary.kind, OpenMark.kind, initialTable]
  · intro s
    cases s <;> rename_i i <;> cases i <;>
      norm_num [q, total, edge, finishWeights, Stage.kind, Ordinary.kind, OpenMark.kind, terminalTable]

theorem capped_two {n s : ℕ} (hn : 107 ≤ n) (hs : 2*n ≤ s) :
    C_two*L_two^n ≤ (Six.poly s n).eval 2 := by
  cases n with
  | zero => omega
  | succ n =>
    apply capped_lower_from_weights (u := (3/2)) (L := (12291/1000)) (C := (180674104000/1126826589))
      (d := margin_two) hs hn (by norm_num) (by norm_num) (by norm_num [L_two])
      (by norm_num) (by norm_num)
    · norm_num [L_two]
    · norm_num [L_two, margin_two]
    · exact mark_two n
    · exact free_two (by omega)
#print axioms capped_two
end CapRationalEndpoint
