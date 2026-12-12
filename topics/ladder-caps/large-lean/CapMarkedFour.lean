import CapPositiveCorrection
import CapFreeFour
open CapPositiveCorrection CapMarkedGrowth LadderMark Polynomial
noncomputable section
namespace CapRationalEndpoint
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

private def q : Stage → ℝ
  | .before .empty => (11604658048/8336741)
  | .before .single => (24706691328/8336741)
  | .before .separate => (374343808000/58357187)
  | .before .joined => (98826765312/58357187)
  | .during .idle => (12591424/112355)
  | .during .active => (7724800/22471)
  | .during .joined => (34027744/112355)
  | .during .separate => (2587808/22471)
  | .after .empty => (434/125)
  | .after .single => (924/125)
  | .after .separate => 16
  | .after .joined => (528/125)

private theorem mark_four (n : ℕ) : (markedU (4 : ℝ) n).eval (7/4) ≤ (46157879636800/202674510451)*(3473/200)^(n+1) := by
  refine marked_bound (t := 4) (u := (7/4)) (L := (3473/200)) (C := (46157879636800/202674510451)) (by norm_num) (by norm_num) (by norm_num) q ?_ ?_ ?_ n
  · intro s
    cases s <;> rename_i i <;> cases i <;>
      norm_num [q, total, edge, stages, stepWeights, Stage.kind, Ordinary.kind, OpenMark.kind, table]
  · norm_num [q, total, edge, stages, startWeights, Stage.kind, Ordinary.kind, OpenMark.kind, initialTable]
  · intro s
    cases s <;> rename_i i <;> cases i <;>
      norm_num [q, total, edge, finishWeights, Stage.kind, Ordinary.kind, OpenMark.kind, terminalTable]

theorem capped_four {n s : ℕ} (hn : 107 ≤ n) (hs : 2*n ≤ s) :
    C_four*L_four^n ≤ (Six.poly s n).eval 4 := by
  cases n with
  | zero => omega
  | succ n =>
    apply capped_lower_from_weights (u := (7/4)) (L := (3473/200)) (C := (46157879636800/202674510451))
      (d := margin_four) hs hn (by norm_num) (by norm_num) (by norm_num [L_four])
      (by norm_num) (by norm_num)
    · norm_num [L_four]
    · norm_num [L_four, margin_four]
    · exact mark_four n
    · exact free_four (by omega)
#print axioms capped_four
end CapRationalEndpoint
