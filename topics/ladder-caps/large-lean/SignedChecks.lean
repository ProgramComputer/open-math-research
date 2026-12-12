import SignedScore

noncomputable section
open scoped Classical

namespace SignedRows
open LadderMark

private def unmarked : Ordinary → ℝ
  | .empty => 1000
  | .single => 276
  | .separate => 386
  | .joined => 770

private def markSmall : OpenMark → ℝ
  | .idle | .active => 358
  | .joined => 1000
  | .separate => 266

private def markLarge : OpenMark → ℝ
  | .idle | .active => 168
  | .joined => 1000
  | .separate => 625

private def qBeforeDuring (a : ℝ) (mark : OpenMark → ℝ) : Stage → ℝ
  | .before s => a * unmarked s
  | .during s => mark s
  | .after _ => 0

private def qAfter : Stage → ℝ
  | .after s => unmarked s
  | _ => 0

private theorem pull_list (c : ℝ) (q : Stage → ℝ) (s : Stage) :
    pull c q s = (stages.map fun dst => entry c (stepWeights s dst) * q dst).sum :=
  List.sum_toFinset _ stages_nodup

private theorem start_list (c : ℝ) (q : Stage → ℝ) :
    score c q 0 = (stages.map fun dst => entry c (startWeights dst) * q dst).sum :=
  List.sum_toFinset _ stages_nodup

macro "check_stage" : tactic =>
  `(tactic| norm_num [pull_list,stages,entry,signedDegree,Finset.sum_range_succ,stepWeights,
      startWeights,finishWeights,Stage.kind,OpenMark.kind,Ordinary.kind,table,
      initialTable,terminalTable,qBeforeDuring,qAfter,markSmall,markLarge,unmarked])

macro "check_start" : tactic =>
  `(tactic| norm_num [start_list,stages,entry,signedDegree,Finset.sum_range_succ,startWeights,
      Stage.kind,OpenMark.kind,Ordinary.kind,initialTable,qBeforeDuring,qAfter,markSmall,markLarge,unmarked])

set_option maxHeartbeats 0 in
def smallCertificate : Certificate (9/8) (53/8) (1779/50) where
  q := qBeforeDuring (2107/276/((53/8)-51/10)) markSmall
  p := qAfter
  a := 51/10
  x := 1408/179
  D := 15387421/1403
  A := 866619550720/15319357
  w := 1/358
  v := 1/276
  hq := by intro s; cases s <;> rename_i o <;> cases o <;> check_stage
  hp := by intro s; cases s <;> rename_i o <;> cases o <;> check_stage
  hqp := by intro s; cases s <;> rename_i o <;> cases o <;> check_stage
  ha := by norm_num
  hx := by norm_num
  hA := by norm_num
  hD := by norm_num
  hw := by norm_num
  hv := by norm_num
  start_q := by check_start
  start_p := by check_start
  step_q := by intro s; cases s <;> rename_i o <;> cases o <;> check_stage
  step_p := by intro s; cases s <;> rename_i o <;> cases o <;> check_stage
  absorb := by norm_num
  finish := by intro s; cases s <;> rename_i o <;> cases o <;> check_stage
  normalize := by norm_num

theorem coeff_small (n k : ℕ) : |(markedU (-1 : ℝ) n).coeff k| * ((9/8):ℝ)^k ≤
    (1779/50) * ((53/8):ℝ)^(n+1) :=
  smallCertificate.bound_coeff (by norm_num) (by norm_num) n k

#print axioms coeff_small

set_option maxHeartbeats 0 in
def largeCertificate : Certificate 4 119 (143/500) where
  q := qBeforeDuring (4961/276/(119-51/10)) markLarge
  p := qAfter
  a := 51/10
  x := 352/21
  D := 137280792/26197
  A := 161076129280/208868681
  w := 1/168
  v := 1/276
  hq := by intro s; cases s <;> rename_i o <;> cases o <;> check_stage
  hp := by intro s; cases s <;> rename_i o <;> cases o <;> check_stage
  hqp := by intro s; cases s <;> rename_i o <;> cases o <;> check_stage
  ha := by norm_num
  hx := by norm_num
  hA := by norm_num
  hD := by norm_num
  hw := by norm_num
  hv := by norm_num
  start_q := by check_start
  start_p := by check_start
  step_q := by intro s; cases s <;> rename_i o <;> cases o <;> check_stage
  step_p := by intro s; cases s <;> rename_i o <;> cases o <;> check_stage
  absorb := by norm_num
  finish := by intro s; cases s <;> rename_i o <;> cases o <;> check_stage
  normalize := by norm_num

theorem coeff_large (n k : ℕ) : |(markedU (-1 : ℝ) n).coeff k| * (4:ℝ)^k ≤
    (143/500) * (119:ℝ)^(n+1) :=
  largeCertificate.bound_coeff (by norm_num) (by norm_num) n k

#print axioms coeff_large

end SignedRows
