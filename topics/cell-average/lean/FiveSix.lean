import SeriesTerms
import FixedSign

noncomputable section
namespace CellAverage
open Finset
variable {n : ℕ} {f : RowFn} {K : ℝ}

set_option maxHeartbeats 1600000

theorem at_zero (h : rowVal f 0 = 1) : f (entry 0) = 1 := by
  refine Eq.trans ?_ h
  apply congrArg f
  funext i
  cases i <;> simp [entry]

theorem fixed_sums (hf : RowDegree n f) (h : waveOde K f) (e : rowVal f 0 = 1) (v : ℝ) :
    -segmentSum (slopeTerm f v) 6 = lastSlope (1/K) v ∧
    segmentSum (valueTerm f 6) 5 + 3/20 = minWave (1/K) ∧
    -segmentSum (valueTerm f 6) 6 = maxWave (1/K) ∧
    segmentSum (slopeTerm f 6) 5 + 1/40 = minSlope (1/K) := by
  have e0 := at_zero e
  have eq := taylor_coeff hf h
  have e1 := eq 0
  have e2 := eq 1
  have e3 := eq 2
  have e4 := eq 3
  have e5 := eq 4
  have e6 := eq 5
  norm_num at e1 e2 e3 e4 e5 e6
  have expand (u : ℕ → ℝ) :
      segmentSum u 5 = u 0+u 1+u 2+u 3+u 4+u 5 := by
    simp [segmentSum,sum_range_succ]
  rw [show (6:ℕ)=5+1 from rfl,segment_next _ 5,segment_next (valueTerm f 6) 5]
  simp only [expand,valueTerm,slopeTerm,e6,e5,e4,e3,e2,e1,e0,lastSlope,
    minWave,maxWave,minSlope]
  norm_num
  refine ⟨?_,?_,?_,?_⟩ <;> ring

end CellAverage
