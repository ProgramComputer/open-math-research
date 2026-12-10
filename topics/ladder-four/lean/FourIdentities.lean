import FourResidual
import FourSeries
namespace Four.Packed
open Ladder
set_option maxHeartbeats 100000000
set_option maxRecDepth 64000
theorem residual1 : allOn 0 105 (res 1800 1) = true := by decide +kernel
theorem residual2 : allOn 0 105 (res 2400 2) = true := by decide +kernel

theorem drec {f : ℕ → ℝ} {x : ℝ} (hf : Rows x f) {k : ℕ} (hk : k=1 ∨ k=2) :
    ∀ n, D f (n+105*k) = ∑ i : Fin 105, ev x (coeff k i) * D f (n+(104-i.val)*k) := by
  apply determinant_recurrence f (fun i => ev x (lagCoeffs i)) hf.step (fun i => ev x (coeff k i)) k
  intro n hn
  rcases hk with rfl|rfl
  · exact res_ok hf (.inl rfl) (allOn_ok residual1 n (by omega) hn)
  · exact res_ok hf (.inr rfl) (allOn_ok residual2 n (by omega) hn)
end Four.Packed
