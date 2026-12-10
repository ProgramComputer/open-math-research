import FiveStrideCertificate

namespace Five.Packed

open Ladder

set_option maxHeartbeats 100000000
set_option maxRecDepth 64000

theorem residual1 : allOn 0 210 (res 2315 1) = true := by decide +kernel

private theorem drec_one {f : ℕ → ℝ} {x : ℝ} (hf : Rows x f) :
    ∀ n, D f (n+210*1) = ∑ i : Fin 210, ev x (coeff 1 i) * D f (n+(209-i.val)*1) := by
  apply determinant_recurrence f (fun i => ev x (lagCoeffs i)) hf.step (fun i => ev x (coeff 1 i)) 1
  intro n hn
  exact res_ok hf (.inl rfl) (allOn_ok residual1 n (by omega) hn)

theorem drec {f : ℕ → ℝ} {x : ℝ} (hf : Rows x f) {k : ℕ} (hk : k=1 ∨ k=2) :
    ∀ n, D f (n+210*k) = ∑ i : Fin 210, ev x (coeff k i) * D f (n+(209-i.val)*k) := by
  rcases hk with rfl | rfl
  · exact drec_one hf
  · exact derive_stride 210 (fun i => ev x (coeff 1 i)) (fun i => ev x (coeff 2 i))
      _ (stridePoly_product x) (D f) (drec_one hf)

end Five.Packed
