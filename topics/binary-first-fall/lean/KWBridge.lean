import KWTop
import CornerResultant

namespace Semaev
variable {K : Type*} [Field K] {m k : ℕ}

/-- Evaluating the descended function is literal substitution into the
quadratic resultant expansion. -/
theorem descended_apply (ν : Fin k → K) (a c : K) (x : Input m k → ZMod 2) :
    descended ν a c m x =
      fold a m (fun e j => (∏ b : Fin m, lin (block ν b) x ^ e b) * c^j) := by
  let L : Functions (Input m k) K →ₗ[K] K := LinearMap.proj x
  change L (fold a m (monomial ν c m)) = _
  rw [map_fold]
  congr 1
  funext e j
  change (monomial ν c m e j) x = _
  rw [monomial, Pi.smul_apply, smul_eq_mul, mul_comm, Finset.prod_apply]
  simp only [Pi.pow_apply]

theorem multiplier_nonzero {ι : Type*} [Fintype ι] (u : ι → ZMod 2)
    (i : ι) (hi : u i ≠ 0) : lin u ≠ 0 := by
  classical
  intro h
  have e := congrFun h (Pi.single i 1)
  simp only [lin, Pi.zero_apply] at e
  rw [Finset.sum_eq_single i] at e
  · simp [hi] at e
  · intro j _ hji
    simp [hji]
  · simp
end Semaev
