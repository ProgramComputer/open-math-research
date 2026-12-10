import BoxSemaev
import BoxDet

namespace BoxShift.Semaev
open Finset MvPolynomial
noncomputable section
variable {m : ℕ}

theorem coeff_polynomial (hm : 1 ≤ m) (A B c : ℤ) (e : Exp m) :
    coeff (expMon e) (polynomial m A B c) = coefficient A B c e := by
  classical
  rw [polynomial, coeff_sum, Finset.sum_eq_single e]
  · rw [coeff_monomial, if_pos rfl]
  · intro f _ hn
    rw [coeff_monomial, if_neg (fun eq : expMon f = expMon e => hn (Finsupp.equivFunOnFinite.symm.injective eq))]
  · intro he
    rw [coeff_monomial, if_pos rfl]
    by_contra h
    apply he
    exact Fintype.mem_piFinset.mpr fun i => mem_range.mpr <| Nat.lt_succ_of_le (supported A B c hm e h i)

theorem topBox (hm : 1 ≤ m) (A B c : ℤ) :
    TopBox (2^(m-1)) (polynomial m A B c) := by
  constructor
  · intro w hw i
    obtain ⟨e,rfl⟩ := Finsupp.equivFunOnFinite.symm.surjective w
    rw [mem_support_iff,← show expMon e = Finsupp.equivFunOnFinite.symm e from rfl,
      coeff_polynomial hm] at hw
    exact supported A B c hm e hw i
  · rw [coeff_polynomial hm,leading A B c hm]

end
end BoxShift.Semaev
