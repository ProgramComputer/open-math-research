import Independent
import CubicMoment

open scoped BigOperators

namespace CubicSolution

variable {p X : ℕ}

private theorem mem_normSolutions {u v : ℕ} :
    (u, v) ∈ BlindInterval.normSolutions p X ↔ CubicMoment.normPair p X u v := by
  simp only [BlindInterval.normSolutions, BlindInterval.abscissae, Finset.mem_filter,
    Finset.mem_product, Finset.mem_Icc, CubicMoment.normPair]
  constructor
  · rintro ⟨⟨⟨hu, _⟩, ⟨_, hv⟩⟩, huv, hn⟩
    exact ⟨hu, huv, hv, hn⟩
  · rintro ⟨hu, huv, hv, hn⟩
    exact ⟨⟨⟨hu, (Nat.le_of_lt huv).trans hv⟩, ⟨hu.trans (Nat.le_of_lt huv), hv⟩⟩, huv, hn⟩

private theorem correction_eq :
    (CubicMoment.correction p X : ℤ) = 2 * BlindInterval.indicator p X := by
  classical
  have h : (BlindInterval.normSolutions p X).Nonempty ↔ ∃ u v, CubicMoment.normPair p X u v := by
    constructor
    · rintro ⟨⟨u, v⟩, h⟩
      exact ⟨u, v, mem_normSolutions.mp h⟩
    · rintro ⟨u, v, h⟩
      exact ⟨(u, v), mem_normSolutions.mpr h⟩
  unfold CubicMoment.correction BlindInterval.indicator
  by_cases he : ∃ u v, CubicMoment.normPair p X u v
  · simp [he, h.mpr he]
  · simp [he, mt h.mp he]

variable [Fact p.Prime]

private theorem count_eq_points (b : ZMod p) :
    BlindInterval.count p X b = (CubicMoment.points p X b : ℤ) := by
  unfold BlindInterval.count CubicMoment.points VerticalMoment.pointCount BlindInterval.abscissae
  simp only [BlindInterval.ordinates, Finset.card_filter, Finset.sum_product]
  push_cast
  rfl

private theorem normalized_eq (b : ZMod p) :
    BlindInterval.normalized p X b = (CubicMoment.points p X b : ℤ) - X := by
  rw [BlindInterval.normalized, count_eq_points]

private theorem coefficients_eq :
    BlindInterval.coefficients p = (Finset.univ.erase 0 : Finset (ZMod p)) := by
  ext b
  simp [BlindInterval.coefficients]

private theorem moment_eq :
    BlindInterval.moment p X = CubicMoment.energy p X := by
  simp only [BlindInterval.moment, coefficients_eq, normalized_eq, CubicMoment.energy]

private theorem chiSum_eq :
    BlindInterval.chiSum p X = CubicMoment.charSum p X := by
  simp [BlindInterval.chiSum, CubicMoment.charSum, BlindInterval.abscissae, legendreSym]

theorem checkedRange : BlindInterval.RangeMoment := by
  intro p X _ hp hX
  rw [moment_eq, chiSum_eq, ← correction_eq]
  exact CubicMoment.prefix_moment hp hX

theorem checkedCritical : BlindInterval.CriticalMoment := by
  intro p _ hp
  rw [moment_eq, chiSum_eq]
  have h : (if p % 3 = 1 then (2 : ℤ) else 0) = 2 * BlindInterval.residueIndicator p := by
    unfold BlindInterval.residueIndicator
    split <;> simp_all
  rw [← h]
  exact CubicMoment.critical_moment hp

theorem checkedNorm : BlindInterval.NormClassification := by
  intro p _ hp
  obtain hres | hres := CubicMoment.residue_cases hp
  · rw [if_pos hres]
    obtain ⟨u, v, huv, huniq⟩ := CubicMoment.geometry hp hres
    have he : BlindInterval.normSolutions p p.sqrt = {(u,v)} := by
      ext ⟨a,b⟩
      rw [mem_normSolutions, Finset.mem_singleton]
      constructor
      · intro hab
        obtain ⟨ha, hb⟩ := huniq a b hab
        exact Prod.ext ha hb
      · rintro he
        cases he
        exact huv
    simp [he]
  · rw [if_neg (show p % 3 ≠ 1 by omega)]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    rintro ⟨u,v⟩ h
    exact CubicMoment.no_norm hres ⟨u,v,mem_normSolutions.mp h⟩

theorem checkedCollisions : BlindInterval.CriticalCollisions := by
  intro p _ hp u hu v hv
  rw [mem_normSolutions, mem_normSolutions]
  have huu := Finset.mem_Icc.mp (show u ∈ Finset.Icc 1 p.sqrt from hu)
  have hvv := Finset.mem_Icc.mp (show v ∈ Finset.Icc 1 p.sqrt from hv)
  constructor
  · rintro ⟨hne, hc⟩
    obtain hres | hres := CubicMoment.residue_cases hp
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨huu.1, hlt, hvv.2, CubeUnique.quadratic_eq_prime hres huu.1 hlt hvv.2 hc⟩
      · exact Or.inr ⟨hvv.1, hgt, huu.2, CubeUnique.quadratic_eq_prime hres hvv.1 hgt huu.2 hc.symm⟩
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (CubeUnique.no_ordered_collision_of_mod_three hres huu.1 hlt hvv.2 hc).elim
      · exact (CubeUnique.no_ordered_collision_of_mod_three hres hvv.1 hgt huu.2 hc.symm).elim
  · rintro (h | h)
    · exact ⟨ne_of_lt h.2.1, CubicMoment.cube_of_norm h.2.2.2⟩
    · exact ⟨ne_of_gt h.2.1, (CubicMoment.cube_of_norm h.2.2.2).symm⟩

theorem checkedTail : BlindInterval.SexticTail := by
  intro p X D _ hp hX b hb
  simp only [BlindInterval.sexticBad, coefficients_eq, normalized_eq, chiSum_eq, ← correction_eq]
  exact CubicMoment.orbit_tail hp hX D hb

end CubicSolution

#print axioms CubicSolution.checkedRange
#print axioms CubicSolution.checkedCritical
#print axioms CubicSolution.checkedNorm
#print axioms CubicSolution.checkedCollisions
#print axioms CubicSolution.checkedTail
