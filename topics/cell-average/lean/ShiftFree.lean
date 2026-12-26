import Constraints

noncomputable section
namespace CellAverage
open Finset

/-- Choose a nonzero entry maximal first in x, then in y. -/
theorem outer_term {s : Finset Index} {a : Index → ℝ}
    (u : ∃ j ∈ s, a j ≠ 0) :
    ∃ j ∈ s, a j ≠ 0 ∧ ∀ i ∈ s, a i ≠ 0 →
      i.1 ≤ j.1 ∧ (i.1 = j.1 → i.2 ≤ j.2) := by
  classical
  let t := s.filter fun i => a i ≠ 0
  obtain ⟨w,hw,ma⟩ := exists_max_image t (fun j => j.1)
    (by obtain ⟨j,h,e⟩ := u;exact ⟨j,mem_filter.mpr ⟨h,e⟩⟩)
  let b := t.filter fun j => j.1 = w.1
  obtain ⟨j,hj,mj⟩ := exists_max_image b (fun i => i.2) ⟨w,mem_filter.mpr ⟨hw,rfl⟩⟩
  obtain ⟨ht,eq⟩ := mem_filter.mp hj
  exact ⟨j,(mem_filter.mp ht).1,(mem_filter.mp ht).2,fun i hi nz =>
    ⟨(ma i (mem_filter.mpr ⟨hi,nz⟩)).trans_eq eq.symm, fun e =>
      mj i (mem_filter.mpr ⟨mem_filter.mpr ⟨hi,nz⟩,e.trans eq⟩)⟩⟩

theorem shifts_free {n : ℕ} {q : Poly} (dq : Degree n q)
    (nzq : q ≠ fun _ => 0) : Independent (basis n) (shiftBy q) := by
  classical
  intro a dep z hz
  by_contra hne
  let c (u : Index) := coeff q u.1 u.2
  have nz : ∃ i ∈ basis n, c i ≠ 0 := by
    by_contra! bad
    apply nzq
    funext w
    rw [dq.expand_index, sum_eq_zero (fun i hi => mul_eq_zero_of_left (bad i hi) _)]
  obtain ⟨i,hi,ci,mi⟩ := outer_term nz
  obtain ⟨j,hj,aj,mj⟩ := outer_term (s:=basis n) (a:=a) ⟨z,hz,hne⟩
  let w : Table := fun x y => entry (i.1+j.1) x * entry (i.2+j.2) y
  have key (u v : Index) (hu : u ∈ basis n) (hv : v ∈ basis n)
      (cu : c u ≠ 0) (av : a v ≠ 0)
      (h : w (u.1+v.1) (u.2+v.2) ≠ 0) : u = i ∧ v = j := by
    have e : u.1+v.1 = i.1+j.1 := by
      by_contra t
      exact h (by simp [w,entry,t])
    have r : u.2+v.2 = i.2+j.2 := by
      by_contra t
      exact h (by simp [w,entry,t])
    obtain ⟨b,d⟩ := mi u hu cu
    obtain ⟨f,g⟩ := mj v hv av
    have same (p q : Index) (e : p.1 = q.1) (r : p.2 = q.2) : p = q :=
      Sigma.ext e (heq_of_eq r)
    exact ⟨same _ _ (by omega) (by omega),same _ _ (by omega) (by omega)⟩
  have h := dep w
  have eq v : shiftBy q v w = ∑ u ∈ basis n, c u * w (u.1+v.1) (u.2+v.2) :=
    dq.expand_index _
  simp_rw [eq] at h
  rw [sum_eq_single_of_mem j hj] at h
  · rw [sum_eq_single_of_mem i hi] at h
    · apply mul_ne_zero aj (mul_ne_zero ci _) h
      simp [w,entry]
    · intro u hu bad
      by_cases h0 : c u = 0
      · exact mul_eq_zero_of_left h0 _
      exact mul_eq_zero_of_right _ (by by_contra h;exact bad (key u j hu hj h0 aj h).1)
  intro v hv bad
  by_cases av : a v = 0
  · exact mul_eq_zero_of_left av _
  apply mul_eq_zero_of_right
  apply sum_eq_zero
  intro u hu
  by_cases h0 : c u = 0
  · exact mul_eq_zero_of_left h0 _
  exact mul_eq_zero_of_right _ (by by_contra h;exact bad (key u v hu hv h0 av h).2)

end CellAverage
