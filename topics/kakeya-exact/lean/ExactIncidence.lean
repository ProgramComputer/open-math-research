import ExactAngleShell

noncomputable section
namespace ExactGauge

namespace Angle

variable {N : ℕ} {p : Samples N → Pt} {T : ℝ}

def hit (p : Samples N → Pt) (T : ℝ) (j i l k : Fin N) : ℝ :=
  if pixel T (p (j,i)) = pixel T (p (l,k)) then 1 else 0

def load (p : Samples N → Pt) (T : ℝ) (j l : Fin N) : ℝ :=
  ∑ i, ∑ k, hit p T j i l k

lemma loadNonneg (j l : Fin N) : 0 ≤ load p T j l := by
  unfold load
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro k _
  unfold hit
  split <;> norm_num

/-- For fixed first sample, count hits along the other segment. -/
lemma rowBound (hN : 0 < (N : ℝ)) (hT : 0 < T) (ht : T ≤ N) (hp : Racing N p)
    (j i l : Fin N) : ∑ k, hit p T j i l k ≤ 5*N/T := by
  obtain ⟨a, b, he⟩ := hp l
  unfold hit
  rw [Finset.sum_boole]
  refine (gridCount _ (c := 2*(N:ℝ)) (D := 2/T) (by positivity) (by positivity) ?_).trans ?_
  · intro k hk k' hk'
    have h := (pixelDist hT (show pixel T (p (j,i)) = pixel T (p (l,k))
      from (Finset.mem_filter.mp hk).2)).1
    have h' := (pixelDist hT (show pixel T (p (j,i)) = pixel T (p (l,k'))
      from (Finset.mem_filter.mp hk').2)).1
    have hu := (abs_sub_le (p (l,k)).1 (p (j,i)).1 (p (l,k')).1)
    rw [abs_sub_comm (p (l,k)).1 (p (j,i)).1] at hu
    have hd := hu.trans (add_le_add h h')
    rw [(he k).1, (he k').1, add_sub_add_left_eq_sub] at hd
    exact hd.trans (by apply le_of_eq; ring)
  · field_simp
    linarith

/-- A pair of hits constrains the first sample indices via the slope difference. -/
lemma activeCount (hN : 0 < (N : ℝ)) (hT : 0 < T) (ht : T ≤ N) (hp : Racing N p)
    (j l : Fin N) (s : Finset (Fin N))
    (hs : ∀ i ∈ s, ∃ k, pixel T (p (j,i)) = pixel T (p (l,k)))
    {A : ℝ} (hA : 1 ≤ A) (ha : A = T ∨ 1/(2*A) ≤ |slope j - slope l|) :
    (s.card : ℝ) ≤ 17*N*A/T := by
  have hA' : 0 < A := by linarith
  rcases ha with rfl | hgap
  · have hc : s.card ≤ N := by simpa using Finset.card_le_univ s
    refine ((Nat.cast_le (α := ℝ)).mpr hc).trans ?_
    field_simp
    linarith
  · refine (gridCount s (c := 2*(N:ℝ)) (D := 8*A/T) (by positivity) (by positivity) ?_).trans ?_
    · intro i hi i' hi'
      obtain ⟨k, hk⟩ := hs i hi
      obtain ⟨k', hk'⟩ := hs i' hi'
      apply le_of_mul_le_mul_left _ (by positivity : 0 < 1/(2*A))
      exact (mul_le_mul_of_nonneg_right hgap (abs_nonneg _)).trans
        ((parallelDist hN hT hp hk hk').trans (by apply le_of_eq; field_simp; norm_num))
    · have hNA : (N:ℝ) ≤ N*A := le_mul_of_one_le_right hN.le hA
      field_simp
      linarith

lemma loadBound (hN : 0 < (N : ℝ)) (hT : 0 < T) (ht : T ≤ N) (hp : Racing N p)
    (j l : Fin N) {A : ℝ} (hA : 1 ≤ A) (ha : A = T ∨ 1/(2*A) ≤ |slope j - slope l|) :
    load p T j l ≤ (85*(N:ℝ)^2/T^2)*A := by
  classical
  let s := Finset.univ.filter (fun i : Fin N => ∃ k, pixel T (p (j,i)) = pixel T (p (l,k)))
  have hc := activeCount hN hT ht hp j l s (fun _ hi => (Finset.mem_filter.mp hi).2) hA ha
  calc
    load p T j l = ∑ i ∈ s, ∑ k, hit p T j i l k := by
      unfold load
      symm
      refine Finset.sum_subset (Finset.subset_univ s) ?_
      intro i hi his
      apply Finset.sum_eq_zero
      intro k _
      exact ite_eq_right (fun h => his (Finset.mem_filter.mpr ⟨hi, k, h⟩))
    _ ≤ ∑ _i ∈ s, 5*(N:ℝ)/T :=
      Finset.sum_le_sum (fun i _ => rowBound hN hT ht hp j i l)
    _ = (s.card : ℝ) * (5*N/T) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 17*N*A/T * (5*N/T) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (85*(N:ℝ)^2/T^2)*A := by ring

lemma sumLoad (p : Samples N → Pt) (T : ℝ) :
    energy N p T = ∑ j, ∑ l, load p T j l := by
  simp only [energy, Fintype.sum_prod_type, load, hit]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

end Angle

open Angle

theorem incidence : Incidence := by
  intro N m p hN hm hp
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hm' : (2:ℝ)^m ≤ N := by exact_mod_cast hm
  let T := (2:ℝ)^m
  let C := 85*(N:ℝ)^2/T^2
  have hT : 0 < T := by unfold T; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  have hrow (j : Fin N) : ∑ l, load p T j l ≤ ((m:ℝ)+1)*(3*N*C) := by
    apply sumBands hN' j hm' _ (loadNonneg j) hC
    intro l r _ h
    exact loadBound hN' hT hm' hp j l (one_le_pow₀ (by norm_num))
      (h.2.imp (fun e => by rw [e]) id)
  have he : energy N p T ≤ (N:ℝ)*(((m:ℝ)+1)*(3*N*C)) := by
    rw [sumLoad]
    refine (Finset.sum_le_sum (fun j _ => hrow j)).trans ?_
    simp [nsmul_eq_mul]
  calc
    energy N p T * T^2 ≤ (N:ℝ)*(((m:ℝ)+1)*(3*N*C)) * T^2 :=
      mul_le_mul_of_nonneg_right he (sq_nonneg T)
    _ = 255 * ((m:ℝ)+1) * (N:ℝ)^4 := by unfold C; field_simp; ring
    _ ≤ 1000000 * ((m:ℝ)+1) * (N:ℝ)^4 := by gcongr; norm_num

end ExactGauge
