import ExactPacking

/-! Turning packets of weights into partitions and a single focus sequence. -/

noncomputable section
open Finset

namespace ExactGauge

private theorem tile (a : ℕ → ℝ) (ha : ∀ j, 0 < a j) (s : Finset ℕ) :
    ∃ u : ℕ → ℝ, (∀ j ∈ s, 0 ≤ u j ∧ u j + a j ≤ ∑ i ∈ s, a i) ∧
    ((0 < ∑ i ∈ s, a i) →
      ∀ x ∈ Set.Icc 0 (∑ i ∈ s, a i), ∃ j ∈ s, x ∈ Set.Icc (u j) (u j + a j)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨u, hu, hx⟩ := ih
    let S := ∑ k ∈ s, a k
    have hs : 0 ≤ S := sum_nonneg fun k _ => (ha k).le
    let v := fun j => if j = i then S else u j
    have hv : v i = S := by simp [v]
    have hev (j : ℕ) (hj : j ∈ s) : v j = u j :=
      ite_eq_right (by rintro rfl; contradiction)
    refine ⟨v, ?_, ?_⟩
    · intro j hj
      rw [sum_insert hi]
      rcases mem_insert.mp hj with rfl|h
      · rw [hv, add_comm (a _)]
        exact ⟨hs, le_rfl⟩
      · rw [hev j h]
        exact ⟨(hu j h).1, (hu j h).2.trans (le_add_of_nonneg_left (ha i).le)⟩
    · rw [sum_insert hi]
      rintro _ x ⟨hl, hr⟩
      by_cases h : S ≤ x
      · refine ⟨i, mem_insert_self _ _, ?_⟩
        rw [hv]
        exact ⟨h, by rw [add_comm]; exact hr⟩
      · obtain ⟨j, hj, hm⟩ := hx (hl.trans_lt (lt_of_not_ge h)) x ⟨hl, le_of_not_ge h⟩
        exact ⟨j, mem_insert_of_mem hj, by rwa [hev j hj]⟩

def lengthAt (w : ℕ → ℝ) (s : Finset ℕ) (j : ℕ) : ℝ :=
  w j / ∑ i ∈ s, w i

theorem packet_pos {w : ℕ → ℝ} {n : ℕ} {s : Finset ℕ}
    (hp : Packet w n s) : 0 < ∑ i ∈ s, w i := lt_of_lt_of_le (by positivity) hp.1

theorem lengths_sum {w : ℕ → ℝ} {n : ℕ} {s : Finset ℕ}
    (hp : Packet w n s) : ∑ j ∈ s, lengthAt w s j = 1 := by
  simp only [lengthAt, div_eq_mul_inv, ← sum_mul]
  exact mul_inv_cancel₀ (packet_pos hp).ne'

theorem partitions (w : ℕ → ℝ) (hw : ∀ j, 0 < w j) (A : ℕ → Finset ℕ)
    (hp : ∀ n, Packet w n (A n)) :
    ∃ u : ℕ → ℕ → ℝ,
      (∀ n, ∀ j ∈ A n, 0 ≤ u n j ∧ u n j + lengthAt w (A n) j ≤ 1) ∧
      (∀ n, ∀ x ∈ Set.Icc (0:ℝ) 1, ∃ j ∈ A n, x ∈ Set.Icc (u n j)
        (u n j + lengthAt w (A n) j)) := by
  have h (n : ℕ) := tile (lengthAt w (A n))
    (fun j => div_pos (hw j) (packet_pos (hp n))) (A n)
  simp_rw [lengths_sum (hp _)] at h
  choose u hu hx using h
  exact ⟨u, hu, fun n => hx n zero_lt_one⟩

def Focus (t : ℕ → ℝ) (j : ℕ) (u L : ℝ) : Prop :=
  ∀ i : ℕ, i < 2 * depth j → t (depth j + i) = u + i * (L / depth j)

private theorem slot_unique {j k i l : ℕ} (hi : i < 2 * depth j) (hl : l < 2 * depth k)
    (he : depth j + i = depth k + l) : j = k ∧ i = l := by
  have hlt (a b : ℕ) (h : a < b) : 3 * depth a ≤ depth b := by
    unfold depth
    rw [mul_comm, ← pow_succ]
    exact Nat.pow_le_pow_right (by decide) h
  rcases lt_trichotomy j k with h|rfl|h
  · have := hlt j k h; omega
  · exact ⟨rfl, by omega⟩
  · have := hlt k j h; omega

theorem focus_all (w : ℕ → ℝ) (hw : ∀ j, 0 < w j) (A : ℕ → Finset ℕ)
    (hp : ∀ n, Packet w n (A n))
    (huniq : ∀ n n' j, j ∈ A n → j ∈ A n' → n = n')
    (u : ℕ → ℕ → ℝ) (hu : ∀ n, ∀ j ∈ A n, 0 ≤ u n j ∧ u n j + lengthAt w (A n) j ≤ 1) :
    ∃ t : ℕ → ℝ, (∀ i, |t i| ≤ 2) ∧
    ∀ n, ∀ j ∈ A n, Focus t j (u n j) (lengthAt w (A n) j) := by
  let v := fun n j (i : ℕ) => u n j + i * (lengthAt w (A n) j / depth j)
  let P := fun (k : ℕ) (x : ℝ) => ∀ n, ∀ j ∈ A n, ∀ i : ℕ, i < 2 * depth j →
    depth j + i = k → x = v n j i
  have hv (n j i : ℕ) (hj : j ∈ A n) (hi : i < 2 * depth j) : |v n j i| ≤ 2 := by
    have hd : 0 < (depth j : ℝ) := by exact_mod_cast depth_pos j
    have hL : 0 < lengthAt w (A n) j := div_pos (hw j) (packet_pos (hp n))
    obtain ⟨hlo, hhi⟩ := hu n j hj
    unfold v
    rw [abs_of_nonneg (by positivity)]
    have he : (i:ℝ) ≤ 2 * depth j := by exact_mod_cast hi.le
    have hle := mul_le_mul_of_nonneg_right he (div_pos hL hd).le
    rw [mul_assoc, mul_div_cancel₀ _ hd.ne'] at hle
    linarith
  have he (k : ℕ) : ∃ x, |x| ≤ (2:ℝ) ∧ P k x := by
    by_cases h : ∃ n, ∃ j ∈ A n, ∃ i, i < 2 * depth j ∧ depth j + i = k
    · obtain ⟨n,j,hj,i,hi,hk⟩ := h
      refine ⟨_, hv n j i hj hi, ?_⟩
      intro m l hl a ha ha'
      obtain ⟨rfl,rfl⟩ := slot_unique hi ha (hk.trans ha'.symm)
      obtain rfl := huniq n m j hj hl
      rfl
    · exact ⟨0, by norm_num, fun n j hj i hi hk => (h ⟨n,j,hj,i,hi,hk⟩).elim⟩
  choose t ht hslot using he
  exact ⟨t, ht, fun n j hj i hi => hslot _ n j hj i hi rfl⟩

end ExactGauge
