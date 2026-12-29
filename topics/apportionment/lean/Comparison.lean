import Instances

/-! A pointwise certificate and its expectation under the base law. -/
namespace Apportion
noncomputable section

def mark (S : Finset Party) (k : ℕ) (x : Profile) : ℕ := if k ≤ seats S x then 1 else 0

set_option maxHeartbeats 1600000 in
lemma cover (x : Profile) (h : Quota base 567 x) :
    seats three x ≤ 562 + mark first 532 x + mark four 567 x +
    mark T04 281 x + mark T05 281 x + mark T14 317 x + mark T15 317 x := by
  have hs := h.1
  rw [six] at hs
  have h₀ := h.2 0
  have h₁ := h.2 1
  have h₂ := h.2 2
  have h₄ := h.2 4
  have h₅ := h.2 5
  norm_num [base, six] at h₀ h₁ h₂ h₄ h₅
  norm_num [seats, mark, first, four, three, T04, T05, T14, T15]
  split_ifs <;> omega

lemma base_bound {L : Lottery Profile} (hv : Valid L base 567) :
    (637875 : ℝ) ≤ 1134 * (562 + tail L first 532 + tail L four 567 +
        tail L T04 281 + tail L T05 281 + tail L T14 317 + tail L T15 317) := by
  have he := expected hv three
  have hd : total base = 1134 := by decide
  have hs : seats three base = 1125 := by decide
  norm_num [hd, hs] at he
  have ht := avg_mono (L := L) (f := fun x => (seats three x : ℝ))
    (g := fun x => (562 : ℝ) + (if 532 ≤ seats first x then 1 else 0) +
      (if 567 ≤ seats four x then 1 else 0) + (if 281 ≤ seats T04 x then 1 else 0) +
      (if 281 ≤ seats T05 x then 1 else 0) + (if 317 ≤ seats T14 x then 1 else 0) +
      (if 317 ≤ seats T15 x then 1 else 0)) (by
        intro x hx
        simpa only [mark, Nat.cast_add, Nat.cast_ite, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
          using (Nat.cast_le (α := ℝ)).mpr (cover x (hv.1 x hx)))
  simp only [avg_add,avg_const] at ht
  unfold tail
  linarith

lemma transfer_tail {L : Lottery Profile} {S T : Finset Party} {k q : ℕ}
    {w : Profile} {h : ℕ} (hv : Valid L w h)
    (imp : ∀ x, Quota w h x → k ≤ seats S x → q ≤ seats T x) :
    tail L S k ≤ tail L T q := by
  apply avg_mono
  intro x hx
  have ht := imp x (hv.1 x hx)
  split_ifs <;> norm_num
  omega

lemma from_past {A : ℕ → Lottery Profile} {w : Profile}
    (valid : ∀ h, 0 < h → Valid (A h) w h)
    (couple : ∀ h, 0 < h → Coupled (A h) (A (h+1))) {S : Finset Party} {h k : ℕ}
    (hh : 0 < h) (low : ∀ x, Quota w h x → k ≤ seats S x) (t : ℕ) :
    (total w : ℝ) * tail (A (h+t)) S (k+1+t) ≤
      (h : ℝ) * (seats S w : ℝ) - (total w : ℝ)*k :=
  (mul_le_mul_of_nonneg_left (earlier couple S hh (k+1) t)
    (Nat.cast_nonneg (total w))).trans (tail_bound (valid h hh) low)

end
end Apportion
