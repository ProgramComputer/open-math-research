import Mix

namespace Inventory

noncomputable section

theorem wp (n : ℕ) : 0 < W n := pow_pos (by norm_num : (0:ℝ) < 25) _

theorem affine (i : ℤ) {u : ℝ} (lo : 0 ≤ u) (hi : u ≤ 1) :
    penalty (i+u) = mix u (penalty i) (penalty ((i:ℝ)+1)) := by
  unfold penalty mix
  rcases le_or_gt 0 i with a | b
  · have t : 0 ≤ (i:ℝ) := by exact_mod_cast a
    simp only [max_eq_left t, max_eq_left (by linarith : (0:ℝ) ≤ i + u),
      max_eq_left (by linarith : (0:ℝ) ≤ i + 1),
      max_eq_right (by linarith : -(i:ℝ) ≤ 0),
      max_eq_right (by linarith : -(i + u) ≤ 0),
      max_eq_right (by linarith : -((i:ℝ) + 1) ≤ 0)]
    ring
  · have t : (i:ℝ) + 1 ≤ 0 := by exact_mod_cast (show i+1 ≤ 0 by omega)
    simp only [max_eq_right t, max_eq_right (by linarith : i + u ≤ (0:ℝ)),
      max_eq_right (by linarith : (i:ℝ) ≤ 0),
      max_eq_left (by linarith : (0:ℝ) ≤ -(i:ℝ)),
      max_eq_left (by linarith : (0:ℝ) ≤ -(i + u)),
      max_eq_left (by linarith : (0:ℝ) ≤ -((i:ℝ) + 1))]
    ring

def T (n : ℕ) (i : ℤ) := W n * penalty i + V n i

theorem expansion (n : ℕ) (i : ℤ) :
    G n i = W (n+1)*i + 24*T n (i-2) + T n (i-9) := by
  unfold G post W T V penalty loss
  push_cast
  unfold W
  ring

theorem shift (n : ℕ) (j : ℤ) (v : ℝ) :
    line (G n) j v =
    W (n+1)*(j+v) + 24*line (T n) (j-2) v + line (T n) (j-9) v := by
  unfold line mix
  rw [expansion, expansion, show j+1-2 = j-2+1 by omega,
    show j+1-9 = j-9+1 by omega]
  push_cast
  ring

def Bound {n : ℕ} (p : Plan n) : Prop :=
  ∀ (i : ℤ) (u : ℝ), 0 ≤ u → u ≤ 1 → line (V n) i u ≤ W n * cost (i+u) p

theorem branch {n : ℕ} (p : Plan n) (h : Bound p) (i : ℤ) (u : ℝ)
    (lo : 0 ≤ u) (hi : u ≤ 1) :
    line (T n) i u ≤ W n * (penalty (i+u) + cost (i+u) p) := by
  rw [affine i lo hi]
  have r := h i u lo hi
  unfold line mix T
  rw [Int.cast_add,Int.cast_one]
  unfold line mix at r
  linarith only [r]

theorem action {n : ℕ} (a b : Plan n) (ha : Bound a) (hb : Bound b)
    (x q : ℝ) (j : ℤ) (v : ℝ) (lo : 0 ≤ v) (hi : v ≤ 1)
    (eq : x+q = j+v) :
    W (n+1)*(purchase q-q) + line (G n) j v ≤
    W (n+1) * cost x (.order q a b) + W (n+1)*x := by
  rw [shift,cost,eq, width]
  have e₂ : (j:ℝ)+v-2 = ((j-2:ℤ):ℝ)+v := by push_cast; ring
  have e₉ : (j:ℝ)+v-9 = ((j-9:ℤ):ℝ)+v := by push_cast; ring
  rw [e₂,e₉]
  linarith only [branch a ha (j-2) v lo hi,branch b hb (j-9) v lo hi,
    congrArg (fun t => W n * t) eq]

theorem bound {n : ℕ} (p : Plan n) (valid : legal p) : Bound p := by
  induction p with
  | done =>
    intro i u _ _
    simp [W,line,mix,V,grid,cost]
  | @order n q a b ha hb =>
    intro i u lo hi
    obtain ⟨q₀,q₁,h₁,h₂⟩ := valid
    obtain ⟨j,v,l,r,e,g⟩ := pair n i lo hi q₀ q₁
    have h := g.trans (action a b (ha h₁) (hb h₂) _ _ _ _ l r e)
    unfold line mix F at h
    rw [Int.cast_add,Int.cast_one] at h
    unfold line mix
    linarith only [h]

end
end Inventory
