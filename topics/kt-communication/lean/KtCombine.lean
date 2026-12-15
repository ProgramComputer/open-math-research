import KtSplit
import KtPrecommit

namespace Split

private lemma net_saving (r m H : ℝ) (hm : 2 ≤ m) (hp : 0 ≤ H) :
    r*r*H / (1024*m^3) ≤
      r*(r/(32*m^2))*H / (8*m) - (m+1)*(r/(32*m^2))^2*H := by
  have hh : 0 < m := by linarith
  field_simp
  nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg r) hp)
    (show 0 ≤ 2*m-1 by linarith)]

/-- Exposure of the vertical prediction at the last forward round. -/
private lemma forward_gain {F : K} (h : Rules F) (q : ℕ → ℕ) (n : ℕ)
    {d X Y : ℝ} (hx : 0 ≤ X) (ha : X ≤ intercept F n)
    (hp : play F q (signal n d) (n+1) = symm X Y) :
    1 - F (n+2) (n+2 : ℕ) + Y/2 ≤
      regret F q (attack n d (intercept F n)) (signal n d) (n+2) := by
  have he := prefix_bound h q n d (intercept F n)
  have ht : F (n+2) (n+2 : ℕ) = F (n+1) (n+1 : ℕ) + intercept F n := by
    unfold intercept
    have hh := h.up (n+1) ↑(n+1) (by positivity) le_rfl
    push_cast at hh ⊢
    simpa only [add_assoc, one_add_one_eq_two] using hh
  have hl : attack n d (intercept F n) (n+1) =
      (kink (intercept F n) (-1), kink (intercept F n) 1) := by simp [attack]
  unfold regret at he ⊢
  rw [Finset.sum_range_succ _ (n+1), hp, hl]
  push_cast at ht he ⊢
  linarith only [ht,he,cost_kink_le (Y:=Y) ha hx]

/-- The perturbation only knows the cap B. It can be fixed before q. -/
theorem fixed_stream {F : K} (h : Rules F) (n B : ℕ) :
    ∃ (l : Stream) (g : Feedback), ∀ q : ℕ → ℕ,
      Legal F q l g ∧ (q n ≤ B →
        (1/2 : ℝ)^B * (1/2 : ℝ)^B * F (n+2) (n+2 : ℕ) /
          (1024*((n:ℝ)+2)^3) ≤ regret F q l g ((n+2)+(n+2))) := by
  let d := amp n B
  let A := intercept F n
  refine ⟨attack n d A, signal n d, ?_⟩
  intro q
  have init := prefix_state q n d
  obtain ⟨X,Y,hp,hx,ha,hy,hgap⟩ := split_play h q n B init
  obtain ⟨hd,hd1,hd2,hs,_⟩ := small n B
  refine ⟨legal_precommit F q n hd.le hd1 ha hy hp, ?_⟩
  intro hb
  have h₁ := forward_gain h q n hx ha hp
  have h₂ := reverse_gain h init hd2 hs A (n+2) le_rfl
  rw [sub_self] at h₂
  have h₃ := mul_le_mul_of_nonneg_left (fair_end h (n+2)) (sub_nonneg.mpr hs)
  have hh := (h.pos (n+2) (by positivity) le_rfl).le
  have h₄ := net_saving ((1/2 : ℝ)^B) ((n:ℝ)+2) _ (by simp) hh
  change _ ≤ _ * amp n B * _ / _ - _ * (amp n B)^2 * _ at h₄
  specialize hgap hb
  have h₅ : 0 ≤ ((↑(n+2) : ℝ)+1)*(amp n B)^2 := by positivity
  dsimp only [A,d] at *
  push_cast at h₁ h₂ h₃ h₄ h₅ hgap ⊢
  linarith only [h₁,h₂,h₃,h₄,h₅,hgap]

theorem sharp_diag {F : K} (h : Rules F) (m : ℕ) :
    (2:ℝ)^m ≤ (2*(m:ℝ)+1)*F m m := by
  induction m with
  | zero => simp [h.one]
  | succ m ih =>
    have he := h.up m m (by positivity) le_rfl
    have hh := h.pos m (by positivity) le_rfl
    rw [Nat.cast_succ, he, pow_succ]
    apply (mul_le_mul_of_nonneg_right ih (show (0:ℝ) ≤ 2 by norm_num)).trans
    field_simp
    nlinarith only [hh, mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hh.le]

end Split
