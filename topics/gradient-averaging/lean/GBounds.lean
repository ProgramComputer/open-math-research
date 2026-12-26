import GFinite
/-! Finiteness of the worst-case objectives, without dimension-dependent bounds. -/
noncomputable section
namespace Average

variable {d : ℕ} {σ : Fin 4 → ℝ} {f : V d → ℝ} {G : V d → V d}
    {o : V d} {x : ℕ → V d}

lemma unit_model (h : SmoothConvex 1 f G) : Model 0 f G := by
  simpa only [Model, zero_div, zero_mul, add_zero, one_pow, one_mul] using
    (show (∀ p q, f p + dot (G p) (q-p) ≤ f q) ∧
      (∀ p q, sq (G p - G q) ≤ (1:ℝ)^2 * sq (p-q)) from h)

lemma at_min (h : SmoothConvex 1 f G) (ho : ∀ y, f o ≤ f y) : G o = 0 := by
  have k := upper (unit_model h) le_rfl o ((-1:ℝ) • G o)
  have m := ho (o + (-1:ℝ) • G o)
  apply sz
  simp only [sq, md, dm] at k ⊢
  linarith

private lemma grad (h : SmoothConvex 1 f G) (ho : ∀ y, f o ≤ f y) (p : V d) :
    sq (G p) ≤ sq (p-o) := by
  simpa only [at_min h ho, sub_zero] using (unit_model h).2 p o

private lemma dist (h : SmoothConvex 1 f G) (ho : ∀ y, f o ≤ f y)
    (ini : sq (x 0 - o) ≤ (1:ℝ)^2) (run : Run 1 steps G x)
    (i : ℕ) (hi : i ≤ 3) : sq (x i - o) ≤ (20:ℝ)^i := by
  induction i with
  | zero => simpa only [one_pow, pow_zero] using ini
  | succ i ih =>
    let j : Fin 3 := ⟨i, hi⟩
    have hm : (steps j)^2 ≤ 9 := by
      unfold steps
      split <;> norm_num
    have hs : sq (steps j • G (x i)) ≤ 9 * sq (x i - o) := by
      calc
        _ = (steps j)^2 * sq (G (x i)) := by rw [sq, dm, md, sq, pow_two, mul_assoc]
        _ ≤ _ := mul_le_mul hm (grad h ho _) (snn _) (by norm_num)
    have hp : sq (x (i+1) - o) ≤ 20 * sq (x i - o) := by
      have u := run j
      rw [div_one] at u
      change x (i+1) = x i - steps j • G (x i) at u
      rw [u, sub_right_comm]
      have k := snn (x i - o + steps j • G (x i))
      simp only [sq, ds, sd, da, ad] at k hs ⊢
      linarith only [k, hs]
    rw [pow_succ, mul_comm]
    exact hp.trans (mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num))

lemma bounded (hs : Simplex σ) : BddAbove (Gaps 1 1 steps σ) := by
  refine ⟨2*(20:ℝ)^3, ?_⟩
  rintro _ ⟨d, _, f, G, o, x, h, ho, ini, run, rfl⟩
  let z := Output σ x
  have each (i : Fin 4) :
      σ i * (f z - f o + dot (G z) (x i.val - z)) ≤ σ i * 20^3 := by
    have hp := dist h ho ini run i.val (by omega)
    have hw := dot_bound _ _ (grad h ho (x i.val))
    have hm : (20:ℝ)^i.val ≤ 20^3 := pow_le_pow_right₀ (by norm_num) (by omega)
    have h1 := h.1 (x i.val) o
    have h2 := h.1 z (x i.val)
    rw [sd] at h1 hw
    apply mul_le_mul_of_nonneg_left _ (hs.1 i)
    linarith only [hp,hw,hm,h1,h2]
  have eq := averaged hs x z
  change z - z = _ at eq
  rw [sub_self] at eq
  have a := congrArg (dot (G z)) eq
  simp only [ad, md, zd] at a
  have k := congrArg (fun t => t * (f z - f o - 20^3)) (mass hs)
  change 2 * (f z - f o) / (1 * 1 ^ 2) ≤ _
  norm_num
  linarith! only [a,k,each 0,each 1,each 2,each 3]

end Average
