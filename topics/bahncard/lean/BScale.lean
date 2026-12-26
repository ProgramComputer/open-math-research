import BArea

/-! A change of variables allowing different values at atoms. -/
noncomputable section
namespace Card
variable {f g F G : Fn} {a b x y C q u : ℝ}

lemma separate (h : a ≤ b) (hf : Monotone f)
    (upper : ∀ x y, a ≤ x → x ≤ y → y ≤ b → F y - F x ≤ (y-x)*f y)
    (lower : ∀ x y, a ≤ x → x ≤ y → y ≤ b → (y-x)*g x ≤ G y - G x)
    (middle : ∀ x, a < x → x < b → f x = g x) (_hg : Monotone g) :
    F b-F a ≤ G b-G a := by
  let w := fun t => if t = a then min (f t) (g t) else f t
  apply sandwich h w
  · intro i j ai ij jb
    rcases ij.eq_or_lt with rfl|lt
    · simp
    · have ne := (ai.trans_lt lt).ne'
      simpa [w,ne] using upper i j ai ij jb
  · intro i j ai ij jb
    rcases ij.eq_or_lt with rfl|lt
    · simp
    · apply le_trans _ (lower i j ai lt.le jb)
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr lt.le)
      rcases ai.eq_or_lt with eq|lt'
      · simp [w,eq.symm]
      · simp [w,lt'.ne',middle i lt' (lt.trans_le jb)]
  intro i j ai ij _
  rcases ij.eq_or_lt with rfl|lt
  · exact le_rfl
  · have ne := (ai.trans_lt lt).ne'
    simp only [w, ite_eq_right ne]
    split
    · exact (min_le_left _ _).trans (hf lt.le)
    · exact hf lt.le

lemma area_scale (hf : Cumulative f) (hg : Cumulative g) (hc : 0 < C) (h : a ≤ b)
    (middle : ∀ x, a < x → x < b → f (q+C*x) = g x + u) :
    area f (q+C*b)-area f (q+C*a) = C*(area g b-area g a+(b-a)*u) := by
  let r := fun t => q+C*t
  let v := fun t => C*f (r t)
  let w := fun t => C*(g t+u)
  let A := fun t => area f (r t)
  let B := fun t => C*(area g t+t*u)
  have mr : Monotone r := fun _ _ xy =>
    add_le_add_right (mul_le_mul_of_nonneg_left xy hc.le) _
  have mv : Monotone v := fun _ _ xy => mul_le_mul_of_nonneg_left (hf.mono (mr xy)) hc.le
  have mw : Monotone w := fun _ _ xy =>
    mul_le_mul_of_nonneg_left (add_le_add_left (hg.mono xy) _) hc.le
  have eq : ∀ t, a < t → t < b → v t = w t :=
    fun t at' tb => congrArg (C*·) (middle t at' tb)
  have e : A b - A a = B b - B a := by
    apply le_antisymm
    · apply separate h mv _ _ eq mw
      · intro x y _ xy _
        have := hf.upper (mr xy)
        dsimp [A,v,r] at *
        linarith
      · intro x y _ xy _
        dsimp [B,w]
        linarith [mul_le_mul_of_nonneg_left (hg.lower xy) hc.le]
    · apply separate h mw _ _ (fun t l r' => (eq t l r').symm) mv
      · intro x y _ xy _
        dsimp [B,w]
        linarith [mul_le_mul_of_nonneg_left (hg.upper xy) hc.le]
      · intro x y _ xy _
        have := hf.lower (mr xy)
        dsimp [A,v,r] at *
        linarith
  dsimp [A,r,B] at e
  linarith

end Card
