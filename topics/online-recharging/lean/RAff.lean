import RField

/-! Finite probes for affine inequalities. Paths have infinitely many
coordinates but only the first n can enter an affine expression. -/
noncomputable section
namespace Recharge

def mix (x y : Path) (t : ℝ) : Path := fun i => (1-t)*x i + t*y i

structure Aff (p : Box) (f : Path → ℝ) : Prop where
  depends : ∀ x y, (∀ i, i < p.n → x i = y i) → f x = f y
  interp : ∀ x y t, f (mix x y t) = (1-t)*f x+t*f y

variable {p : Box} {f h : Path → ℝ} {U : Path → Prop} {t : ℝ}

lemma Aff.const (a : ℝ) : Aff p (fun _ => a) :=
  ⟨fun _ _ _ => rfl,fun _ _ _ => by ring⟩

lemma Aff.coord {i : ℕ} (hi : i < p.n) : Aff p (fun d => d i) :=
  ⟨fun _ _ e => e _ hi,fun _ _ _ => rfl⟩

lemma Aff.add (af : Aff p f) (ah : Aff p h) : Aff p (fun d => f d+h d) := by
  refine ⟨fun x y e => congrArg₂ (·+·) (af.depends x y e) (ah.depends x y e),?_⟩
  intro x y t
  rw [af.interp,ah.interp]
  ring

lemma Aff.sub (af : Aff p f) (ah : Aff p h) : Aff p (fun d => f d-h d) := by
  refine ⟨fun x y e => congrArg₂ (·-·) (af.depends x y e) (ah.depends x y e),?_⟩
  intro x y t
  rw [af.interp,ah.interp]
  ring

lemma Aff.scale (b : ℝ) (af : Aff p f) : Aff p (fun d => b*f d) := by
  refine ⟨fun x y e => congrArg (b * ·) (af.depends x y e),?_⟩
  intro x y t
  rw [af.interp]
  ring

lemma mix_mono {x y u v : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (h : x ≤ u) (k : y ≤ v) :
    (1-t)*x+t*y ≤ (1-t)*u+t*v :=
  add_le_add (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ht')) (mul_le_mul_of_nonneg_left k ht)

lemma mix_same (x t : ℝ) : (1-t)*x+t*x = x := by ring

def Conv (U : Path → Prop) : Prop :=
  ∀ x y, U x → U y → ∀ t, 0 ≤ t → t ≤ 1 → U (mix x y t)

def Probes (p : Box) (U : Path → Prop) (l : List Path) : Prop :=
  (∀ x ∈ l, U x) ∧ ∀ f, Aff p f → (∀ x ∈ l, f x ≤ 0) → ∀ x, U x → f x ≤ 0

structure Cell (p : Box) (U : Path → Prop) : Prop where
  conv : Conv U
  finite : ∃ l : List Path, (∀ x ∈ l, Grid p x) ∧ Probes p U l

lemma allowed_conv (p : Box) : Conv (Allowed p) := by
  intro x y hx hy t ht ht' i hi
  exact ⟨(mix_same _ t).symm.le.trans (mix_mono ht ht' (hx i hi).1 (hy i hi).1),
    (mix_mono ht ht' (hx i hi).2 (hy i hi).2).trans_eq (mix_same _ t)⟩


def reset (i : ℕ) (u : ℝ) (x : Path) : Path := fun j => if j = i then u else x j

lemma Aff.resetAt (af : Aff p f) (i : ℕ) (u : ℝ) : Aff p (fun x => f (reset i u x)) := by
  constructor
  · intro x y eq
    apply af.depends
    intro j hj
    simp only [reset,eq j hj]
  · intro x y t
    rw [← af.interp]
    congr 1
    funext j
    by_cases z : j = i <;> simp [mix,reset,z,mix_same]

end Recharge
