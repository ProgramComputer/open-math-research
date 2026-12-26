import RAff

/-! Clipping a cell by one half-space. Keep the probes that pass the
new test, then add crossings between passing and failing probes. -/
noncomputable section
namespace Recharge

variable {p : Box} {f h : Path → ℝ} {U : Path → Prop} {x y : Path} {l : List Path}

def cross (h : Path → ℝ) (x y : Path) := mix x y (-h x / (h y - h x))

lemma cross_in (ah : Aff p h) (hu : Conv U) (ux : U x) (uy : U y)
    (hx : h x ≤ 0) (hy : 0 < h y) : U (cross h x y) ∧ h (cross h x y) ≤ 0 := by
  have dp : 0 < h y - h x := sub_pos.mpr (hx.trans_lt hy)
  constructor
  · exact hu _ _ ux uy _ (div_nonneg (neg_nonneg.mpr hx) dp.le) ((div_le_one dp).mpr (by linarith))
  · unfold cross
    rw [ah.interp]
    field_simp
    exact le_of_eq (by ring)

lemma cross_bound (af : Aff p f) (hx : h x < 0) (hy : 0 < h y)
    (he : f (cross h x y) ≤ 0) : f y / h y ≤ f x / h x := by
  have dp : 0 < h y - h x := sub_pos.mpr (hx.trans hy)
  unfold cross at he
  rw [af.interp] at he
  field_simp at he
  rw [div_le_iff₀ hy,div_mul_eq_mul_div,le_div_iff_of_neg hx]
  linarith only [he]

def passing (h : Path → ℝ) (l : List Path) := l.filter (fun d => decide (h d ≤ 0))
def failing (h : Path → ℝ) (l : List Path) := l.filter (fun d => decide (0 < h d))
def clipped (h : Path → ℝ) (l : List Path) :=
  passing h l ++ (passing h l).flatMap (fun x => (failing h l).map (cross h x))

lemma pass_iff : x ∈ passing h l ↔ x ∈ l ∧ h x ≤ 0 := by simp [passing]
lemma fail_iff : x ∈ failing h l ↔ x ∈ l ∧ 0 < h x := by simp [failing]

lemma cross_mem (ix : x ∈ l) (iy : y ∈ l) (hx : h x ≤ 0) (hy : 0 < h y) :
    cross h x y ∈ clipped h l :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨x,pass_iff.mpr ⟨ix,hx⟩,
    List.mem_map.mpr ⟨y,fail_iff.mpr ⟨iy,hy⟩,rfl⟩⟩)

lemma clipped_in (ah : Aff p h) (hu : Conv U) (hl : ∀ x ∈ l, U x) :
    ∀ x ∈ clipped h l, U x ∧ h x ≤ 0 := by
  intro z hz
  rcases List.mem_append.mp hz with a|a
  · exact ⟨hl _ (pass_iff.mp a).1,(pass_iff.mp a).2⟩
  obtain ⟨x,hx,b⟩ := List.mem_flatMap.mp a
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp b
  obtain ⟨ix,ax⟩ := pass_iff.mp hx
  obtain ⟨iy,ay⟩ := fail_iff.mp hy
  exact cross_in ah hu (hl x ix) (hl y iy) ax ay


/-- An affine test valid on the clipped probes has a single nonnegative
multiplier that certifies its validity on the clipped cell. -/
lemma multiplier (af : Aff p f) (hf : ∀ x ∈ clipped h l, f x ≤ 0) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ x ∈ l, f x ≤ a * h x := by
  let m := fun y => if 0 < h y then f y / h y else 0
  let a := big m 0 l
  have ha := big_le.mp (show big m 0 l ≤ a from le_rfl)
  refine ⟨a,ha.1,?_⟩
  intro x ix
  rcases le_or_gt (h x) 0 with hx|hx
  · have fx := hf x (List.mem_append_left _ (pass_iff.mpr ⟨ix,hx⟩))
    rcases hx.eq_or_lt with h0|h0
    · rwa [h0,mul_zero]
    rw [← le_div_iff_of_neg h0]
    have nn := div_nonneg_of_nonpos fx hx
    apply big_le.mpr
    refine ⟨nn,fun y iy => ?_⟩
    dsimp only [m]
    split
    · rename_i hy
      exact cross_bound af h0 hy (hf _ (cross_mem ix iy hx hy))
    · exact nn
  · apply (div_le_iff₀ hx).mp
    simpa [m,hx] using ha.2 x ix

lemma clipped_grid (rh : Preserves p h) (gl : ∀ x ∈ l, Grid p x) :
    ∀ x ∈ clipped h l, Grid p x := by
  intro z hz
  rcases List.mem_append.mp hz with a|a
  · exact gl _ (pass_iff.mp a).1
  obtain ⟨x,hx,b⟩ := List.mem_flatMap.mp a
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp b
  have gx := gl x (pass_iff.mp hx).1
  have gy := gl y (fail_iff.mp hy).1
  have gt := (rh x gx).neg.div ((rh y gy).sub (rh x gx))
  intro i hi
  exact ((Known.one.sub gt).mul (gx i hi)).add (gt.mul (gy i hi))

lemma Cell.clip (hu : Cell p U) (ah : Aff p h) (rh : Preserves p h) : Cell p (fun x => U x ∧ h x ≤ 0) := by
  constructor
  · intro x y hx hy t ht ht'
    exact ⟨hu.conv x y hx.1 hy.1 t ht ht',(ah.interp x y t).le.trans
      ((mix_mono ht ht' hx.2 hy.2).trans_eq (mix_same 0 t))⟩
  · obtain ⟨l,gl,hl,hw⟩ := hu.finite
    refine ⟨clipped h l,clipped_grid rh gl,clipped_in ah hu.conv hl,?_⟩
    intro f af hf x hx
    obtain ⟨a,ha,h⟩ := multiplier af hf
    have e := hw _ (af.sub (ah.scale a)) (fun y iy => sub_nonpos.mpr (h y iy)) x hx.1
    exact (sub_nonpos.mp e).trans (mul_nonpos_of_nonneg_of_nonpos ha hx.2)

end Recharge
