import BPaper
import BScale

/-! Complementary areas for a CDF with possible jumps and flat portions. -/
noncomputable section
namespace Card

structure BoundedLaw (D : Fn) (M : ℝ) : Prop extends Cumulative D where
  pos : 0 ≤ M
  full : D M = 1
  top : ∀ x, D x ≤ 1

namespace BoundedLaw
variable {D : Fn} {M x y u v : ℝ}
variable (h : BoundedLaw D M)
include h

lemma qle (u : ℝ) : quant D u ≤ M :=
  csInf_le (show BddBelow {z : ℝ | 0 ≤ z ∧ min u 1 ≤ D z} from ⟨0,fun _ h' => h'.1⟩)
    ⟨h.pos,by rw [h.full];exact min_le_right _ _⟩

lemma qbound (u : ℝ) {z : ℝ}
    (hz : ∀ x, 0 ≤ x → min u 1 ≤ D x → z ≤ x) : z ≤ quant D u :=
  le_csInf (s := {x : ℝ | 0 ≤ x ∧ min u 1 ≤ D x})
    ⟨M,h.pos,by rw [h.full];exact min_le_right _ _⟩ fun x hx => hz x hx.1 hx.2

lemma cumQ : Cumulative (quant D) := by
  refine ⟨?_,?_⟩
  · intro u v uv
    apply h.qbound v
    intro x x0 hx
    exact csInf_le (s := {z : ℝ | 0 ≤ z ∧ min u 1 ≤ D z})
      ⟨0,fun _ h' => h'.1⟩ ⟨x0, (min_le_min uv le_rfl).trans hx⟩
  intro u hu
  exact le_antisymm
    (csInf_le (s := {z : ℝ | 0 ≤ z ∧ min u 1 ≤ D z})
      ⟨0,fun _ h' => h'.1⟩ ⟨le_rfl,(min_le_left _ _).trans (hu.trans (h.nn 0))⟩)
    (h.qbound u fun _ h' _ => h')

omit h in
lemma before (hx : 0 ≤ x) (lt : x < quant D u) : D x ≤ u := by
  by_contra! gt
  exact lt.not_ge (csInf_le (s := {z : ℝ | 0 ≤ z ∧ min u 1 ≤ D z})
    ⟨0,fun _ h' => h'.1⟩ ⟨hx,(min_le_left _ _).trans gt.le⟩)

lemma after (hu : u ≤ 1) (lt : quant D u < x) : u ≤ D x := by
  by_contra! gt
  apply lt.not_ge
  apply h.qbound
  intro z _ hz
  rw [min_eq_left hu] at hz
  exact le_of_not_ge fun zx => gt.not_ge (hz.trans (h.mono zx))

lemma qarea (uv : u ≤ v) (hv : v ≤ 1) :
    u * (quant D v-quant D u) ≤ area D (quant D v)-area D (quant D u) ∧
    area D (quant D v)-area D (quant D u) ≤ v * (quant D v-quant D u) := by
  have hq := h.cumQ.mono uv
  let w := fun t => min (D t) v
  have hu := uv.trans hv
  have mw : Monotone w := fun _ _ ab => min_le_min (h.mono ab) le_rfl
  constructor
  · have a := separate (F := fun t => u*t) (G := area D) (f := fun t => max (D t) u)
      (g := D) hq (fun _ _ ab => max_le_max (h.mono ab) le_rfl)
      (by
        intro i j hi ij _
        rcases ij.eq_or_lt with rfl|lt
        · simp
        linarith [mul_le_mul_of_nonneg_left (le_max_right (D j) u) (sub_nonneg.mpr lt.le)])
      (fun _ _ _ ij _ => by linarith [h.toCumulative.lower ij])
      (fun _ hx _ => max_eq_left (h.after hu hx)) h.mono
    linarith
  · have a := separate (F := area D) (G := fun t => v*t) (f := D)
      (g := w) hq h.mono
      (fun _ _ _ ij _ => by linarith [h.toCumulative.upper ij])
      (fun i j _ ij _ => by
        dsimp [w]
        linarith [mul_le_mul_of_nonneg_left (min_le_right (D i) v) (sub_nonneg.mpr ij)])
      (fun _ hx hy => (min_eq_left ((before (D := D)) ((h.cumQ.nn u).trans hx.le) hy)).symm) mw
    linarith

lemma complementary (hu : 0 ≤ u) (hu' : u ≤ 1) :
    area (quant D) u = u * quant D u - area D (quant D u) := by
  let A := fun t => t * quant D t - area D (quant D t)
  have h0 : A 0 = 0 := by
    simp [A, h.cumQ.zero 0 le_rfl,h.toCumulative.area_zero 0 le_rfl]
  have hm : ∀ x y, (0 : ℝ) ≤ x → x ≤ y → y ≤ u → quant D x ≤ quant D y :=
    fun _ _ _ xy _ => h.cumQ.mono xy
  have id : area (quant D) u - area (quant D) 0 = A u - A 0 := by
    apply le_antisymm
    · apply sandwich (F := area (quant D)) (G := A) hu (quant D) _ _ hm
      · exact fun _ _ _ xy _ => by linarith [h.cumQ.upper xy]
      · intro x y _ xy yu
        dsimp [A]
        linarith [(h.qarea xy (yu.trans hu')).2]
    · apply sandwich (F := A) (G := area (quant D)) hu (quant D) _ _ hm
      · intro x y _ xy yu
        dsimp [A]
        linarith [(h.qarea xy (yu.trans hu')).1]
      · exact fun _ _ _ xy _ => by linarith [h.cumQ.lower xy]
  rwa [h0,h.cumQ.area_zero 0 le_rfl,sub_zero,sub_zero] at id

end BoundedLaw

lemma shiftedArea {D G : Fn} {x y u : ℝ} (h : Cumulative D) (k : Cumulative G)
    (xy : x ≤ y) (same : ∀ t, x < t → t < y → D t = G t + u) :
    area D y - area D x = area G y - area G x + (y-x)*u := by
  simpa using (area_scale (q := 0) (u := u) h k (show (0:ℝ)<1 by norm_num) xy
    (by simpa using same))

lemma flatArea {D : Fn} {x y u : ℝ} (h : Cumulative D)
    (xy : x ≤ y) (same : ∀ t, x < t → t < y → D t = u) :
    area D y - area D x = (y-x)*u := by
  have hz : Cumulative (fun _ => 0) := ⟨fun _ _ _ => le_rfl,fun _ _ => rfl⟩
  have a := shiftedArea (u := u) h hz xy (by simpa using same)
  linarith [hz.upper xy,hz.lower xy]

lemma BoundedLaw.tail_area {D : Fn} {M u : ℝ} (h : BoundedLaw D M)
    (hu : 0 ≤ u) (hu' : u ≤ 1) :
    area (quant D) 1-area (quant D) u =
      (1-u)*M - area (fun t => max 0 (D t-u)) M := by
  let G := fun t => max 0 (D t-u)
  have hg : Cumulative G := by
    refine ⟨fun _ _ xy => max_le_max le_rfl (sub_le_sub_right (h.mono xy) _),?_⟩
    intro x hx
    exact max_eq_left (by rw [h.zero _ hx];linarith)
  have a := flatArea (u := 1) h.toCumulative (h.qle 1)
    (fun t ht _ => le_antisymm (h.top t) (h.after le_rfl ht))
  have b := flatArea (u := 0) hg (h.cumQ.nn u)
    (fun _ ht ht' => max_eq_left (sub_nonpos.mpr (BoundedLaw.before (D := D) ht.le ht')))
  have c := shiftedArea (u := u) h.toCumulative hg (h.qle u) (by
    intro t ht _
    unfold G
    rw [max_eq_right (sub_nonneg.mpr (h.after hu' ht))]
    ring)
  change _ = _ - area G M
  rw [h.complementary zero_le_one le_rfl,h.complementary hu hu']
  linarith [hg.area_zero 0 le_rfl]

end Card
