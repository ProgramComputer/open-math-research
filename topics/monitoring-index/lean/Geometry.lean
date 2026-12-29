import MonitorClaim
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Concavity converts three price tests into a bound for all future beliefs. -/
noncomputable section
namespace Monitor

lemma rows : Positive A ∧ Positive B ∧ Positive C := by
  norm_num [Positive,Valid,A,B,C]

lemma av : Valid A := rows.1.1
lemma bv : Valid B := rows.2.1.1
lemma cv : Valid C := rows.2.2.1

lemma advance_ok {b : Vec} (hb : Valid b) : Valid (advance b) := by
  obtain ⟨hx,hy,hz,hs⟩ := hb
  refine ⟨?_,?_,?_,?_⟩
  all_goals unfold advance
  all_goals norm_num [A,B,C]
  all_goals linarith

lemma concavity : Concave := by
  intro u v _ _ t ht ht'
  have h := mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht'))
    (add_nonneg (add_nonneg (sq_nonneg (u.x - v.x)) (sq_nonneg (u.y - v.y)))
      (sq_nonneg (u.z - v.z)))
  simp only [H,dot,mix]
  linarith only [h]

lemma bounds {b : Vec} (hb : Valid b) : 0 ≤ H b ∧ H b ≤ 1 := by
  obtain ⟨hx,hy,hz,hs⟩ := hb
  unfold H dot
  constructor
  · nlinarith [mul_nonneg hx hy, mul_nonneg hx hz, mul_nonneg hy hz,
      congrArg (fun x : ℝ => x*x) hs]
  · nlinarith [sq_nonneg b.x, sq_nonneg b.y, sq_nonneg b.z]

def blend (b u v w : Vec) : Vec :=
  ⟨b.x*u.x + b.y*v.x + b.z*w.x, b.x*u.y + b.y*v.y + b.z*w.y,
    b.x*u.z + b.y*v.z + b.z*w.z⟩

lemma advances (b u v w : Vec) :
    advance (blend b u v w) = blend b (advance u) (advance v) (advance w) := by
  simp only [advance,blend,Vec.mk.injEq]
  constructor
  · ring
  · constructor <;> ring

def fourth (b : Vec) := advance (advance (advance (advance b)))
def row4 (a : Vec) := advance (advance (advance a))

lemma fourth_hull (b : Vec) :
    fourth b = blend b (row4 A) (row4 B) (row4 C) := by
  change advance (advance (advance (blend b A B C))) = _
  rw [advances, advances, advances]
  rfl

lemma variance {b : Vec} (hb : Valid b) (u v w : ℝ) :
    (b.x*u + b.y*v + b.z*w)^2 ≤ b.x*u^2 + b.y*v^2 + b.z*w^2 := by
  obtain ⟨hx,hy,hz,hs⟩ := hb
  let m := b.x*u + b.y*v + b.z*w
  have e := congrArg (fun t : ℝ => t * m^2) hs
  have h := add_nonneg (add_nonneg (mul_nonneg hx (sq_nonneg (u-m)))
    (mul_nonneg hy (sq_nonneg (v-m)))) (mul_nonneg hz (sq_nonneg (w-m)))
  dsimp [m] at e h
  linarith only [e,h]

lemma jensen {b : Vec} (hb : Valid b) (u v w : Vec) :
    b.x*H u + b.y*H v + b.z*H w ≤ H (blend b u v w) := by
  have h := hb.2.2.2
  simp only [H,dot,blend]
  linarith only [h,variance hb u.x v.x w.x,variance hb u.y v.y w.y,variance hb u.z v.z w.z]

def drift (g : ℝ) (h b : Vec) := H (advance b) - g + dot (advance b) h - dot b h

lemma tail_test {g : ℝ} {h : Vec}
    (ha : 0 ≤ drift g h (row4 A)) (hb : 0 ≤ drift g h (row4 B))
    (hc : 0 ≤ drift g h (row4 C)) {b : Vec} (ok : Valid b) :
    0 ≤ drift g h (fourth b) := by
  rw [fourth_hull]
  have e := congrArg (fun t : ℝ => t*g) ok.2.2.2
  have pos := add_nonneg (add_nonneg (mul_nonneg ok.1 ha)
    (mul_nonneg ok.2.1 hb)) (mul_nonneg ok.2.2.1 hc)
  have j := jensen ok (advance (row4 A)) (advance (row4 B)) (advance (row4 C))
  unfold drift at pos ⊢
  rw [advances]
  have lin (u v w : Vec) :
      dot (blend b u v w) h = b.x*dot u h + b.y*dot v h + b.z*dot w h := by
    simp only [blend,dot]
    ring
  rw [lin,lin]
  linarith only [e,pos,j]

end Monitor
