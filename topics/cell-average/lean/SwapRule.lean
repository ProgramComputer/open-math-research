import Cubature

noncomputable section
namespace CellAverage

def swap (p : Poly) : Poly := fun w => p (fun i j => w j i)

theorem Degree.swap {p : Poly} {n : ℕ} (h : Degree n p) : Degree n (CellAverage.swap p) := by
  induction h with
  | zero => exact .zero
  | step i j a d _ ih => exact .step j i a (by omega) ih

theorem swap_rule {n : ℕ} {u : ℝ} (h : HasRule n u) : HasRule n (-u) := by
  obtain ⟨a,⟨t⟩,q,d,e,g⟩ := h
  let r : Cubature n (-u) a :=
    { count := t.count, x := t.y, y := t.x, w := t.w
      xCell := t.yCell, yCell := t.xCell, pos := t.pos
      evenMoments := by
        intro i j v
        have b : mono (-u) a (2*i) (2*j) = mono u a (2*j) (2*i) := by
          unfold mono
          ring
        rw [b,t.evenMoments j i (by omega)]
        apply Finset.sum_congr rfl
        intro l _
        ring }
  refine ⟨a,⟨r⟩,swap q,d.swap,?_,?_⟩
  · unfold val swap
    simpa only [val,one_pow] using e
  · have w : square (swap q) = swap (square q) := rfl
    have b (p : Poly) : residual (-u) a (swap p) = residual u a p := by
      unfold residual area boundary edgeX edgeY swap
      have l : (fun i j => moment j * moment i) = (fun i j => moment i * moment j) := by
        funext i j
        exact mul_comm _ _
      have x : (fun i j => endPt j * moment i) = (fun i j => moment i * endPt j) := by
        funext i j
        exact mul_comm _ _
      have y : (fun i j => moment j * endPt i) = (fun i j => endPt i * moment j) := by
        funext i j
        exact mul_comm _ _
      rw [l,x,y]
      ring
    rw [w,b,g]

end CellAverage
