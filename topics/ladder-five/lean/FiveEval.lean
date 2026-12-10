import FivePacked
namespace Five.Packed
open Ladder
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000
variable {w : ℕ} {y x z : ℝ} {u v : Code}

theorem repHom (hu : Rep w y u (x*z)) (hv : Rep w y v z) (d : ℕ) (p : Co)
    (h : p.length ≤ d+1) : Rep w y (hom u v d p) (ev x p * z^d) := by
  induction d generalizing p with
  | zero =>
    cases p with
    | nil => simpa [hom,ev] using repC w y 0
    | cons a p =>
      simp at h
      subst p
      simpa [hom,ev] using repC w y a
  | succ d ih =>
    cases p with
    | nil => simpa [hom,ev] using repC w y 0
    | cons a p =>
      rw [hom,ev,show ((a:ℝ)+x*ev x p)*z^(d+1) = a*z^(d+1) + x*z*(ev x p*z^d) by ring]
      exact ((repC w y a).mul (hv.pow _)).add (hu.mul (ih p (by simpa using h)))

theorem repSum {n : ℕ} (f : Fin n → Code) (g : Fin n → ℝ)
    (h : ∀ i, Rep w y (f i) (g i)) : Rep w y (sumC n f) (∑ i, g i) := by
  induction n with
  | zero => simpa [sumC] using repC w y 0
  | succ n ih =>
    rw [sumC,Fin.sum_univ_castSucc]
    exact (ih _ (fun i => g i.castSucc) (fun i => h i.castSucc)).add (h _)

structure Rows (x : ℝ) (f : ℕ → ℝ) : Prop where
  start : ∀ i : Fin 21, f i.val = ev x (initial i)
  step : ∀ n, f (n+21) = ∑ i : Fin 21, ev x (lagCoeffs i) * f (n+(20-i.val))

theorem ilen : ∀ i : Fin 21, (initial i).length ≤ i.val+1 := by decide +kernel
theorem llen : ∀ i : Fin 21, (lagCoeffs i).length ≤ (i.val+1)+1 := by decide +kernel
variable {f : ℕ → ℝ}
theorem repHistory (hu : Rep w y u (x*z)) (hv : Rep w y v z) (hf : Rows x f)
    (n i : ℕ) (hi : i < 21) :
    Rep w y (history u v n i) (f (n+(20-i)) * z^(n+(20-i))) := by
  induction n generalizing i with
  | zero =>
    rw [history, dif_pos hi, zero_add, hf.start ⟨20-i,by omega⟩]
    exact repHom hu hv _ _ (ilen ⟨20-i, by omega⟩)
  | succ n ih =>
    rw [history]
    split
    · subst i
      rw [show n+1+(20-0) = n+21 by omega,hf.step,Finset.sum_mul]
      apply repSum
      intro j
      have h := (repHom hu hv _ _ (llen j)).mul (ih j.val j.isLt)
      convert h using 1
      rw [show z^(n+21) = z^(j.val+1)*z^(n+(20-j.val)) by rw [← pow_add]; congr 1; omega]
      ring
    · rw [show n+1+(20-i) = n+(20-(i-1)) by omega]
      exact ih _ (by omega)
theorem repRow (hu : Rep w y u (x*z)) (hv : Rep w y v z) (hf : Rows x f) (n : ℕ) :
    Rep w y (row u v n) (f n * z^n) := by
  rw [row]
  split
  · rename_i hn
    rw [hf.start ⟨n,hn⟩]
    exact repHom hu hv n _ (ilen ⟨n,hn⟩)
  · have h := repHistory hu hv hf (n-20) 0 (by omega)
    rwa [show n-20+(20-0) = n by omega] at h

noncomputable def D (f : ℕ → ℝ) (n : ℕ) := f (n+1)^2 - f n * f (n+2)
theorem repDet (hu : Rep w y u (x*z)) (hv : Rep w y v z) (hf : Rows x f) (n : ℕ) :
    Rep w y (det u v n) (D f n * z^(2*n+2)) := by
  have h := ((repRow hu hv hf (n+1)).pow 2).sub ((repRow hu hv hf n).mul (repRow hu hv hf (n+2)))
  unfold det D
  convert h using 1
  ring
end Five.Packed
