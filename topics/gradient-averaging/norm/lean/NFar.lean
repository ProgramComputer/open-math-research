import NGlobal
import NLower

/-!
The lower example is slightly inside a ball of radius D. Rescale it to
give a strict endpoint excess. For outputs with time at least q, a fixed
scalar Huber example gives the larger uniform lower bound 1/(D-q)^2.
-/
noncomputable section
namespace Stationarity
open Average

theorem witness : ∃ a ∈ GapsNorm 1 1 h (Last 3), B < a := by
  obtain ⟨x,g,v,p,m,r,n⟩ := lower
  let l := (D^2 + Average.sq (x 0))/(2*D)
  have hd : 0 < D := by norm_num [D]
  have hl : 0 < l := div_pos (add_pos_of_pos_of_nonneg (pow_pos hd _) (snn _))
    (mul_pos (by norm_num) hd)
  have lt : l < D := by
    apply (div_lt_iff₀ (by linarith only [hd] : (0:ℝ) < 2*D)).mpr
    linarith only [r]
  have rad : Average.sq (x 0) ≤ l^2 := by
    unfold l
    rw [div_pow]
    apply (le_div_iff₀ (pow_pos (mul_pos (by norm_num) hd) 2)).mpr
    linarith only [sq_nonneg (D^2 - Average.sq (x 0))]
  refine ⟨_, dilate (by decide) last_valid p.plan m hl rad, ?_⟩
  rw [n]
  unfold B
  exact one_div_lt_one_div_of_lt (pow_pos hl _) (by nlinarith)

namespace Scalar

variable {σ : Fin 4 → ℝ}

def pos (σ : Fin 4 → ℝ) (i : ℕ) : ℝ :=
  match i with
  | 0 => D-q
  | 1 => D-q-14/9
  | 2 => D-q-14/9-11/6
  | 3 => 1-q+time σ
  | _ => 0

def points (σ : Fin 4 → ℝ) (i : ℕ) : V 1 := fun _ => pos σ i
def grad (i : ℕ) : V 1 := fun _ => if i = 4 then 0 else 1
def val (σ : Fin 4 → ℝ) (i : ℕ) : ℝ := if i = 4 then 0 else pos σ i - 1/2

lemma valid (σ : Fin 4 → ℝ) : Plan σ (points σ) grad := by
  constructor
  · funext i
    simp [grad]
  · funext i
    simp [points,pos,grad]
  · funext i
    simp [points,pos,grad]
  · funext i
    simp [points,pos,grad,drift,D,time]
    ring
  · funext i
    simp [points,pos]

lemma big (far : q ≤ time σ) (i : ℕ) (hi : i < 4) : 1 ≤ pos σ i := by
  have b : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases b with rfl|rfl|rfl|rfl <;> norm_num [pos,D,q]
  unfold q at far
  linarith

lemma checks (far : q ≤ time σ) : Data (points σ) grad (val σ) := by
  intro i j
  generalize hi : i.val = m
  generalize hj : j.val = n
  have i0 : m < 4 ∨ m = 4 := by omega
  have j0 : n < 4 ∨ n = 4 := by omega
  clear hi hj
  rcases i0 with u|rfl <;> rcases j0 with t|rfl
  · simp [C,Average.sq,dot,points,grad,val,u.ne,t.ne]
  · simp [C,Average.sq,dot,points,grad,val,u.ne]
    linarith only [big far m u]
  · simp [C,Average.sq,dot,points,grad,val,t.ne,show pos σ 4 = 0 from rfl]
  · simp [C,Average.sq,dot]

theorem example_far (hs : Simplex σ) (far : q ≤ time σ) :
    1 / (D-q)^2 ∈ GapsNorm 1 1 h σ := by
  have z := dilate (by decide) hs (valid σ) (checks far) (l:=D-q) (by norm_num [D,q])
    (by simp [Average.sq,dot,points,pos,pow_two])
  rwa [show Average.sq (grad 3) = 1 by simp [Average.sq,dot,grad]] at z

end Scalar
end Stationarity
