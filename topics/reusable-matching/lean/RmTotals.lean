import RmConditional

noncomputable section
namespace Reuse
open scoped Classical
variable {R V T : Type} [Fintype R] [Fintype V] [LinearOrder V] [Fintype T]
variable {D : RankKit R} {c : V → ℝ} {z : V → T → ℝ} {A : (V → R) → V → T → ℝ}

namespace RankKit
variable (D : RankKit R) (c : V → ℝ) (z : V → T → ℝ) (A : (V → R) → V → T → ℝ)

def paid (_D : RankKit R) (A : (V → R) → V → T → ℝ) (r : V → R) (t : T) (w : V → ℝ) : ℝ := ∑ v, A r v t * w v
def rest (r : V → R) (u : V) (t : T) : ℝ :=
  D.paid A r t c - D.capt c A r u t c

def W : ℝ := D.av (fun r => reward c (A r))
def X : ℝ := D.av (fun r => ∑ t, D.paid A r t (D.bonus c r))
def L : ℝ := ∑ u, ∑ t, z u t * (c u * D.av (fun r => D.pre c A r u t))
def C : ℝ := ∑ u, ∑ t, z u t * D.av (fun r => D.capt c A r u t c)
def P : ℝ := ∑ u, ∑ t, z u t * (c u * D.mass c A u t)
def B : ℝ := D.W c A - D.C c z A
end RankKit
end Reuse
