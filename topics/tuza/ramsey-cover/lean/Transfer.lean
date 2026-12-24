import Fractional
open scoped Classical
namespace TriangleThreshold
open Finset
noncomputable section
variable {V E : Type*} {G : Graph V E} {N t i : ℕ} {w : E → ℕ}


/-- Natural numerators and an arbitrary positive common denominator.
The witness is a simple graph on some of the actual edge copies. -/
theorem arbitraryDenominator (p : 0 < N) (l : Lower G t)
    (hw : ∀ e ∈ G.edges, ∀ f ∈ G.edges, ∀ g ∈ G.edges, Triangle G e f g →
      N ≤ w e + w f + w g) :
    ∃ Q : Finset E, Q ⊆ G.edges ∧ t ≤ 2 * Q.card ∧
      ∃ A : E → E → Prop, TriangleFreeOn Q A ∧
        ∀ I : Finset E, I ⊆ Q → IndependentOn I A →
          4 * N * t + N * I.card ≤ 8 * ∑ e ∈ G.edges, w e := by
  have h : Weight G (fun e => 12 * w e) N := by
    intro e a f b g c T
    have := hw e a f b g c T
    change 12*N ≤ 12*w e + 12*w f + 12*w g
    omega
  obtain ⟨Q,s,u,A,r,z⟩ := ramseySaving p l h
  refine ⟨Q,s,u,A,r,fun I v y => ?_⟩
  have q := z I v y
  rw [← mul_sum] at q
  nlinarith only [q]

end
end TriangleThreshold
