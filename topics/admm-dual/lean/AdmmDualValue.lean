import AdmmDualQuestion

/-!
# The dual objective as an infimum

The comparison in DualClaim gives a common lower bound for all Lagrangian
values at the final multiplier. This proves the infimum is a real number.
The comparison and the bound on the difference of dual values are equivalent
for any proposed error bound.
-/

open scoped InnerProductSpace
namespace Admm

section

variable {X Z H : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Finite values of the unaugmented Lagrangian in equation (2).
The infimum over this set is the dual objective when the set is nonempty
and bounded below. -/
def lagrangianValues (D : Set X) (E : Set Z) (f : X → ℝ) (g : Z → ℝ)
    (A : X →ₗ[ℝ] H) (B : Z →ₗ[ℝ] H) (b l : H) : Set ℝ :=
  {r | ∃ u ∈ D, ∃ v ∈ E, r = f u + g v + ⟪l, A u + B v - b⟫_ℝ}

/-- The primal optimum is a minimum at the saddle multiplier. Comparing
with each competitor at l gives exactly the dual objective error bound.
The boundedness clause prevents use of the default real infimum of an
unbounded set. No minimizer at l is required. -/
theorem dualGap_iff {D : Set X} {E : Set Z} {f : X → ℝ} {g : Z → ℝ}
    {A : X →ₗ[ℝ] H} {B : Z →ₗ[ℝ] H} {b : H} {xs : X} {zs : Z} {ls : H}
    (hxs : xs ∈ D) (hzs : zs ∈ E) (hfeas : A xs + B zs = b)
    (hsad : ∀ u ∈ D, ∀ v ∈ E, f xs + g zs ≤ f u + g v + ⟪ls, A u + B v - b⟫_ℝ)
    (l : H) (bound : ℝ) :
    (∀ u ∈ D, ∀ v ∈ E,
      f xs + g zs - (f u + g v + ⟪l, A u + B v - b⟫_ℝ) ≤ bound) ↔
    BddBelow (lagrangianValues D E f g A B b l) ∧
      sInf (lagrangianValues D E f g A B b ls) -
        sInf (lagrangianValues D E f g A B b l) ≤ bound := by
  have mem (p : H) : f xs + g zs ∈ lagrangianValues D E f g A B b p := by
    exact ⟨xs, hxs, zs, hzs, by simp [hfeas]⟩
  have hmin : IsLeast (lagrangianValues D E f g A B b ls) (f xs + g zs) := by
    refine ⟨mem ls, ?_⟩
    rintro _ ⟨u, hu, v, hv, rfl⟩
    exact hsad u hu v hv
  rw [hmin.csInf_eq, sub_le_comm (a := f xs + g zs) (c := bound)]
  constructor
  · intro h
    have hlower : ∀ r ∈ lagrangianValues D E f g A B b l, f xs + g zs - bound ≤ r := by
      rintro _ ⟨u, hu, v, hv, rfl⟩
      exact sub_le_comm.mp (h u hu v hv)
    exact ⟨⟨_, fun _ hr => hlower _ hr⟩, le_csInf ⟨_, mem l⟩ hlower⟩
  · rintro ⟨hb, h⟩ u hu v hv
    exact sub_le_comm.mpr (h.trans (csInf_le hb ⟨u, hu, v, hv, rfl⟩))

end

/-- The same claim using the infimum of each Lagrangian. The final infimum
is required to be finite. At the saddle point the infimum is attained. -/
def DualInfimumClaim : Prop :=
  ∀ {X Z H : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (D : Set X) (E : Set Z) (f : X → ℝ) (g : Z → ℝ)
    (A : X →ₗ[ℝ] H) (B : Z →ₗ[ℝ] H) (b : H)
    (c₁ c₂ t : ℝ) (N : ℕ) (xs : X) (zs : Z) (ls : H)
    (x : ℕ → X) (z : ℕ → Z) (l : ℕ → H),
    0 < c₁ → 0 < c₂ → 0 < t → t ≤ c₁ → 4 ≤ N →
    Relative D f A c₁ → Relative E g B c₂ →
    xs ∈ D → zs ∈ E → A xs + B zs = b →
    (∀ u ∈ D, ∀ v ∈ E, f xs + g zs ≤ f u + g v + ⟪ls, A u + B v - b⟫_ℝ) →
    (∀ k < N,
      x (k + 1) ∈ D ∧ z (k + 1) ∈ E ∧
      (∀ u ∈ D,
        f (x (k + 1)) + ⟪l k, A (x (k + 1))⟫_ℝ +
            t / 2 * ‖A (x (k + 1)) + B (z k) - b‖ ^ 2 ≤
          f u + ⟪l k, A u⟫_ℝ + t / 2 * ‖A u + B (z k) - b‖ ^ 2) ∧
      (∀ v ∈ E,
        g (z (k + 1)) + ⟪l k, B (z (k + 1))⟫_ℝ +
            t / 2 * ‖A (x (k + 1)) + B (z (k + 1)) - b‖ ^ 2 ≤
          g v + ⟪l k, B v⟫_ℝ + t / 2 * ‖A (x (k + 1)) + B v - b‖ ^ 2) ∧
      l (k + 1) = l k + t • (A (x (k + 1)) + B (z (k + 1)) - b)) →
    BddBelow (lagrangianValues D E f g A B b (l N)) ∧
      sInf (lagrangianValues D E f g A B b ls) -
        sInf (lagrangianValues D E f g A B b (l N)) ≤
        (‖l 0 - ls‖ ^ 2 + t ^ 2 * ‖B (z 0 - zs)‖ ^ 2) /
          (4 * (N : ℝ) * t + 2 * c₁ * c₂ / (c₁ + c₂))

universe u v w

/-- Apply the pointwise equivalence to the final multiplier and the
conjectured error bound. -/
theorem toInfimum (h : DualClaim.{u, v, w}) : DualInfimumClaim.{u, v, w} := by
  intro X Z H _ _ _ _ _ _ D E f g A B b c₁ c₂ t N xs zs ls x z l
    hc₁ hc₂ ht htc hN hf hg hxs hzs hfeas hsad hsteps
  exact (dualGap_iff hxs hzs hfeas hsad (l N) _).mp
    (h D E f g A B b c₁ c₂ t N xs zs ls x z l
      hc₁ hc₂ ht htc hN hf hg hxs hzs hfeas hsad hsteps)

end Admm
