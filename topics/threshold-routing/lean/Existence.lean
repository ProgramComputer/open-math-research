import Dirichlet

noncomputable section
namespace Routing.System
variable {M : System} {v w : Table} {D : ℝ}

def feasible (M : System) (D g : ℝ) : Prop :=
  ∃ u : Table, u 0 0 = 0 ∧ ∀ i j, M.valid i j → g ≤ M.drift D u i j

theorem cap (hD : 0 ≤ D) {B : ℝ}
    (hw : w 0 0 = 0) (hB : ∀ i j, M.valid i j → M.drift D w i j ≤ B) :
    ∀ g, M.feasible D g → g ≤ B := by
  rintro g ⟨v,hv,hl⟩
  obtain ⟨i,j,h,mx⟩ := M.largest (fun x y => v x y - w x y)
  have e := mx 0 0 ⟨Nat.zero_le _, Nat.zero_le _⟩
  rw [hv, hw, sub_self] at e
  exact (hl i j h).trans ((compare_at hD h e mx).trans (hB i j h))

theorem empty_shift {c : ℝ} (D : ℝ) (hc : 0 ≤ c) (e : v = M.tilt w c) :
    M.drift D v 0 0 ≤ M.drift D w 0 0 + (M.h+M.l)*c := by
  have m : ∀ x y, M.valid x y → v x y ≤ w x y + c := by
    intro x y _
    rw [e, tilt]
    exact add_le_add_right (mul_le_of_le_one_right hc (M.wall_le _)) _
  have t := rhs_shift (M := M) (i := 0) (j := 0) ⟨Nat.zero_le _, Nat.zero_le _⟩ m
  have e0 : v 0 0 = w 0 0 := by rw [e, tilt_empty]
  unfold drift
  rw [e0]
  push_cast at t
  linarith only [t]

/-- A uniform improvement off the empty state can absorb any strict
slack there. This identifies the missing equation at the optimal gain. -/
theorem balance (hD : 0 ≤ D) {g : ℝ} (good : IsLUB {x | M.feasible D x} g)
    (hv : v 0 0 = 0)
    (eq : ∀ i j, M.valid i j → 0 < i+j → M.drift D v i j = g) :
    M.drift D v 0 0 = g := by
  let b := M.drift D v 0 0
  have pos : 0 < M.h + M.l + M.gap := by linarith only [M.h0, M.l0, M.gap_pos]
  rcases lt_trichotomy b g with h | h | h
  · let c := (g-b)/(M.h+M.l+M.gap)
    have hc : 0 < c := div_pos (sub_pos.mpr h) pos
    have e : c * (M.h+M.l+M.gap) = g-b := div_mul_cancel₀ _ pos.ne'
    have hu (i j) (hij : M.valid i j) : M.drift D (M.tilt v c) i j ≤ g-c*M.gap := by
      by_cases hn : 0 < i+j
      · have p := wall_shift hD hc.le (w := v) rfl hij hn
        rw [eq _ _ hij hn] at p
        linarith only [p]
      rw [show i = 0 by omega, show j = 0 by omega]
      dsimp [b] at e
      linarith only [e, empty_shift D hc.le (M := M) (w := v) rfl]
    have h0 := (M.tilt_empty v c).trans hv
    exact False.elim ((sub_lt_self g (mul_pos hc M.gap_pos)).not_ge
      (good.2 (fun _ => cap hD h0 hu _)))
  · exact h
  let c := (b-g)/(M.h+M.l+M.gap)
  have hc : 0 < c := div_pos (sub_pos.mpr h) pos
  have e : c * (M.h+M.l+M.gap) = b-g := div_mul_cancel₀ _ pos.ne'
  let w := M.tilt v (-c)
  have ep : v = M.tilt w c := by
    funext x y
    simp [w, tilt]
  exfalso
  apply (lt_add_of_pos_right g (mul_pos hc M.gap_pos)).not_ge
  apply good.1
  refine ⟨w, (M.tilt_empty v _).trans hv, ?_⟩
  intro i j hij
  by_cases hn : 0 < i+j
  · have p := wall_shift hD hc.le ep hij hn
    rw [eq _ _ hij hn] at p
    exact p
  rw [show i = 0 by omega, show j = 0 by omega]
  dsimp [b] at e
  linarith only [e, empty_shift D hc.le ep]

theorem solve (M : System) (hD : 0 ≤ D) : ∃ g v, M.Bellman D g v := by
  let z : Table := fun _ _ => 0
  obtain ⟨B,_,h⟩ := M.bounded (M.drift D z)
  have h₀ : M.feasible D (-B) := ⟨z,rfl,fun i j h' => (h i j h').1⟩
  have h₁ : BddAbove {x | M.feasible D x} :=
    ⟨B,fun _ => cap hD (w := z) rfl (B := B) (fun i j h' => (h i j h').2) _⟩
  obtain ⟨g, hg⟩ := Real.exists_isLUB ⟨_, h₀⟩ h₁
  obtain ⟨u, hu, he⟩ := M.dirichlet hD g
  refine ⟨g,u,?_⟩
  intro i j hij
  have p : M.drift D u i j = g := by
    by_cases hn : 0 < i+j
    · exact he _ _ hij hn
    rw [show i = 0 by omega, show j = 0 by omega]
    exact balance hD hg hu he
  exact (eq_sub_iff_add_eq.mp p.symm)

end Routing.System
end
