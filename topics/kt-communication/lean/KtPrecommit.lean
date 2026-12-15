import KtPrefix

/-! A fixed threshold A works for every schedule whose first coordinate
at the kink round is at most A. -/
namespace Split

theorem kink_valid_le {A X b y : ℝ} (ha : X ≤ A) (hb : b^2 = 1) (hy : b*y ≤ 0) :
    Valid (kink A b) (-1,0) (X,y) := by
  have h := kink_valid (X := A) hb hy
  refine ⟨h.1, h.2.1, ?_⟩
  intro u
  simp only [kink]
  rw [max_eq_left (show -A + b*y ≤ -X by linarith)]
  exact le_trans (le_of_eq (by ring : -X + -1*(u.1-X) + 0*(u.2-y) = -u.1))
    (le_max_left _ _)

/-- Each loss is at least -X at its own agent and at least -A+Y at
the other agent. Both losses vanish at the origin. -/
theorem cost_kink_le {A X Y : ℝ} (ha : X ≤ A) (hx : 0 ≤ X) :
    -A + Y/2 ≤ cost (kink A (-1), kink A 1) (symm X Y) := by
  simp only [cost, kink, symm, Prod.fst_zero, Prod.snd_zero, neg_one_mul, one_mul,
    neg_neg, neg_zero, add_zero]
  rw [max_eq_left (neg_nonpos.mpr (hx.trans ha))]
  linarith only [ha, le_max_left (-X) (-A + -Y), le_max_right (-X) (-A + Y)]

theorem legal_precommit (F : K) (q : ℕ → ℕ) (n : ℕ) {d A X Y : ℝ}
    (hd : 0 ≤ d) (hd' : d ≤ 1) (ha : X ≤ A) (hy : 0 ≤ Y)
    (hp : play F q (signal n d) (n+1) = symm X Y) :
    Legal F q (attack n d A) (signal n d) := by
  intro i
  by_cases hi : i = n+1
  · subst i
    rw [hp]
    simp [attack, signal, symm]
    exact ⟨kink_valid_le ha (by norm_num) (by linarith),
      kink_valid_le ha (by norm_num) (by linarith)⟩
  · have same : attack n d A i = attack n d X i := by simp [attack, hi]
    rw [same]
    exact legal_attack F q n hd hd' hy hp i

end Split
