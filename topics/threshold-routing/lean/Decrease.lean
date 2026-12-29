import Marginals

noncomputable section
namespace Routing.System
variable {M : System} {D g : ℝ} {v : Table}

theorem vertical_G (e : M.Bellman D g v) {i j : ℕ} (hi : i < M.a) (hj : j+1 < M.b) :
    M.lhs (D+1) (B (G v)) i j =
      M.h * B (G (M.high v)) i j + M.l * B (G (M.forced v)) i j := by
  have p := diagonal e hi (Nat.lt_of_succ_lt hj)
  have q := diagonal e hi hj
  unfold lhs at p q
  rw [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] at q
  have z : (j:ℝ)*G v i (j-1+1) = j * G v i j := by
    cases j with
    | zero => simp
    | succ j => rfl
  unfold lhs B
  linarith only [p,q,z]

theorem G_step (hD : 0 ≤ D) (e : M.Bellman D g v)
    {x y} (hx : x < M.a) (hy : y+1 < M.b) : G v x (y+1) ≤ G v x y := by
  obtain ⟨i,hi,j,hj,mx⟩ := box_max (M.a-1) (M.b-2) (fun i j => -B (G v) i j)
  have m (k l) (hk : k < M.a) (hl : l+1 < M.b) :
      B (G v) i j ≤ B (G v) k l :=
    neg_le_neg_iff.mp (mx k (by omega) l (by omega))
  have a : i < M.a := by omega
  have b : j+1 < M.b := by omega
  have c : j < M.b := by omega
  by_contra! t
  have hn : B (G v) i j < 0 := (m x y hx hy).trans_lt (sub_neg.mpr t)
  apply no_min (add_nonneg hD zero_le_one) (vertical_G e a b) hn
  · unfold B
    rw [G_high _ a c, G_high _ a b]
    split
    next h => exact m _ _ h b
    rw [sub_self]
    exact hn.le
  · unfold B
    rw [G_low _ a c, G_low _ a b, ite_eq_left b]
    split
    next h => exact m _ _ a h
    exact hn.le.trans (sub_nonneg.mpr (G_down hD e a b))
  · exact m _ _ (by omega) b
  · exact m _ _ a (by omega)

theorem G_dec (hD : 0 ≤ D) (e : M.Bellman D g v)
    {i j k} (hi : i < M.a) (hjk : j ≤ k) (hk : k < M.b) : G v i k ≤ G v i j := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact (G_step hD e hi hk).trans (ih (by omega))

end Routing.System
end
