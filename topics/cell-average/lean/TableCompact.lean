import CellPoly

/-!
For limits of finite coefficient tables, it suffices to keep selecting
indices at least as large as the current index. This keeps every tail
estimate valid and allows a new selection for each coordinate.
-/

noncomputable section
namespace CellAverage

def Near (f : ℕ → ℝ) (x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, |f n - x| < ε

namespace Near

variable {f g : ℕ → ℝ} {x y : ℝ}

theorem const (x : ℝ) : Near (fun _ => x) x := by
  intro ε hε
  exact ⟨0, fun _ _ => by simpa only [sub_self, abs_zero] using hε⟩

theorem comp (hf : Near f x) {σ : ℕ → ℕ} (hσ : ∀ n, n ≤ σ n) :
    Near (fun n => f (σ n)) x := by
  intro ε hε
  obtain ⟨N, hN⟩ := hf ε hε
  exact ⟨N, fun n hn => hN _ (hn.trans (hσ n))⟩

theorem le (hf : Near f x) (hg : Near g y) (h : ∀ n, f n ≤ g n) : x ≤ y := by
  by_contra! hy
  have hd : 0 < (x - y) / 2 := half_pos (sub_pos.mpr hy)
  obtain ⟨N, hN⟩ := hf _ hd
  obtain ⟨M, hM⟩ := hg _ hd
  have a := (abs_lt.mp (hN (max N M) (le_max_left _ _))).1
  have b := (abs_lt.mp (hM (max N M) (le_max_right _ _))).2
  linarith only [a, b, h (max N M)]

theorem nonneg (hf : Near f x) (h : ∀ n, 0 ≤ f n) : 0 ≤ x :=
  (const 0).le hf h

theorem unique (hf : Near f x) (hg : Near f y) : x = y :=
  le_antisymm (hf.le hg (fun _ => le_rfl)) (hg.le hf (fun _ => le_rfl))

theorem add (hf : Near f x) (hg : Near g y) :
    Near (fun n => f n + g n) (x + y) := by
  intro ε hε
  obtain ⟨N, hN⟩ := hf _ (half_pos hε)
  obtain ⟨M, hM⟩ := hg _ (half_pos hε)
  refine ⟨max N M, ?_⟩
  intro n hn
  obtain ⟨a,b⟩ := abs_lt.mp (hN n (le_of_max_le_left hn))
  obtain ⟨c,d⟩ := abs_lt.mp (hM n (le_of_max_le_right hn))
  apply abs_lt.mpr
  constructor <;> linarith only [a,b,c,d]

theorem sub (hf : Near f x) (hg : Near g y) :
    Near (fun n => f n - g n) (x - y) := by
  intro ε hε
  obtain ⟨N, hN⟩ := hf _ (half_pos hε)
  obtain ⟨M, hM⟩ := hg _ (half_pos hε)
  refine ⟨max N M, ?_⟩
  intro n hn
  obtain ⟨a,b⟩ := abs_lt.mp (hN n (le_of_max_le_left hn))
  obtain ⟨c,d⟩ := abs_lt.mp (hM n (le_of_max_le_right hn))
  apply abs_lt.mpr
  constructor <;> linarith only [a,b,c,d]

theorem mul (hf : Near f x) (hg : Near g y) :
    Near (fun n => f n * g n) (x * y) := by
  intro ε hε
  let L := |y| + 1 + |x|
  have hL : 0 < L := by unfold L; positivity
  let δ := ε / L
  have hd : 0 < δ := div_pos hε hL
  obtain ⟨N, hN⟩ := hf _ hd
  obtain ⟨M, hM⟩ := hg _ (lt_min_iff.mpr ⟨hd, zero_lt_one⟩)
  refine ⟨max N M, ?_⟩
  intro n hn
  have a := hN n (le_of_max_le_left hn)
  obtain ⟨b,c⟩ := lt_min_iff.mp (hM n (le_of_max_le_right hn))
  have d : |g n| ≤ |y| + 1 := by
    calc
      |g n| = |y + (g n - y)| := by rw [add_sub_cancel]
      _ ≤ |y| + |g n - y| := abs_add_le _ _
      _ ≤ |y| + 1 := by gcongr
  calc
    |f n * g n - x * y| = |(f n - x) * g n + x * (g n - y)| := by ring_nf
    _ ≤ |(f n - x) * g n| + |x * (g n - y)| := abs_add_le _ _
    _ = |f n - x| * |g n| + |x| * |g n - y| := by rw [abs_mul,abs_mul]
    _ < δ * (|y| + 1) + |x| * δ := add_lt_add_of_lt_of_le
      ((mul_le_mul_of_nonneg_left d (abs_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_right a (by positivity)))
      (mul_le_mul_of_nonneg_left b.le (abs_nonneg _))
    _ = δ * L := by unfold L; ring
    _ = ε := div_mul_cancel₀ _ hL.ne'

end Near

/-- Use the supremum of the thresholds attained in every tail.
Every tail contains values arbitrarily close to that supremum. -/
private theorem scalar_compact (f : ℕ → ℝ) (h : ∀ n, |f n| ≤ 1) :
    ∃ (σ : ℕ → ℕ) (x : ℝ), (∀ n, n ≤ σ n) ∧ Near (fun n => f (σ n)) x := by
  let S : Set ℝ := {t | ∀ N : ℕ, ∃ n ≥ N, t ≤ f n}
  have hS : S.Nonempty := ⟨-1, fun N => ⟨N, le_rfl, (abs_le.mp (h N)).1⟩⟩
  have hb : BddAbove S := by
    refine ⟨1, ?_⟩
    intro t ht
    obtain ⟨n, _, hn⟩ := ht 0
    exact hn.trans (abs_le.mp (h n)).2
  let x := sSup S
  have visit (ε : ℝ) (he : 0 < ε) (N : ℕ) : ∃ n ≥ N, |f n - x| < ε := by
    have upper : x + ε ∉ S := fun h' => (lt_add_of_pos_right x he).not_ge (le_csSup hb h')
    obtain ⟨M, hM⟩ := not_forall.mp upper
    obtain ⟨t, ht, htx⟩ := exists_lt_of_lt_csSup hS (sub_lt_self x he)
    obtain ⟨n, hn, htn⟩ := ht (max M N)
    have hu : f n < x + ε := lt_of_not_ge (fun hv => hM ⟨n, le_of_max_le_left hn, hv⟩)
    exact ⟨n, le_of_max_le_right hn, abs_lt.mpr ⟨by linarith only [htx,htn],
      by linarith only [hu]⟩⟩
  have sel (n : ℕ) : ∃ m ≥ n, |f m - x| < 1 / ((n : ℝ) + 1) :=
    visit _ (by positivity) n
  let σ := fun n => Classical.choose (sel n)
  refine ⟨σ, x, fun n => (Classical.choose_spec (sel n)).1, ?_⟩
  intro ε he
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt he
  refine ⟨N, ?_⟩
  intro n hn
  have bound := one_div_le_one_div_of_le (by positivity : 0 < (N : ℝ) + 1)
    (add_le_add_left (Nat.cast_le.mpr hn) 1)
  exact (Classical.choose_spec (sel n)).2.trans (bound.trans_lt hN)

/-- On inserting a coordinate, refine the old selection and change
the candidate limit at only the new coordinate. -/
private theorem compact_on (A : ℕ → Table) (s : Finset (ℕ × ℕ))
    (h : ∀ n i j, (i,j) ∈ s → |A n i j| ≤ 1) :
    ∃ (σ : ℕ → ℕ) (B : Table), (∀ n, n ≤ σ n) ∧
      ∀ i j, (i,j) ∈ s → Near (fun n => A (σ n) i j) (B i j) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨id, fun _ _ => 0, fun _ => le_rfl, by simp⟩
  | insert p s hp ih =>
    obtain ⟨σ, B, hσ, hB⟩ := ih (fun n i j hij => h n i j (Finset.mem_insert_of_mem hij))
    obtain ⟨τ, x, hτ, hx⟩ := scalar_compact (fun n => A (σ n) p.1 p.2)
      (fun n => h _ _ _ (by simp))
    refine ⟨fun n => σ (τ n), fun i j => if (i,j) = p then x else B i j,
      fun n => (hτ n).trans (hσ _), ?_⟩
    intro i j hij
    rcases Finset.mem_insert.mp hij with heq | hin
    · subst p
      simpa using hx
    · have hne : (i,j) ≠ p := fun e => hp (e ▸ hin)
      simpa [hne] using (hB i j hin).comp hτ

theorem table_compact (A : ℕ → Table) (k : ℕ)
    (h : ∀ n i j, i ≤ k → j ≤ k → |A n i j| ≤ 1) :
    ∃ (σ : ℕ → ℕ) (B : Table), (∀ n, n ≤ σ n) ∧
      ∀ i j, i ≤ k → j ≤ k → Near (fun n => A (σ n) i j) (B i j) := by
  let r := Finset.range (k+1)
  have mem (i j : ℕ) : (i,j) ∈ r ×ˢ r ↔ i ≤ k ∧ j ≤ k := by
    simp only [r, Finset.mem_product, Finset.mem_range_succ_iff]
  obtain ⟨σ, B, hσ, hB⟩ := compact_on A (r ×ˢ r)
    (fun n i j hij => (mem i j).mp hij |>.elim (h n i j))
  exact ⟨σ, B, hσ, fun i j hi hj => hB i j ((mem i j).mpr ⟨hi,hj⟩)⟩

end CellAverage
