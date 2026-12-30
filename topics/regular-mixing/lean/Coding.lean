import Support

noncomputable section
namespace Mixing
open Finset

/-- To orient a periodic optimizer after interchanging the actions,
one initial letter suffices to restore the lower floor convention. -/
def prefixLetter (c : Bool) (w : Policy) : Policy
  | 0 => c
  | n+1 => w n

lemma recognize {t : ℝ} {w : Policy} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h : ∀ n : ℕ, X w n ≤ n*t ∧ (n : ℝ)*t < X w n + 1) :
    Mechanical w := by
  have hv (n : ℕ) : count w 0 n = ⌊(n : ℝ)*t⌋₊ := by
    have f := floor_error ht n
    have g := h n
    unfold X at g
    have hj : (count w 0 n : ℝ) < (⌊(n : ℝ)*t⌋₊ : ℝ)+1 := by linarith
    have hk : (⌊(n : ℝ)*t⌋₊ : ℝ) < (count w 0 n : ℝ)+1 := by linarith
    have e : count w 0 n < ⌊(n : ℝ)*t⌋₊+1 := by exact_mod_cast hj
    have d : ⌊(n : ℝ)*t⌋₊ < count w 0 n+1 := by exact_mod_cast hk
    omega
  refine ⟨t, ht, ht', ?_⟩
  funext i
  unfold mech
  rw [← Nat.cast_succ, ← hv i, ← hv (i+1), count]
  cases hw : w i <;> simp [hw]

lemma gap_identity (L n : ℕ) :
    X (gap L) n*((L : ℝ)+1) + (↑(n%(L+1)) : ℝ) = n ∧
    (↑(n%(L+1)) : ℝ) ≤ L := by
  unfold X
  constructor
  · have h := gap_count 0 n L
    simp only [Nat.zero_add, Nat.zero_mod] at h
    exact_mod_cast h
  · have h : n%(L+1) < L+1 := Nat.mod_lt _ (by omega)
    exact_mod_cast Nat.le_of_lt_succ h

lemma simple_mechanical {w : Policy} (h : SimpleWord w) : Mechanical w := by
  rcases h with rfl|⟨L, rfl⟩
  · refine ⟨0, le_rfl, zero_le_one, ?_⟩
    funext n
    simp [mech]
  · have hp : 0 < (L : ℝ)+1 := by positivity
    refine recognize (t := 1/((L : ℝ)+1)) (by positivity)
      ((div_le_iff₀ hp).2 (by simp)) ?_
    intro n
    obtain ⟨e, h⟩ := gap_identity L n
    constructor <;> field_simp <;> linarith [Nat.cast_nonneg (α:=ℝ) (n%(L+1))]

lemma prefix_count (w : Policy) (n : ℕ) :
    X (prefixLetter false (flip w)) (n+1) + X w n = n := by
  induction n with
  | zero => simp [X, count, prefixLetter]
  | succ n ih =>
    rw [X_succ, X_succ w, Nat.cast_succ]
    have he : bit (prefixLetter false (flip w)) (n+1) + bit w n = 1 := by
      cases hw : w n <;> simp [prefixLetter, bit, flip, hw]
    linarith

lemma simple_other {w : Policy} (h : SimpleWord w) :
    ∃ c, Mechanical (prefixLetter c (flip w)) := by
  rcases h with rfl|⟨L, rfl⟩
  · refine ⟨true, ?_⟩
    have he : prefixLetter true (flip fun _ => false) = fun _ => true := by
      funext i
      cases i <;> rfl
    rw [he]
    exact simple_mechanical (simple_pure true)
  · have hp : 0 < (L : ℝ)+1 := by positivity
    refine ⟨false, recognize (t := (L : ℝ)/((L : ℝ)+1)) (by positivity)
      ((div_le_iff₀ hp).2 (by linarith)) ?_⟩
    intro n
    cases n with
    | zero => simp [X, count]
    | succ n =>
      obtain ⟨e, h⟩ := gap_identity L n
      rw [Nat.cast_succ]
      have he := congrArg (fun z => z*((L : ℝ)+1)) (prefix_count (gap L) n)
      constructor <;> field_simp <;> linarith [Nat.cast_nonneg (α:=ℝ) (n%(L+1))]

end Mixing
end
