import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic

namespace ShortInterval

def ModelHasX (p : ℕ) (A B : ZMod p) (x : ℕ) : Prop :=
  ∃ y : ZMod p, y ^ 2 = (x : ZMod p) ^ 3 + A * x + B

def NonemptyEveryModel (p X : ℕ) : Prop :=
  ∀ A B : ZMod p, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ X ∧ ModelHasX p A B x

private theorem nz {p a : ℕ} (ha : 0 < a) (hb : a < p) : (a : ZMod p) ≠ 0 :=
  fun h => Nat.not_dvd_of_pos_of_lt ha hb ((ZMod.natCast_eq_zero_iff a p).mp h)

private theorem disc {p : ℕ} [Fact p.Prime] (r s : ℕ)
    (hrs : r < s) (hp : r + 2*s < p) :
    let a : ZMod p := r
    let b : ZMod p := s
    4 * (a*b - (a+b)^2)^3 + 27 * (-a*b*(a+b))^2 ≠ 0 := by
  dsimp only
  have h₁ : (r : ZMod p) - s ≠ 0 := by
    have h := nz (p := p) (a := s-r) (by omega) (by omega)
    rw [Nat.cast_sub (by omega : r ≤ s)] at h
    exact sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h))
  have h₂ := nz (p := p) (a := 2*r+s) (by omega) (by omega)
  have h₃ := nz (p := p) (a := r+2*s) (by omega) hp
  push_cast at h₂ h₃
  have e (a b : ZMod p) :
      4*(a*b-(a+b)^2)^3 + 27*(-a*b*(a+b))^2 =
      -((a-b)^2 * (2*a+b)^2 * (a+2*b)^2) := by ring
  rw [e]
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h₁) (pow_ne_zero _ h₂)) (pow_ne_zero _ h₃))

/-- A point forces a nonsquare among three explicitly bounded positive factors. -/
theorem factor_obstruction {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3)
    (r s x : ℕ) (hx : x < r+s) (hp : x+s < p) (hrs : r ≤ s)
    (hp' : r+s < p) (hx' : 0 < x)
    (H : ModelHasX p ((r:ZMod p)*s - (r+s)^2) (- (r:ZMod p)*s*(r+s)) x) :
    ¬ IsSquare ((x+r : ℕ) : ZMod p) ∨ ¬ IsSquare ((x+s : ℕ) : ZMod p) ∨
    ¬ IsSquare ((r+s-x : ℕ) : ZMod p) := by
  by_contra! h
  obtain ⟨y, hy⟩ := H
  obtain ⟨u, hu⟩ := (h.1.mul h.2.1).mul h.2.2
  have hv₁ := nz (p := p) (a := x+r) (by omega) (by omega)
  have hv₂ := nz (p := p) (a := x+s) (by omega) hp
  have hv₃ := nz (p := p) (a := r+s-x) (by omega) (by omega)
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact (mul_ne_zero (mul_ne_zero hv₁ hv₂) hv₃) (by simpa using hu)
  refine (ZMod.mod_four_ne_three_of_sq_eq_neg_sq' (x := y) hu0 ?_) hp4
  rw [pow_two u, ←hu, hy, Nat.cast_sub (by omega : x ≤ r+s)]
  push_cast
  ring

/-- Uniform nonemptiness on nonsingular short models forces a short quadratic nonresidue. -/
theorem necessary {p X : ℕ} [Fact p.Prime] (h4 : p % 4 = 3) (hX : 0 < X)
    (hP : (3*X+3)/2 + 1 < p) (H : NonemptyEveryModel p X) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ (3*X+3)/2 ∧ ¬ IsSquare (j : ZMod p) := by
  let r := X/2
  let s := X+1-r
  have hrs : r < s := by dsimp [r,s]; omega
  have hsum : r+s = X+1 := by dsimp [s,r]; omega
  have hmax : X+s = (3*X+3)/2 := by dsimp [s,r]; omega
  have hd := disc (p := p) r s hrs (by omega)
  obtain ⟨x, hx, hx', h⟩ := H _ _ hd
  rcases factor_obstruction h4 r s x (by omega) (by omega) hrs.le (by omega) hx h with h|h|h
  · exact ⟨x+r, by omega, by omega, h⟩
  · exact ⟨x+s, by omega, by omega, h⟩
  · exact ⟨r+s-x, by omega, by omega, h⟩


theorem necessary_all {p X : ℕ} [Fact p.Prime] (h4 : p % 4 = 3) (hX : 0 < X)
    (H : NonemptyEveryModel p X) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ (3*X+3)/2 ∧ ¬ IsSquare (j : ZMod p) := by
  by_cases hP : (3*X+3)/2 + 1 < p
  · exact necessary h4 hX hP H
  refine ⟨p-1, by omega, by omega, ?_⟩
  rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one, ZMod.natCast_self, zero_sub]
  exact fun h => (ZMod.exists_sq_eq_neg_one_iff.mp h) h4

theorem best_threshold {r s X : ℕ} (hrs : r < s) (h : X < r+s) :
    (3*X+3)/2 ≤ X+s := by omega

noncomputable def abscissas (p X : ℕ) (A B : ZMod p) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 X).filter (ModelHasX p A B)

noncomputable def nonsquares (p M : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 M).filter (fun j => ¬ IsSquare (j : ZMod p))

/-- On one nonsingular model, each small nonresidue accounts for at most three
admissible abscissas. This is a bound on abscissas, counting each only once. -/
theorem density {p X : ℕ} [Fact p.Prime] (h4 : p % 4 = 3) (hX : 0 < X)
    (hP : (3*X+3)/2 + 1 < p) :
    ∃ A B : ZMod p, 4*A^3 + 27*B^2 ≠ 0 ∧
      (abscissas p X A B).card ≤ 3 * (nonsquares p ((3*X+3)/2)).card := by
  classical
  let r := X/2
  let s := X+1-r
  have hrs : r < s := by dsimp [r,s]; omega
  have hsum : r+s = X+1 := by dsimp [s,r]; omega
  have hmax : X+s = (3*X+3)/2 := by dsimp [s,r]; omega
  refine ⟨_,_,disc (p := p) r s hrs (by omega),?_⟩
  let N := nonsquares p ((3*X+3)/2)
  let L := N.image (fun j => j-r)
  let R := N.image (fun j => j-s)
  let U := N.image (fun j => r+s-j)
  have memN (j : ℕ) (hj : 1 ≤ j) (hk : j ≤ (3*X+3)/2) (hn : ¬ IsSquare (j : ZMod p)) : j ∈ N := by
    simp only [N, nonsquares, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hj, hk⟩, hn⟩
  have sub : abscissas p X ((r:ZMod p)*s-(r+s)^2) (-(r:ZMod p)*s*(r+s)) ⊆ (L ∪ R) ∪ U := by
    intro x hx
    simp only [abscissas, Finset.mem_filter, Finset.mem_Icc] at hx
    obtain ⟨⟨hlo,hhi⟩, h⟩ := hx
    rcases factor_obstruction (p := p) h4 r s x (by omega) (by omega) hrs.le (by omega) hlo h with h|h|h
    · apply Finset.mem_union_left
      apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨x+r, memN _ (by omega) (by omega) h, by omega⟩
    · apply Finset.mem_union_left
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨x+s, memN _ (by omega) (by omega) h, by omega⟩
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨r+s-x, memN _ (by omega) (by omega) h, by omega⟩
  have l : L.card ≤ N.card := Finset.card_image_le
  have r' : R.card ≤ N.card := Finset.card_image_le
  have u : U.card ≤ N.card := Finset.card_image_le
  have z := Finset.card_le_card sub
  have z' := Finset.card_union_le (L ∪ R) U
  have z'' := Finset.card_union_le L R
  change _ ≤ 3*N.card
  omega

#print axioms ShortInterval.necessary_all
#print axioms ShortInterval.density
#print axioms ShortInterval.best_threshold
end ShortInterval
