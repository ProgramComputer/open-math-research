import ShortInterval
import ShortReference

namespace ShortInterval
open BlindIntervalReference

private theorem discr {p : ℕ} [Fact p.Prime] (h4 : p % 4 = 3) (a b : ZMod p) :
    modelDiscriminant p a b ≠ 0 ↔ 4 * a^3 + 27*b^2 ≠ 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    exact fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (by omega : 2<p)
      ((ZMod.natCast_eq_zero_iff 2 p).mp h)
  have h16 : (16 : ZMod p) ≠ 0 := by
    convert pow_ne_zero 4 h2 using 1 <;> norm_num
  simp [modelDiscriminant, h16, mul_ne_zero_iff]

private theorem nonsquare_iff {p j : ℕ} :
    (¬IsSquare (j : ZMod p)) ↔ ¬∃ y : ZMod p, y^2 = j := by
  simp only [IsSquare, pow_two, eq_comm]

private theorem coords_eq (p X : ℕ) (a b : ZMod p) :
    xCoordinates p X a b = abscissas p X a b := by
  classical
  ext x
  simp [xCoordinates, abscissas, ModelHasX]

private theorem nonres_eq (p X : ℕ) :
    nonresiduesIn p X = nonsquares p X := by
  classical
  ext x
  simp [nonresiduesIn, nonsquares, nonsquare_iff]

theorem referenceNonempty : nonemptinessObstruction := by
  intro p X hp h4 hX h
  letI : Fact p.Prime := ⟨hp⟩
  have uniform : NonemptyEveryModel p X := by
    intro a b hab
    obtain ⟨x,hx⟩ := h a b ((discr h4 a b).mpr hab)
    simp only [xCoordinates, Finset.mem_filter, Finset.mem_Icc] at hx
    exact ⟨x,hx.1.1,hx.1.2,hx.2⟩
  obtain ⟨j,hj,hj',hn⟩ := necessary_all h4 hX uniform
  refine ⟨j,?_⟩
  simpa only [nonresiduesIn, intervalBound, Finset.mem_filter, Finset.mem_Icc] using
    And.intro (And.intro hj hj') (nonsquare_iff.mp hn)

theorem referenceDensity : upperBoundForSomeModel := by
  intro p X hp h4 hX hP
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,b,hd,hbound⟩ := density h4 hX hP
  exact ⟨a,b,(discr h4 a b).mpr hd,by rwa [coords_eq, nonres_eq]⟩

/-- Least possible integer bound on all three unsigned factors, including attainment. -/
theorem referenceSharp : sharpUnsignedFactorBound := by
  intro X hX
  constructor
  · let r : ℤ := (X/2 : ℕ)
    let s : ℤ := (X:ℤ)+1-r
    have hsum : r+s = (X:ℤ)+1 := by dsimp [s]; ring
    refine ⟨r,s,?_,?_,by omega,?_⟩
    · dsimp [r,s]; omega
    · dsimp [r]; omega
    · intro x hx
      have ⟨hx₁,hx₂⟩ := Finset.mem_Icc.mp hx
      dsimp [r,s,intervalBound]
      omega
  · intro y hy
    obtain ⟨r,s,hrs,hr,hX',H⟩ := hy
    have q := (H X (Finset.mem_Icc.mpr ⟨hX,le_rfl⟩)).1
    dsimp [intervalBound]
    omega

#print axioms ShortInterval.referenceNonempty
#print axioms ShortInterval.referenceDensity
#print axioms ShortInterval.referenceSharp
end ShortInterval
