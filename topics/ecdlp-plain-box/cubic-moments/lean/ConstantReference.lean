import Independent

namespace BlindInterval

noncomputable section

def lowerTailScalars (p X : ℕ) (b : ZMod p) [NeZero p] : Finset (ZMod p) :=
  (coefficients p).filter (fun u => 2 * count p X (b * u^6) ≤ (X : ℤ))

def LowerTail : Prop :=
  ∀ (p X : ℕ) [Fact p.Prime], 3 < p → 10 ≤ X → X ≤ p.sqrt →
    ∀ b : ZMod p, b ≠ 0 →
      5 * X * (lowerTailScalars p X b).card ≤ 144 * (p - 1)

end

end BlindInterval
