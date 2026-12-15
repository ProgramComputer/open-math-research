import VerticalCore

open Finset Polynomial
namespace Vertical
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def ordinate (A b x : ZMod p) : ZMod p :=
  if h : ∃ y : ZMod p, y^2 = cubic A x + b then h.choose else 0

def slope (A b : ZMod p) (t : ZMod p × ZMod p) :=
  (ordinate A b t.1 - ordinate A b t.2) / (t.1 - t.2)

def third (A b : ZMod p) (t : ZMod p × ZMod p) :=
  slope A b t ^ 2 - (t.1 + t.2)

def chordPair (A b : ZMod p) (S : Finset (ZMod p)) :=
  pairs A (live A S b)

theorem ord_spec {A b x : ZMod p} {S : Finset (ZMod p)} (hx : x ∈ live A S b) :
    ordinate A b x ^ 2 = cubic A x + b := by
  have he := (mem_filter.mp hx).2
  rw [ordinate, dif_pos he]
  exact he.choose_spec

theorem pair_info {A b : ZMod p} {S : Finset (ZMod p)} {t : ZMod p × ZMod p}
    (ht : t ∈ chordPair A b S) :
    t.1 ∈ live A S b ∧ t.2 ∈ live A S b ∧ cubic A t.1 ≠ cubic A t.2 := by
  exact ⟨(mem_product.mp (mem_filter.mp ht).1).1, (mem_product.mp (mem_filter.mp ht).1).2,
    (mem_filter.mp ht).2⟩

def offset (t : ZMod p × ZMod p) := t.1 + t.2
def diffSq (t : ZMod p × ZMod p) := (t.1 - t.2)^2
def secant (A : ZMod p) (t : ZMod p × ZMod p) :=
  t.1^2 + t.1*t.2 + t.2^2 + A

theorem secant_id (A : ZMod p) (t : ZMod p × ZMod p) :
    cubic A t.1 - cubic A t.2 = (t.1 - t.2) * secant A t := by
  unfold cubic secant
  ring

theorem secant_ne {A : ZMod p} {t : ZMod p × ZMod p}
    (ht : cubic A t.1 ≠ cubic A t.2) : secant A t ≠ 0 := by
  intro h
  apply sub_ne_zero.mpr ht
  rw [secant_id, h, mul_zero]

def num (A : ZMod p) (t : ZMod p × ZMod p) (z : ZMod p) :=
  secant A t ^ 2 - (z + offset t) *
    (2 * (cubic A t.1 + cubic A t.2) - (z + offset t) * diffSq t)

theorem chord_equation {A b : ZMod p} {t : ZMod p × ZMod p} {S : Finset (ZMod p)}
    (ht : t ∈ chordPair A b S) :
    num A t (third A b t) = 4 * b * (third A b t + offset t) := by
  obtain ⟨hx, hy, hn⟩ := pair_info ht
  have hd : t.1 - t.2 ≠ 0 := sub_ne_zero.mpr (fun h => hn (congrArg (cubic A) h))
  have h1 := ord_spec hx
  have h2 := ord_spec hy
  have hs : slope A b t * (t.1 - t.2) = ordinate A b t.1 - ordinate A b t.2 :=
    div_mul_cancel₀ _ hd
  have hk : secant A t = slope A b t * (ordinate A b t.1 + ordinate A b t.2) := by
    apply mul_left_cancel₀ hd
    rw [← secant_id, ← mul_assoc, mul_comm (t.1 - t.2), hs]
    linear_combination -h1 + h2
  have hsum : (ordinate A b t.1 + ordinate A b t.2)^2 =
      2 * (cubic A t.1 + cubic A t.2) + 4*b - slope A b t ^ 2 * diffSq t := by
    rw [diffSq, ← mul_pow, hs]
    linear_combination 2*h1 + 2*h2
  rw [num, hk, mul_pow, hsum, third, offset, sub_add_cancel]
  ring

theorem nonpole {A b : ZMod p} {t : ZMod p × ZMod p} {S : Finset (ZMod p)}
    (ht : t ∈ chordPair A b S) : third A b t + offset t ≠ 0 := by
  intro h
  have e := chord_equation ht
  rw [num, h, zero_mul, sub_zero, mul_zero] at e
  exact pow_ne_zero 2 (secant_ne (pair_info ht).2.2) e

def denP (t : ZMod p × ZMod p) : Polynomial (ZMod p) := X + C (offset t)
def numP (A : ZMod p) (t : ZMod p × ZMod p) : Polynomial (ZMod p) :=
  C (secant A t ^ 2) - denP t *
    (C (2 * (cubic A t.1 + cubic A t.2)) - denP t * C (diffSq t))
def crossP (A : ZMod p) (t u : ZMod p × ZMod p) :=
  numP A t * denP u - numP A u * denP t

theorem cross_degree (A : ZMod p) (t u : ZMod p × ZMod p) :
    (crossP A t u).natDegree ≤ 3 := by
  unfold crossP numP denP
  compute_degree!

theorem eval_cross (A z : ZMod p) (t u : ZMod p × ZMod p) :
    (crossP A t u).eval z = num A t z * (z + offset u) - num A u z * (z + offset t) := by
  simp [crossP, numP, denP, num]

theorem cross_ne (h2 : (2 : ZMod p) ≠ 0) {A : ZMod p} {t u : ZMod p × ZMod p}
    (ht : cubic A t.1 ≠ cubic A t.2) (hne : u ≠ t) (hrev : u ≠ t.swap) :
    crossP A t u ≠ 0 := by
  intro hz
  have he (z : ZMod p) : num A t z * (z + offset u) - num A u z * (z + offset t) = 0 := by
    rw [← eval_cross, hz, eval_zero]
  have h := he (-offset t)
  simp only [num, neg_add_cancel, zero_mul, sub_zero, mul_zero] at h
  have ho : offset u = offset t := by
    have h0 := (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (secant_ne ht))
    exact (neg_add_eq_zero.mp h0).symm
  have hq : numP A t = numP A u := by
    have heq := sub_eq_zero.mp hz
    rw [denP, denP, ho] at heq
    exact mul_right_cancel₀ (X_add_C_ne_zero (offset t)) heq
  have hv (z : ZMod p) : num A t z = num A u z := by
    have h' := congrArg (eval z) hq
    simpa [numP, denP, num] using h'
  have hd : diffSq t = diffSq u := by
    have hl (z : ZMod p) := hv z
    unfold num at hl
    simp only [ho] at hl
    apply mul_left_cancel₀ h2
    linear_combination hl (1-offset t) + hl (-1-offset t) - 2 * hl (-offset t)
  unfold diffSq at hd
  unfold offset at ho
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hd with h | h
  · apply hne
    ext <;> apply mul_left_cancel₀ h2
    · linear_combination ho - h
    · linear_combination ho + h
  · apply hrev
    ext <;> simp only [Prod.fst_swap, Prod.snd_swap] <;> apply mul_left_cancel₀ h2
    · linear_combination ho + h
    · linear_combination ho - h

end
end Vertical
