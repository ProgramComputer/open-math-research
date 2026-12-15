import VerticalChord
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open Finset Polynomial

namespace Vertical
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def hits (A : ZMod p) (S : Finset (ZMod p)) (t u : ZMod p × ZMod p) :=
  univ.filter fun b : ZMod p =>
    t ∈ chordPair A b S ∧ u ∈ chordPair A b S ∧ third A b t = third A b u

theorem collisions (h2 : (2 : ZMod p) ≠ 0) {A : ZMod p} {S : Finset (ZMod p)}
    {t u : ZMod p × ZMod p} (ht : t ∈ pairs A S) (hne : u ≠ t) (hrev : u ≠ t.swap) :
    (hits A S t u).card ≤ 3 := by
  have h4 : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2^2 by ring]
    exact pow_ne_zero _ h2
  let B := hits A S t u
  let f := fun b => third A b t
  have hinj : Set.InjOn f ↑B := by
    intro b hb c hc h
    change third A b t = third A c t at h
    have hb' := (mem_filter.mp (show b ∈ hits A S t u from hb)).2.1
    have hc' := (mem_filter.mp (show c ∈ hits A S t u from hc)).2.1
    have he := chord_equation hb'
    rw [h, chord_equation hc'] at he
    exact (mul_left_cancel₀ h4 (mul_right_cancel₀ (nonpole hc') he)).symm
  change B.card ≤ 3
  rw [← card_image_of_injOn hinj]
  apply le_trans _ (cross_degree A t u)
  apply Polynomial.card_le_degree_of_subset_roots
  intro z hz
  obtain ⟨b, hb, rfl⟩ := mem_image.mp (show z ∈ B.image f from hz)
  obtain ⟨hb₁,hb₂,he⟩ := (mem_filter.mp (show b ∈ hits A S t u from hb)).2
  rw [mem_roots (cross_ne h2 (mem_filter.mp ht).2 hne hrev), IsRoot, eval_cross]
  dsimp [f]
  rw [chord_equation hb₁, he, chord_equation hb₂]
  ring

def energy (A b : ZMod p) (S : Finset (ZMod p)) : ℕ :=
  ∑ t ∈ chordPair A b S, ∑ u ∈ chordPair A b S, if third A b t = third A b u then 1 else 0

theorem energy_sum (A : ZMod p) (S : Finset (ZMod p)) :
    (∑ b : ZMod p, energy A b S) =
      ∑ t ∈ pairs A S, ∑ u ∈ pairs A S, (hits A S t u).card := by
  have sub (b : ZMod p) : chordPair A b S ⊆ pairs A S := by
    intro t ht
    obtain ⟨hx,hy,h⟩ := pair_info ht
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hy).1⟩,h⟩
  have filt (b : ZMod p) : (pairs A S).filter (· ∈ chordPair A b S) = chordPair A b S :=
    filter_mem_eq_inter.trans (inter_eq_right.mpr (sub b))
  simp only [hits, card_filter]
  conv_rhs =>
    arg 2
    ext t
    rw [sum_comm]
  rw [sum_comm (s := pairs A S)]
  refine sum_congr rfl fun b _ => ?_
  unfold energy
  conv_lhs => rw [← filt b]
  simp only [sum_filter, ← ite_and]
  apply sum_congr rfl
  intro t _
  split
  next ht => simp only [ht, true_and]
  next ht => simp [ht]

theorem energy_total (h2 : (2 : ZMod p) ≠ 0) (A : ZMod p) (S : Finset (ZMod p))
    (hsize : S.card^2 ≤ p) : (∑ b : ZMod p, energy A b S) ≤ 5 * p * S.card^2 := by
  have hcard : (pairs A S).card ≤ S.card^2 :=
    (card_filter_le _ _).trans (by rw [card_product, sq])
  rw [energy_sum]
  calc
    _ ≤ ∑ _t ∈ pairs A S, 5 * p := by
      refine sum_le_sum fun t ht => ?_
      calc
        _ ≤ ∑ u ∈ pairs A S, (3 + (if u=t then p else 0) + (if u=t.swap then p else 0)) := by
          refine sum_le_sum fun u _ => ?_
          have bound : (hits A S t u).card ≤ p := (card_filter_le _ _).trans
            (by rw [card_univ, ZMod.card])
          by_cases a : u = t
          · rw [if_pos a]; omega
          by_cases c : u = t.swap
          · rw [if_pos c]; omega
          have h := collisions h2 ht a c
          omega
        _ ≤ 5 * p := by
          rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, sum_ite_eq', sum_ite_eq']
          split_ifs <;> omega
    _ ≤ _ := by rw [sum_const,smul_eq_mul,mul_comm]; gcongr

def imageX (A b : ZMod p) (S : Finset (ZMod p)) :=
  (chordPair A b S).image (third A b)

theorem image_bound (A b : ZMod p) (S : Finset (ZMod p)) :
    (chordPair A b S).card ^ 2 ≤ (imageX A b S).card * energy A b S := by
  let P := chordPair A b S
  let f := third A b
  let n := fun z => (P.filter (fun t => f t = z)).card
  have full : ∀ t ∈ P, f t ∈ imageX A b S := fun t ht => mem_image_of_mem f ht
  have mass : (∑ z ∈ imageX A b S, n z) = P.card := by
    dsimp [n]
    rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem full]
  have identity : (∑ z ∈ imageX A b S, n z^2) = energy A b S := by
    calc
      _ = ∑ z ∈ imageX A b S, ∑ _ ∈ P.filter (fun t => f t = z), n z := by
        simp [n, sq]
      _ = ∑ t ∈ P, n (f t) := by
        refine Eq.trans ?_ (sum_fiberwise_of_maps_to full (fun t => n (f t)))
        refine sum_congr rfl fun z _ => sum_congr rfl fun t ht => ?_
        rw [(mem_filter.mp ht).2]
      _ = energy A b S := by
        unfold energy
        apply sum_congr rfl
        intro t _
        dsimp [n]
        rw [card_filter]
        exact sum_congr rfl fun u _ => by simp only [f,eq_comm]
  change P.card^2 ≤ _
  rw [← mass, ← identity]
  simpa using sum_mul_sq_le_sq_mul_sq (R := ℕ) (imageX A b S) 1 n

end
end Vertical
