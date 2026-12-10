import SixTransfer
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Positivity

namespace Four
open Polynomial
open scoped Classical BigOperators
noncomputable section

private theorem distinct_sites {n : ℕ} {e : Six.Edge} (h : e ∈ Six.grid n) : e.1 ≠ e.2 := by
  induction n with
  | zero => simp [Six.grid] at h
  | succ n ih =>
    cases n with
    | zero =>
      simp [Six.grid] at h
      subst e
      simp [Six.rung]
    | succ n =>
      simp only [Six.grid, Finset.mem_insert] at h
      rcases h with rfl | rfl | rfl | h
      · simp [Six.rung]
      · simp [Six.rail]
      · simp [Six.rail]
      · exact ih h

private theorem pieces_le {n : ℕ} {p : Six.Packing} (hp : p ∈ Six.boards 4 n) :
    p.card ≤ n := by
  have allValid := (Finset.mem_filter.mp hp).2.1
  have allEdges := Finset.mem_powerset.mp (Finset.mem_filter.mp hp).1
  have existsEdge (a : Six.Piece) (h : a ∈ p) : ∃ e, e ∈ a := (allValid.1 a h).nonempty
  let chooseEdge (a : Six.Piece) : Six.Edge :=
    if h : a ∈ p then Classical.choose (existsEdge a h) else default
  have memEdge (a : Six.Piece) (h : a ∈ p) : chooseEdge a ∈ a := by
    simpa [chooseEdge, h] using Classical.choose_spec (existsEdge a h)
  let select (q : Six.Piece × Bool) : Six.Site :=
    if q.2 then (chooseEdge q.1).2 else (chooseEdge q.1).1
  have touch (q : Six.Piece × Bool) (h : q.1 ∈ p) : Six.usesSite q.1 (select q) := by
    refine ⟨chooseEdge q.1, memEdge q.1 h, ?_⟩
    cases q with
    | mk a b => cases b <;> simp [Six.touches, select]
  have cardBound : (p ×ˢ (Finset.univ : Finset Bool)).card ≤
      (Finset.range n ×ˢ (Finset.univ : Finset Bool)).card := by
    apply Finset.card_le_card_of_injOn select
    · intro q h
      have he := (Finset.mem_powerset.mp (allEdges (Finset.mem_product.mp h).1))
        (memEdge q.1 (Finset.mem_product.mp h).1)
      have hh := Six.grid_endpoints_lt he
      cases q with
      | mk a b => cases b <;> simp_all [select]
    · intro q hq r hr eq
      have ha := (Finset.mem_product.mp hq).1
      have hb := (Finset.mem_product.mp hr).1
      have hpq := allValid.2 q.1 ha r.1 hb ⟨select q, touch q ha, eq ▸ touch r hb⟩
      cases q with
      | mk a b =>
        cases r with
        | mk c d =>
          dsimp at hpq
          subst c
          have hd := distinct_sites ((Finset.mem_powerset.mp (allEdges ha)) (memEdge a ha))
          cases b <;> cases d <;> simp_all [select]
  have cardBool : (Finset.univ : Finset Bool).card = 2 := by decide
  simp only [Finset.card_product, Finset.card_range, cardBool] at cardBound
  omega

private def rungPacking (n : ℕ) : Six.Packing :=
  (Finset.range n).image fun i => {Six.rung i}

private theorem rung_mem_grid {i n : ℕ} (h : i < n) : Six.rung i ∈ Six.grid n := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have hi : i = 0 := by omega
      subst i
      simp [Six.grid]
    | succ n =>
      rw [Six.grid]
      by_cases hi : i = n+1
      · simp [hi]
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (ih (by omega))))

private theorem card_rungPacking (n : ℕ) : (rungPacking n).card = n := by
  unfold rungPacking
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b h
    have he := Finset.singleton_inj.mp h
    exact congrArg (fun e : Six.Edge => e.1.1) he

private theorem rungPacking_mem (n : ℕ) : rungPacking n ∈ Six.boards 4 n := by
  apply Finset.mem_filter.mpr
  constructor
  · apply Finset.mem_powerset.mpr
    intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    simpa only [Finset.mem_powerset, Finset.singleton_subset_iff] using
      rung_mem_grid (Finset.mem_range.mp hi)
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro a ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      exact Six.Connected.one (Six.rung i)
    · intro a ha b hb hm
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨v, ⟨e, he, hut⟩, ⟨f, hf, hvt⟩⟩ := hm
      have h₁ : e = Six.rung i := Finset.mem_singleton.mp he
      have h₂ : f = Six.rung j := Finset.mem_singleton.mp hf
      subst e f
      have hv₁ : i = v.1 := by
        rcases hut with h | h <;> exact congrArg Prod.fst h
      have hv₂ : j = v.1 := by
        rcases hvt with h | h <;> exact congrArg Prod.fst h
      rw [hv₁, hv₂]
    · intro a ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      simp

private theorem coeff_pos_of_board {n : ℕ} {p : Six.Packing} (h : p ∈ Six.boards 4 n) :
    0 < (Six.poly 4 n).coeff p.card := by
  unfold Six.poly
  rw [← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, coeff_X_pow]
  apply Finset.sum_pos_iff_of_nonneg (fun q _ => ?_) |>.2
  · exact ⟨p, h, by simp⟩
  · split <;> norm_num

theorem degree (n : ℕ) : (Six.poly 4 n).natDegree = n := by
  apply le_antisymm
  · unfold Six.poly
    apply natDegree_sum_le_of_forall_le
    intro p hp
    simpa using pieces_le hp
  · apply le_natDegree_of_ne_zero
    simpa [card_rungPacking] using (coeff_pos_of_board (rungPacking_mem n)).ne'

theorem lead (n : ℕ) : 0 < (Six.poly 4 n).leadingCoeff := by
  unfold leadingCoeff
  rw [degree]
  simpa [card_rungPacking] using coeff_pos_of_board (rungPacking_mem n)

theorem constant (n : ℕ) : (Six.poly 4 n).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero]
  unfold Six.poly
  rw [← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, coeff_X_pow]
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro b _ hb
    have hc : b.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hb)
    simp [Ne.symm hc]
  · intro h
    exfalso
    apply h
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
      by simp [Six.Valid, Six.Small]⟩

end
end Four
