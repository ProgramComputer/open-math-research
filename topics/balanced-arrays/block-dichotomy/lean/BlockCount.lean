import BlockStatement
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.ModEq

/-! Counting labeled arrays by fixing the first block. -/

namespace Blocks

open Finset

theorem used_le_iff {d r k a : ℕ} (hr : 0 < r) :
    used d r k ≤ a ↔ d * k ≤ a * r := by
  rw [used, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hr, Nat.succ_mul]
  omega

/-- Summing the loads in the occupied rows counts every special entry once. -/
private theorem capacity {n d r k : ℕ} (hr : 0 < r) (A : Special n d)
    (hc : ∀ j, (A j).card = k)
    (hl : ∀ i : Fin n, (univ.filter (fun j => i ∈ A j)).card ≤ r) :
    used d r k ≤ (univ.biUnion A).card := by
  apply (used_le_iff hr).2
  calc
    d * k = ∑ j, (A j).card := by rw [sum_const_nat (fun j _ => hc j)]; simp
    _ = ∑ j, ∑ i ∈ univ.biUnion A, if i ∈ A j then 1 else 0 := by
      apply sum_congr rfl
      intro j _
      have h : (univ.biUnion A).filter (fun i => i ∈ A j) = A j := by
        ext i
        exact ⟨fun hi => (mem_filter.mp hi).2,
          fun hi => mem_filter.mpr ⟨mem_biUnion.mpr ⟨j, mem_univ _, hi⟩, hi⟩⟩
      rw [← card_filter, h]
    _ = ∑ i ∈ univ.biUnion A, (univ.filter (fun j => i ∈ A j)).card := by
      rw [sum_comm]
      simp_rw [card_filter]
    _ ≤ ∑ _i ∈ univ.biUnion A, r := sum_le_sum (fun i _ => hl i)
    _ = _ := by simp

/-- Write the positions of successive columns around a circle of `u` rows.
The quotient of a position by `u` records the circuit that used that row. -/
private theorem fill {n d r k u : ℕ} (hku : k ≤ u) (hun : u ≤ n)
    (hcap : d * k ≤ u * r) :
    ∃ A : Special n d, (∀ j, (A j).card = k) ∧
      (∀ i : Fin n, (univ.filter (fun j => i ∈ A j)).card ≤ r) ∧
      (∀ i j, i ∈ A j → i.val < u) := by
  let row (j : Fin d) (q : Fin k) : Fin n :=
    ⟨(k * j.val + q.val) % u, (Nat.mod_lt _ (Nat.zero_lt_of_lt (q.isLt.trans_le hku))).trans_le hun⟩
  let A : Special n d := fun j => univ.image (row j)
  refine ⟨A, ?_, ?_, ?_⟩
  · intro j
    have inj : Function.Injective (row j) := by
      intro q t h
      have he : k * j.val + q.val ≡ k * j.val + t.val [MOD u] := congrArg Fin.val h
      exact Fin.ext ((Nat.ModEq.add_left_cancel' _ he).eq_of_lt_of_lt
        (q.isLt.trans_le hku) (t.isLt.trans_le hku))
    exact (card_image_of_injective univ inj).trans (by simp)
  · intro i
    let col (t : Fin r) : ℕ := (i.val + u * t.val) / k
    have sub : (univ.filter (fun j => i ∈ A j)).image Fin.val ⊆ univ.image col := by
      intro j hj
      obtain ⟨j, hjf, rfl⟩ := mem_image.mp hj
      obtain ⟨q, _, hq⟩ := mem_image.mp (mem_filter.mp hjf).2
      have hk : 0 < k := Nat.zero_lt_of_lt q.isLt
      have hp : k * j.val + q.val < r * u := by
        calc
          _ < k * (j.val + 1) := by rw [Nat.mul_succ]; exact Nat.add_lt_add_left q.isLt _
          _ ≤ k * d := Nat.mul_le_mul_left k j.isLt
          _ ≤ r * u := by rw [Nat.mul_comm k, Nat.mul_comm r]; exact hcap
      let t : Fin r := ⟨(k * j.val + q.val) / u,
        (Nat.div_lt_iff_lt_mul (hk.trans_le hku)).2 hp⟩
      refine mem_image.mpr ⟨t, mem_univ _, ?_⟩
      change (i.val + u * ((k * j.val + q.val) / u)) / k = j.val
      rw [← hq]
      change ((k * j.val + q.val) % u + u * ((k * j.val + q.val) / u)) / k = j.val
      rw [Nat.mod_add_div, Nat.mul_add_div hk, Nat.div_eq_of_lt q.isLt, Nat.add_zero]
    have h := (card_le_card sub).trans card_image_le
    rw [card_image_of_injective _ Fin.val_injective, card_univ, Fintype.card_fin] at h
    exact h
  · intro i j hi
    obtain ⟨q, _, rfl⟩ := mem_image.mp hi
    exact Nat.mod_lt _ (Nat.zero_lt_of_lt (q.isLt.trans_le hku))

/-- Every choice from the remaining rows gives a legal second block. -/
private theorem lower (n d r L k : ℕ) (hr : 0 < r) (hd : r ≤ d) (hL : 0 < L) :
    (base n d r k) ^ L ≤ count n d r L k := by
  classical
  have cap : d * k ≤ used d r k * r := (used_le_iff hr).1 le_rfl
  have hk : k ≤ used d r k := by
    apply Nat.le_of_mul_le_mul_right _ hr
    rw [Nat.mul_comm k]
    exact (Nat.mul_le_mul_right k hd).trans cap
  by_cases hn : used d r k ≤ n
  · obtain ⟨A, hA, hl, hs⟩ := fill hk hn cap
    let rows : Finset (Fin n) := (univ.filter (fun i : Fin n => i.val < used d r k))ᶜ
    have hrows : rows.card = n - used d r k := by
      unfold rows
      rw [card_compl, Fintype.card_fin, Fin.card_filter_val_lt, min_eq_right hn]
    unfold count
    rw [Fintype.card_subtype]
    calc
      _ = (Fintype.piFinset (fun _ : Fin L => rows.powersetCard k)).card := by
        rw [Fintype.card_piFinset_const, card_powersetCard, hrows, base]
      _ ≤ _ := by
        apply card_le_card_of_injOn (fun B => (A, B))
        · intro B hB
          have h (l : Fin L) := mem_powersetCard.mp (Fintype.mem_piFinset.mp hB l)
          refine mem_filter.mpr ⟨mem_univ _, hA, fun l => (h l).2, hl, ?_⟩
          intro i j l hi hj
          exact mem_compl.mp ((h l).1 hj) (mem_filter.mpr ⟨mem_univ _, hs i j hi⟩)
        · intro B _ B' _ h
          exact congrArg Prod.snd h
  · have hk' : 0 < k := by
      by_contra! hz
      have : k = 0 := by omega
      apply hn
      rw [used_le_iff hr, this, Nat.mul_zero]
      exact Nat.zero_le _
    rw [base, Nat.sub_eq_zero_of_le (by omega : n ≤ used d r k),
      Nat.choose_eq_zero_of_lt hk', Nat.zero_pow hL]
    exact Nat.zero_le _

/-- The fiber over a fixed first block consists of independent choices from
the unoccupied rows, or is empty if the first block violates a constraint. -/
private theorem upper (n d r L k : ℕ) (hr : 0 < r) :
    count n d r L k ≤ Fintype.card (Special n d) * (base n d r k) ^ L := by
  classical
  let S := univ.filter (legal (n := n) (d := d) (rL := L) r k)
  have hc : count n d r L k = S.card := by
    unfold count
    exact Fintype.card_subtype _
  rw [hc]
  calc
    S.card = ∑ A, (S.filter (fun p => p.1 = A)).card :=
      card_eq_sum_card_fiberwise (f := Prod.fst) (fun _ _ => mem_univ _)
    _ ≤ ∑ _A : Special n d, (base n d r k) ^ L := by
      apply sum_le_sum
      intro A _
      by_cases h : (S.filter (fun p => p.1 = A)).Nonempty
      · obtain ⟨⟨A', B⟩, hp⟩ := h
        obtain ⟨hp, hA⟩ := mem_filter.mp hp
        change A' = A at hA
        subst A'
        have hp' := (mem_filter.mp hp).2
        let free := (univ.biUnion A)ᶜ
        have hfree : free.card ≤ n - used d r k := by
          unfold free
          rw [card_compl, Fintype.card_fin]
          exact Nat.sub_le_sub_left (capacity hr A hp'.1 hp'.2.2.1) _
        calc
          _ ≤ (Fintype.piFinset (fun _ : Fin L => free.powersetCard k)).card := by
            apply card_le_card_of_injOn Prod.snd
            · rintro ⟨a, b⟩ hs
              obtain ⟨hs, ha⟩ := mem_filter.mp hs
              change a = A at ha
              subst a
              have hs' := (mem_filter.mp hs).2
              apply Fintype.mem_piFinset.mpr
              intro l
              refine mem_powersetCard.mpr ⟨?_, hs'.2.1 l⟩
              intro i hi
              apply mem_compl.mpr
              intro hu
              obtain ⟨j, _, hj⟩ := mem_biUnion.mp hu
              exact hs'.2.2.2 i j l hj hi
            · intro p hp q hq he
              exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) he
          _ ≤ _ := by
            rw [Fintype.card_piFinset_const, card_powersetCard]
            exact Nat.pow_le_pow_left (Nat.choose_le_choose k hfree) L
      · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
        exact Nat.zero_le _
    _ = _ := by simp

/-- The exponential base is exact up to a factor independent of `L`. -/
theorem bounds (n d r L k : ℕ) (hr : 0 < r) (hd : r ≤ d) (hL : 0 < L) :
    (base n d r k) ^ L ≤ count n d r L k ∧
    count n d r L k ≤ Fintype.card (Fin d → Finset (Fin n)) * (base n d r k) ^ L :=
  ⟨lower n d r L k hr hd hL, upper n d r L k hr⟩

end Blocks
