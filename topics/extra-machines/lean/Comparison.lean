import Blocks
import Padding

/-! A one-machine comparison schedule. At each extension, put the newest
block first and shift the older blocks by its workload. At a stop, start
the real blocks at the last release time and start the padding at time two. -/

noncomputable section
namespace Extra
open Finset

/-- The slot of index k ends by the start of any later slot. -/
private lemma slotStep {n k l : ℕ} (hn : 0 < n) (h : k < l) :
    (k : ℝ) * dur n + dur n ≤ (l : ℝ) * dur n := by
  have h' : (k : ℝ) + 1 ≤ l := by exact_mod_cast h
  simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right h' (dur_pos hn).le

private lemma slotEnd {n k : ℕ} (hn : 0 < n) (h : k < n) :
    (k : ℝ) * dur n + dur n ≤ 1 / (n : ℝ) := by
  refine le_trans (slotStep hn h) (le_of_eq ?_)
  unfold dur
  field_simp

private lemma slotOrder {n : ℕ} (hn : 0 < n) {j k : Idx}
    (e : j.1 = k.1) (ne : j ≠ k) :
    (j.2 : ℝ) * dur n + dur n ≤ (k.2 : ℝ) * dur n ∨
    (k.2 : ℝ) * dur n + dur n ≤ (j.2 : ℝ) * dur n := by
  have h : j.2 ≠ k.2 := fun eq => ne (Prod.ext e eq)
  exact (lt_or_gt_of_ne h).imp (slotStep hn) (slotStep hn)

/-- Doubling leaves room for both the new block and the next reserve. -/
private lemma reserve (i : ℕ) :
    2 / (size (i+1) : ℝ) ≤ 1 / (size i : ℝ) := by
  have hp : (0 : ℝ) < size i := by exact_mod_cast size_pos i
  have hq : (0 : ℝ) < size (i+1) := by exact_mod_cast size_pos (i+1)
  rw [div_le_div_iff₀ hq hp, one_mul]
  exact_mod_cast size_grow i

private lemma roomWithFront {i : ℕ} {t : ℝ} {x : Input} (h : Past i t x) :
    ∃ u, Fits (i+1) (stage x i t) u ∧
      ∀ j ∈ block (i+1) (size (i+1)),
        u j + (stage x i t).len j ≤ 1 / (size (i+1) : ℝ) := by
  obtain ⟨v, hv⟩ := h.room
  let N := size (i+1)
  let y := stage x i t
  let u : Start := fun j =>
    if j.1 = i+1 then (j.2 : ℝ) * dur N else 1 / (N : ℝ) + v j
  have hn : 0 < N := size_pos _
  have hr : 1 / (N : ℝ) + 1 / (N : ℝ) ≤ 1 / (size i : ℝ) := by
    rw [← add_div, one_add_one_eq_two]
    exact reserve i
  have hi : 1 / (size i : ℝ) ≤ 1 := by
    have h1 : (1 : ℝ) ≤ size i := by exact_mod_cast size_pos i
    exact div_le_self (by norm_num) h1
  have old (j) (hj : j ∈ x.jobs) :
      u j = 1 / (N : ℝ) + v j ∧ y.len j = x.len j := by
    have e : j.1 ≠ i+1 := Nat.ne_of_lt (Nat.lt_succ_of_le (h.names j hj).2)
    simp only [u, y, stage, add, ite_eq_right e, and_self]
  have front (j) (hj : j ∈ block (i+1) N) :
      u j = (j.2 : ℝ) * dur N ∧ y.len j = dur N := by
    simp only [u, y, stage, add, ite_eq_left (mem_block.mp hj).1, N, and_self]
  have backStart (j) (hj : j ∈ x.jobs) : 1 / (N : ℝ) ≤ u j := by
    rw [(old j hj).1]
    exact le_add_of_nonneg_right (hv.bound j hj).1
  have frontEnd (j) (hj : j ∈ block (i+1) N) :
      u j + y.len j ≤ 1 / (N : ℝ) := by
    rw [(front j hj).1, (front j hj).2]
    exact slotEnd hn (mem_block.mp hj).2
  refine ⟨u, ⟨?_, ?_⟩, frontEnd⟩
  · intro j hj
    change 0 ≤ u j ∧ u j + y.len j ≤ 1 - 1 / (N : ℝ)
    rcases mem_union.mp hj with ho | hf
    · refine ⟨le_trans (by positivity) (backStart j ho), ?_⟩
      rw [(old j ho).1, (old j ho).2]
      linarith only [hr, (hv.bound j ho).2]
    · refine ⟨?_, le_trans (frontEnd j hf) ?_⟩
      · rw [(front j hf).1]
        exact mul_nonneg (Nat.cast_nonneg _) (dur_pos hn).le
      · linarith only [hr, hi]
  · intro j hj k hk ne
    change u j + y.len j ≤ u k ∨ u k + y.len k ≤ u j
    rcases mem_union.mp hj with jo | jf <;> rcases mem_union.mp hk with ko | kf
    · rw [(old j jo).1, (old j jo).2, (old k ko).1, (old k ko).2, add_assoc, add_assoc]
      exact (hv.sep j jo k ko ne).imp (add_le_add_right · _) (add_le_add_right · _)
    · exact Or.inr ((frontEnd k kf).trans (backStart j jo))
    · exact Or.inl ((frontEnd j jf).trans (backStart k ko))
    · rw [(front j jf).1, (front j jf).2, (front k kf).1, (front k kf).2]
      exact slotOrder hn ((mem_block.mp jf).1.trans (mem_block.mp kf).1.symm) ne

theorem nextRoom {i : ℕ} {t : ℝ} {x : Input} (h : Past i t x) :
    ∃ u, Fits (i+1) (stage x i t) u := by
  obtain ⟨u, hu, _⟩ := roomWithFront h
  exact ⟨u, hu⟩

/-- The real jobs finish by time two. The padding runs in order from
time two, for at most another 1/n units of time. -/
private lemma paddedStarts {i n : ℕ} {t : ℝ} {x : Input} {u : Start}
    (h : Past i t x) (hn : 0 < n) (hu : Fits (i+1) (stage x i t) u) :
    ∃ s, (stop x i n t).serial s ∧
      (∀ j ∈ (stage x i t).jobs,
        s j = t + u j ∧ s j + (stop x i n t).len j ≤ 2) ∧
      (∀ j ∈ block 0 (n - (stage x i t).jobs.card),
        s j + (stop x i n t).len j ≤ 2 + 1 / (n : ℝ)) := by
  let y := stage x i t
  let z := stop x i n t
  let b := block 0 (n - y.jobs.card)
  let s : Start := fun j => if j.1 = 0 then 2 + (j.2 : ℝ) * dur n else t + u j
  have realTime (j) (hj : j ∈ y.jobs) : s j = t + u j :=
    ite_eq_right (stepNames h hj).1.ne'
  have realEnd (j) (hj : j ∈ y.jobs) : s j + z.len j ≤ 2 := by
    have rl : z.len j = y.len j := (realNames h j hj).2.2
    rw [realTime j hj, rl, add_assoc]
    have ht : t ≤ 1 := by linarith only [h.slack, dur_pos (size_pos i)]
    have hb : u j + y.len j ≤ 1 :=
      (hu.bound j hj).2.trans (sub_le_self _ (by positivity))
    linarith only [ht, hb]
  have padding (j) (hj : j ∈ b) :
      s j = 2 + (j.2 : ℝ) * dur n ∧ z.len j = dur n ∧ z.rel j = 2 := by
    simp only [s, z, stop, pad, add, ite_eq_left (mem_block.mp hj).1, and_self]
  have padStart (j) (hj : j ∈ b) : 2 ≤ s j := by
    rw [(padding j hj).1]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (dur_pos hn).le)
  refine ⟨s, ⟨?_, ?_⟩, fun j hj => ⟨realTime j hj, realEnd j hj⟩, ?_⟩
  · intro j hj
    change z.rel j ≤ s j
    rcases mem_union.mp hj with hr | hp
    · have rr : z.rel j = y.rel j := (realNames h j hr).2.1
      rw [rr, realTime j hr]
      exact (stepData h hr).2.1.trans (le_add_of_nonneg_right (hu.bound j hr).1)
    · rw [(padding j hp).2.2]
      exact padStart j hp
  · intro j hj k hk ne
    change s j + z.len j ≤ s k ∨ s k + z.len k ≤ s j
    rcases mem_union.mp hj with jr | jp <;> rcases mem_union.mp hk with kr | kp
    · have jl : z.len j = y.len j := (realNames h j jr).2.2
      have kl : z.len k = y.len k := (realNames h k kr).2.2
      rw [realTime j jr, jl, realTime k kr, kl, add_assoc, add_assoc]
      exact (hu.sep j jr k kr ne).imp (add_le_add_right · _) (add_le_add_right · _)
    · exact Or.inl ((realEnd j jr).trans (padStart k kp))
    · exact Or.inr ((realEnd k kr).trans (padStart j jp))
    · rw [(padding j jp).1, (padding j jp).2.1, (padding k kp).1, (padding k kp).2.1,
        add_assoc, add_assoc]
      have e := (mem_block.mp jp).1.trans (mem_block.mp kp).1.symm
      exact (slotOrder hn e ne).imp (add_le_add_right · _) (add_le_add_right · _)
  · intro j hj
    change s j + z.len j ≤ 2 + 1 / (n : ℝ)
    rw [(padding j hj).1, (padding j hj).2.1, add_assoc]
    exact add_le_add_right (slotEnd hn ((mem_block.mp hj).2.trans_le (Nat.sub_le _ _))) _

private lemma sumCap (S : Finset Idx) (f : Idx → ℝ) (r : ℝ)
    (h : ∀ j ∈ S, f j ≤ r) : ∑ j ∈ S, f j ≤ (S.card : ℝ) * r := by
  simpa only [sum_const, nsmul_eq_mul] using
    (sum_le_sum h : ∑ j ∈ S, f j ≤ ∑ _j ∈ S, r)

private lemma blockCap {a n : ℕ} (i : ℕ) (hn : 0 < n) (ha : a ≤ n)
    (f : Idx → ℝ) (h : ∀ j ∈ block i a, f j ≤ 1 / (n : ℝ)) :
    ∑ j ∈ block i a, f j ≤ 1 := by
  refine (sumCap _ f _ h).trans ?_
  rw [card_block, ← mul_div_assoc, mul_one]
  exact (div_le_one (by positivity : (0 : ℝ) < n)).mpr (by exact_mod_cast ha)

/-- The newest block and the padding each cost at most one in total
flow time. Each older job contributes at most two, and each completion
time, including those of the padding jobs, is at most three. -/
theorem compareStop {i n : ℕ} {t : ℝ} {x : Input} (h : Past i t x)
    (hn : 2 * size (i+1) ≤ n) :
    ∃ s, (stop x i n t).serial s ∧
      (stop x i n t).total s ≤ base (stop x i n t) + 6 * (size i : ℝ) ∧
      (stop x i n t).total s ≤ 3 * (n : ℝ) := by
  let y := stage x i t
  let z := stop x i n t
  let a := block (i+1) (size (i+1))
  let b := block 0 (n - y.jobs.card)
  have hn0 : 0 < n := by have := size_pos (i+1); omega
  obtain ⟨u, hu, front⟩ := roomWithFront h
  obtain ⟨s, hs, realBound, padBound⟩ := paddedStarts h hn0 hu
  refine ⟨s, hs, ?_, ?_⟩
  · let f : Idx → ℝ := fun j => s j + z.len j - z.rel j
    have old (j) (hj : j ∈ x.jobs) : f j ≤ 2 := by
      have hy : j ∈ y.jobs := mem_union_left _ hj
      have hr : 0 ≤ z.rel j := (legalStop h hn).2.1 j (mem_union_left _ hy) |>.1
      exact (sub_le_self _ hr).trans (realBound j hy).2
    have newest (j) (hj : j ∈ a) : f j ≤ 1 / (size (i+1) : ℝ) := by
      have hy : j ∈ y.jobs := mem_union_right _ hj
      have hr : z.rel j = t := by
        rw [(realNames (n := n) h j hy).2.1]
        simp only [stage, add, ite_eq_left (mem_block.mp hj).1]
      have hl : z.len j = y.len j := (realNames h j hy).2.2
      unfold f
      rw [(realBound j hy).1, hl, hr, add_assoc, add_sub_cancel_left]
      exact front j hj
    have padding (j) (hj : j ∈ b) : f j ≤ 1 / (n : ℝ) := by
      have hr : z.rel j = 2 := by
        simp only [z, stop, pad, add, ite_eq_left (mem_block.mp hj).1]
      unfold f
      rw [hr, sub_le_iff_le_add, add_comm (1 / (n : ℝ))]
      exact padBound j hj
    have h1 : Disjoint x.jobs a := by
      refine disjoint_left.mpr fun j hj hj' => ?_
      exact (Nat.ne_of_lt (Nat.lt_succ_of_le (h.names j hj).2)) (mem_block.mp hj').1
    have h2 : Disjoint y.jobs b := by
      refine disjoint_left.mpr fun j hj hj' => ?_
      exact (stepNames h hj).1.ne' (mem_block.mp hj').1
    have flow : z.total s - base z = (∑ j ∈ x.jobs, f j) +
        (∑ j ∈ a, f j) + ∑ j ∈ b, f j := by
      unfold Input.total base
      rw [← sum_sub_distrib]
      change (∑ j ∈ y.jobs ∪ b, f j) = _
      rw [sum_union h2]
      change (∑ j ∈ x.jobs ∪ a, f j) + _ = _
      rw [sum_union h1]
    have hc : (x.jobs.card : ℝ) < 2 * (size i : ℝ) := by exact_mod_cast h.card
    have hi : (1 : ℝ) ≤ size i := by exact_mod_cast size_pos i
    change z.total s ≤ base z + 6 * (size i : ℝ)
    rw [add_comm (base z), ← sub_le_iff_le_add, flow]
    have o := sumCap x.jobs f 2 old
    have p : ∑ j ∈ b, f j ≤ 1 := blockCap 0 hn0 (Nat.sub_le _ _) f padding
    have q : ∑ j ∈ a, f j ≤ 1 := blockCap (i+1) (size_pos _) le_rfl f newest
    linarith only [o, p, q, hc, hi]
  · have bound (j) (hj : j ∈ z.jobs) : s j + z.len j ≤ 3 := by
      rcases mem_union.mp hj with hr | hp
      · exact (realBound j hr).2.trans (by norm_num)
      · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
        have h2 : 1 / (n : ℝ) ≤ 1 := div_le_self (by norm_num) h1
        exact (padBound j hp).trans (by linarith only [h2])
    refine (sumCap z.jobs (fun j => s j + z.len j) 3 bound).trans ?_
    have hc : z.jobs.card = n := (legalStop h hn).1
    rw [hc, mul_comm]

end Extra
end
