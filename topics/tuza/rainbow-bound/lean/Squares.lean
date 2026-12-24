import RainbowQuestion
namespace Rainbow
open Finset
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

def vertices : Finset ℕ := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17}

/-- Four alternating squares. The last color joins two pairs of squares
by a twisted matching and also occurs on one isolated edge. -/
def edges : Finset Edge :=
  {(0,1,0),(1,2,1),(2,3,0),(0,3,1),
   (4,5,2),(5,6,3),(6,7,2),(4,7,3),
   (8,9,4),(9,10,5),(10,11,4),(8,11,5),
   (12,13,6),(13,14,7),(14,15,6),(12,15,7),
   (0,4,8),(1,6,8),(2,5,8),(3,7,8),
   (8,12,8),(9,14,8),(10,13,8),(11,15,8),(16,17,8)}

def units (e : Edge) : ℕ := if color e = 8 then if lo e = 16 then 2 else 0 else 1
noncomputable def weight (e : Edge) : ℝ := (units e : ℝ) / 2

theorem simple : Simple vertices edges := by unfold Simple; decide +kernel
theorem noTriangle : TriangleFree edges := by unfold TriangleFree; decide +kernel
theorem proper : Proper edges := by unfold Proper; decide +kernel

theorem vertexLoad : ∀ v ∈ vertices,
    ∑ e ∈ edges.filter (fun e => touches e v), units e = 2 := by decide +kernel

theorem colorLoad : ∀ c ∈ edges.image color,
    ∑ e ∈ edges.filter (fun e => color e = c), units e = 2 := by decide +kernel

theorem sumWeight (S : Finset Edge) :
    ∑ e ∈ S, weight e = (↑(∑ e ∈ S, units e) : ℝ) / 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert e S he ih =>
    rw [sum_insert he, sum_insert he, ih, Nat.cast_add, add_div]
    rfl

theorem feasible : Feasible vertices edges weight := by
  refine ⟨fun e _ => div_nonneg (Nat.cast_nonneg _) (zero_le_two), ?_, ?_⟩
  · intro v hv
    rw [sumWeight, vertexLoad v hv, Nat.cast_ofNat, div_self two_ne_zero]
  · intro c hc
    rw [sumWeight, colorLoad c hc, Nat.cast_ofNat, div_self two_ne_zero]

/-- Give each square one slot and reserve a fifth slot for all of color eight. -/
def slot (e : Edge) : ℕ := color e / 2

theorem conflicts : ∀ e ∈ edges, ∀ f ∈ edges,
    separate e f → color e ≠ color f → slot e ≠ slot f := by decide +kernel

theorem packingBound {M : Finset Edge} (hm : IsRainbowMatching edges M) :
    M.card ≤ 5 := by
  let S : Finset ℕ := {0,1,2,3,4}
  have allSlots : ∀ e ∈ edges, slot e ∈ S := by unfold S; decide +kernel
  have h : M.card ≤ S.card := by
    apply card_le_card_of_injOn slot
    · exact fun e he => allSlots e (hm.1 he)
    · intro e he f hf eq
      by_contra ne
      obtain ⟨sep,diff⟩ := hm.2 e he f hf ne
      exact conflicts e (hm.1 he) f (hm.1 hf) sep diff eq
  exact h.trans (by unfold S; decide)

end Rainbow
