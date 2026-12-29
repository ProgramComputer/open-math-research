import Witnesses
import Plans

namespace Inventory
open Plan

theorem amount (p : Plan 3) (h : legal p) : 0 ≤ root p ∧ root p ≤ 3 := by
  cases p
  exact ⟨h.1,h.2.1⟩

theorem minima : optimal 1 first ∧ optimal 2 middle ∧ optimal 3 third := by
  obtain ⟨⟨a,x⟩,⟨b,y⟩,⟨c,z⟩,_⟩ := witnesses
  have low (p : Plan 3) (h : legal p) :
      cost 1 first ≤ cost 1 p ∧ cost 2 middle ≤ cost 2 p ∧ cost 3 third ≤ cost 3 p := by
    obtain ⟨u,v⟩ := amount p h
    rcases u.eq_or_lt with e | t
    · obtain ⟨r,s,w,_⟩ := noneCost p h e.symm
      exact ⟨by linarith only [x,r], by linarith only [y,s], by linarith only [z,w]⟩
    · obtain ⟨r,s,w⟩ := paidCost p h t
      exact ⟨by linarith only [x,r,v], by linarith only [y,s], by linarith only [z,w,v]⟩
  exact ⟨⟨a,fun p h => (low p h).1⟩,⟨b,fun p h => (low p h).2.1⟩,
    ⟨c,fun p h => (low p h).2.2⟩⟩

/-- A gap of at least 1/25 between two fixed trees survives a stock
perturbation of less than 1/2550, even allowing both costs to vary. -/
theorem impossible {x i : ℝ} (h : band i x) {p r : Plan 3} (hp : optimal x p)
    (hr : legal r) (gap : cost i r + 1/25 ≤ cost i p) : False := by
  obtain ⟨a,b⟩ := h
  let t := max (x-i) (i-x)
  have st : t < 1/2550 := max_lt (by linarith) (by linarith)
  have u : x ≤ i + t := by linarith only [show x-i ≤ t from le_max_left _ _]
  have v : i ≤ x + t := by linarith only [show i-x ≤ t from le_max_right _ _]
  have c := lip p v u
  have d := lip r u v
  norm_num at c d
  linarith only [gap,hp.2 r hr,c,d,st]

theorem intervals (x : ℝ) (p : Plan 3) (hp : optimal x p) :
    ((band 1 x ∨ band 3 x) → 0 < root p) ∧ (band 2 x → root p = 0) := by
  obtain ⟨⟨a,v⟩,⟨b,w⟩,⟨c,z⟩,_⟩ := witnesses
  have low := (amount p hp.1).1
  constructor
  · intro h
    rcases low.eq_or_lt with e | r
    · obtain ⟨f,_,g,_⟩ := noneCost p hp.1 e.symm
      rcases h with l | l
      · exact (impossible l hp a (by linarith only [v,f])).elim
      · exact (impossible l hp c (by linarith only [z,g])).elim
    · exact r
  · intro h
    rcases low.eq_or_lt with e | r
    · exact e.symm
    · have g := (paidCost p hp.1 r).2.1
      exact (impossible h hp b (by linarith only [w,g])).elim

theorem forced :
    (∀ p : Plan 3, optimal 1 p → root p = 3) ∧
    (∀ p : Plan 3, optimal 3 p → root p = 3) := by
  obtain ⟨⟨a,v⟩,_,⟨c,w⟩,_⟩ := witnesses
  constructor
  · intro p h
    have z := (intervals 1 p h).1 (Or.inl (by norm_num [band]))
    exact le_antisymm (amount p h.1).2
      (by linarith only [v,(paidCost p h.1 z).1,h.2 first a])
  · intro p h
    have z := (intervals 3 p h).1 (Or.inr (by norm_num [band]))
    exact le_antisymm (amount p h.1).2
      (by linarith only [w,(paidCost p h.1 z).2.2,h.2 third c])

end Inventory
