import Counts

noncomputable section
namespace CutGame
open Part Finset
open scoped Classical

private theorem extra (x : Color) : ∃ y z, Three x y z := by
  cases x
  · exact ⟨.green,.blue,by constructor <;> decide⟩
  · exact ⟨.blue,.red,by constructor <;> decide⟩
  · exact ⟨.red,.green,by constructor <;> decide⟩

/-- Complete the commitments to three distinct colors. -/
theorem extend {P Q R : Color → Prop}
    (hp : ∀ x y, P x → P y → x = y)
    (hq : ∀ x y, Q x → Q y → x = y)
    (hr : ∀ x y, R x → R y → x = y)
    (pq : ∀ x, P x → Q x → False) (pr : ∀ x, P x → R x → False)
    (qr : ∀ x, Q x → R x → False) :
    ∃ x y z, Three x y z ∧ (∀ a, P a → a = x) ∧
        (∀ a, Q a → a = y) ∧ (∀ a, R a → a = z) := by
  by_cases p : ∃ x, P x <;> by_cases q : ∃ y, Q y <;> by_cases r : ∃ z, R z
  · obtain ⟨x,hx⟩ := p
    obtain ⟨y,hy⟩ := q
    obtain ⟨z,d⟩ := third (show x ≠ y from fun e => pq y (e ▸ hx) hy)
    refine ⟨x,y,z,d,fun a h => hp a x h hx,
      fun a h => hq a y h hy,?_⟩
    intro a h
    rcases d.all a with e|e|e
    · exact (pr x hx (e ▸ h)).elim
    · exact (qr y hy (e ▸ h)).elim
    exact e
  · obtain ⟨x,hx⟩ := p
    obtain ⟨y,hy⟩ := q
    obtain ⟨z,d⟩ := third (show x ≠ y from fun e => pq y (e ▸ hx) hy)
    exact ⟨x,y,z,d,fun a h => hp a x h hx,
      fun a h => hq a y h hy,fun a h => (r ⟨a,h⟩).elim⟩
  · obtain ⟨x,hx⟩ := p
    obtain ⟨z,hz⟩ := r
    obtain ⟨y,d⟩ := third (show x ≠ z from fun e => pr z (e ▸ hx) hz)
    exact ⟨x,y,z,⟨d.xz,d.xy,Ne.symm d.yz⟩,fun a h => hp a x h hx,
      fun a h => (q ⟨a,h⟩).elim,fun a h => hr a z h hz⟩
  · obtain ⟨x,hx⟩ := p
    obtain ⟨y,z,d⟩ := extra x
    exact ⟨x,y,z,d,fun a h => hp a x h hx,
      fun a h => (q ⟨a,h⟩).elim,fun a h => (r ⟨a,h⟩).elim⟩
  · obtain ⟨y,hy⟩ := q
    obtain ⟨z,hz⟩ := r
    obtain ⟨x,d⟩ := third (show y ≠ z from fun e => qr z (e ▸ hy) hz)
    exact ⟨x,y,z,⟨Ne.symm d.xz,Ne.symm d.yz,d.xy⟩,fun a h => (p ⟨a,h⟩).elim,
      fun a h => hq a y h hy,fun a h => hr a z h hz⟩
  · obtain ⟨y,hy⟩ := q
    obtain ⟨x,z,d⟩ := extra y
    exact ⟨x,y,z,d.swap,fun a h => (p ⟨a,h⟩).elim,
      fun a h => hq a y h hy,fun a h => (r ⟨a,h⟩).elim⟩
  · obtain ⟨z,hz⟩ := r
    obtain ⟨x,y,d⟩ := extra z
    exact ⟨x,y,z,⟨d.yz,Ne.symm d.xy,Ne.symm d.xz⟩,fun a h => (p ⟨a,h⟩).elim,
      fun a h => (q ⟨a,h⟩).elim,fun a h => hr a z h hz⟩
  · obtain ⟨x,y,z,d⟩ : ∃ x y z, Three x y z := ⟨.red,.green,.blue,by constructor <;> decide⟩
    exact ⟨x,y,z,d,fun a h => (p ⟨a,h⟩).elim,
      fun a h => (q ⟨a,h⟩).elim,fun a h => (r ⟨a,h⟩).elim⟩


end CutGame
end
