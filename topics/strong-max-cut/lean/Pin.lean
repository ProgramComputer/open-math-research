import Anchors

noncomputable section
namespace CutGame
open Part Finset
open scoped Classical

variable {s : Paint} {g : Part} {x : Color}

def slots (g : Part) (f : ℕ → Prop) [DecidablePred f] :=
  ((range (size g)).filter f).card

theorem selected (s : Paint) (g : Part) (c : Color) (f : ℕ → Prop) [DecidablePred f] :
    someNum s g c f = ∑ i ∈ (range (size g)).filter f, if s (g,i) = c then 1 else 0 := by
  rw [sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases a : f i <;> by_cases b : s (g,i) = c <;> simp [a,b]

theorem local_bound (s : Paint) (g : Part) (c : Color) (f : ℕ → Prop) [DecidablePred f] :
    someNum s g c f ≤ slots g f := by
  rw [selected]
  calc
    _ ≤ ∑ _ ∈ (range (size g)).filter f, 1 := sum_le_sum fun i _ => by split <;> omega
    _ = _ := by simp [slots]

theorem Mono.selected (m : Mono s g x) (c : Color) (f : ℕ → Prop) [DecidablePred f] :
    someNum s g c f = if x = c then slots g f else 0 := by
  rw [CutGame.selected]
  calc
    _ = ∑ _ ∈ (range (size g)).filter f, if x = c then 1 else 0 :=
      sum_congr rfl fun i hi => by rw [m i (mem_range.mp (mem_filter.mp hi).1)]
    _ = _ := by by_cases h : x = c <;> simp [slots,h]

theorem pin (m : Mono s Z x) (c : Color) (n : ℕ) (h : n ≤ 400) :
    someNum s Z c (fun j => j < n) = if x = c then n else 0 := by
  have a : (range (size Z)).filter (fun j => j < n) = range n := by
    ext i
    simp only [mem_filter,mem_range,size]
    omega
  rw [m.selected]
  simp only [slots,a,card_range]

theorem c_to_e (i : ℕ) : slots E (fun j => i % 5 = j) = 1 := by
  have e : (range (size E)).filter (fun j => i % 5 = j) = {i % 5} := by
    ext j
    simp only [mem_filter,mem_range,size,mem_singleton]
    omega
  rw [slots,e,card_singleton]

theorem e_to_c (i : ℕ) (h : i < size E) : slots C (fun j => j % 5 = i) = 4 := by
  have q : ∀ u : Fin 5, slots C (fun j => j % 5 = u.val) = 4 := by decide +kernel
  exact q ⟨i,h⟩

theorem b_to_d (i : ℕ) : slots D (fun j => i % 2 = j % 2) = 2 := by
  have q : ∀ u : Fin 2, slots D (fun j => u.val = j % 2) = 2 := by decide +kernel
  exact q ⟨i % 2,by omega⟩

theorem d_to_b (i : ℕ) : slots B (fun j => j % 2 = i % 2) = 3 := by
  have q : ∀ u : Fin 2, slots B (fun j => j % 2 = u.val) = 3 := by decide +kernel
  exact q ⟨i % 2,by omega⟩

end CutGame
end
