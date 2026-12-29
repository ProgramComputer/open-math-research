import Drawing

noncomputable section
namespace Query
open scoped Classical

theorem constant_draw (x : ℝ) (n : ℕ) :
    draw p n (fun _ => x) = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [draw,ih];ring

theorem size_bound (n : ℕ) (u : Mask) : size n u ≤ n := by
  induction n generalizing u with
  | zero => exact le_rfl
  | succ n ih =>
    rw [size]
    have := ih (fun i => u (i+1))
    split <;> omega

theorem point_cons (n : ℕ) (u : Mask) (v : Bool) :
    (fun b => point (n+1) u (push v b)) =
      if v = u 0 then point n (fun i => u (i+1)) else fun _ => 0 := by
  funext b
  have eq : (∀ i < n+1, push v b i = u i) ↔
      v = u 0 ∧ ∀ i < n, b i = u (i+1) := by
    constructor
    · exact fun h => ⟨h 0 (by omega),fun i hi => h (i+1) (by omega)⟩
    · rintro ⟨e,h⟩ (_|i) hi
      · exact e
      · exact h i (by omega)
  simp only [point,eq]
  by_cases e : v = u 0 <;> simp [point,e]

theorem sampling : sampleLaw p := by
  intro n
  refine ⟨constant_draw 1 n,?_⟩
  induction n with
  | zero =>
    intro u
    simp [draw,size,point]
  | succ n ih =>
    intro u
    rw [draw,point_cons,point_cons,size]
    have sub : n+1 - size n (fun i => u (i+1)) =
        n - size n (fun i => u (i+1)) + 1 := by
      have := size_bound n (fun i => u (i+1))
      omega
    cases h : u 0 <;> simp only [Bool.false_eq_true,Bool.true_eq_false,
      ↓reduceIte,constant_draw,ih,Nat.add_zero,Nat.succ_sub_succ_eq_sub,sub,pow_succ] <;> ring

end Query
end
