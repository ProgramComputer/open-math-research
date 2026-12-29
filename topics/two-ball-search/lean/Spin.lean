import Insert

noncomputable section
open Finset
open scoped Classical
namespace PairSearch

variable {s u : Finset ℕ} {c l : ℕ → ℝ} {x i j : ℕ} {p : Play}

/-- Within each group, choose either a fixed order or its reverse
with equal probability. Only precedence probabilities will matter. -/
def spin (e : Draw 1) (z : ℕ → ℝ) (f : Ranking → ℝ) :=
  e.E fun r => (f (promote standard (fun i => r ≤ z i)) +
    f (promote (flipRank standard) (fun i => r ≤ z i))) / 2

namespace spin
variable (e : Draw 1) (z : ℕ → ℝ)

theorem fixed (a : ℝ) : spin e z (fun _ => a) = a := by
  simp only [spin,e.fixed]
  ring

theorem add (f g : Ranking → ℝ) :
    spin e z (fun p => f p + g p) = spin e z f + spin e z g := by
  unfold spin
  rw [← e.add]
  exact e.congr fun _ _ _ => by ring

theorem scale (a : ℝ) (f : Ranking → ℝ) :
    spin e z (fun p => a * f p) = a * spin e z f := by
  unfold spin
  rw [← e.scale]
  exact e.congr fun _ _ _ => by ring

theorem over (s : Finset ℕ) (f : Ranking → ℕ → ℝ) :
    spin e z (fun p => ∑ i ∈ s, f p i) = ∑ i ∈ s, spin e z (fun p => f p i) := by
  induction s using Finset.induction_on with
  | empty => simp [fixed]
  | @insert a t ha ih => simp only [sum_insert ha,add,ih]

theorem mean (s : Finset ℕ) (f : Ranking → ℕ → ℕ → ℝ) :
    spin e z (fun p => mass s (f p)) = mass s (fun i j => spin e z (fun p => f p i j)) := by
  have d : ∀ f : Ranking → ℝ, spin e z (fun p => f p / 2) = spin e z f / 2 := by
    intro g
    unfold spin
    simp only [div_eq_mul_inv,e.mul,e.add]
    ring
  simp only [mass,d,add,over]

theorem select (f : Ranking → ℝ) : ∃ q, f q ≤ spin e z f := by
  unfold spin
  obtain ⟨r,_,_,h⟩ := e.select fun r =>
    (f (promote standard (fun i => r ≤ z i)) +
     f (promote (flipRank standard) (fun i => r ≤ z i))) / 2
  generalize u : promote standard (fun i => r ≤ z i) = a at h
  generalize b : promote (flipRank standard) (fun i => r ≤ z i) = y at h
  rcases le_total (f a) (f y) with g|g
  · exact ⟨a,by linarith only [h,g]⟩
  exact ⟨y,by linarith only [h,g]⟩

theorem earlier (a : ℝ) (hne : i ≠ j)
    (hi : e.E (flag (z i)) = z i) (hj : e.E (flag (z j)) = z j) :
    spin e z (fun q => if q.lt i j then a else 0) = a * ((1 + z i - z j) / 2) := by
  have eq : spin e z (fun q => if q.lt i j then a else 0) =
      e.E (fun r => a * ((1 + flag (z i) r - flag (z j) r) * (2:ℝ)⁻¹)) := by
    apply e.congr
    intro r _ _
    rcases standard.total hne with h|h
    · by_cases g : r ≤ z i <;> by_cases k : r ≤ z j <;>
        simp [promote,flipRank,g,k,h,standard.asymm h,flag] <;> (try split_ifs) <;> linarith
    by_cases g : r ≤ z i <;> by_cases k : r ≤ z j <;>
      simp [promote,flipRank,g,k,h,standard.asymm h,flag] <;> (try split_ifs) <;> linarith
  rw [eq,e.scale,e.mul,e.sub,e.add,e.fixed,hi,hj,div_eq_mul_inv]

end spin

end PairSearch
end
