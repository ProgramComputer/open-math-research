import Spin
import Scores

noncomputable section
open Finset
open scoped Classical
namespace PairSearch

variable {s u : Finset ℕ} {c l : ℕ → ℝ} {x i j : ℕ} {p : Play}

variable {t z : ℕ → ℝ} {r b : ℝ} {e : Draw 1}

def adjust (z : ℕ → ℝ) (b r : ℝ) (i : ℕ) := if r ≤ b then 0 else z i

def bias (s : Finset ℕ) (c z : ℕ → ℝ) (j : ℕ) :=
  ∑ i ∈ s, c i * (z i - z j)

def raw (s : Finset ℕ) (c t z : ℕ → ℝ) (x j : ℕ) (b r : ℝ) :=
  c x + D c (insert x s)/2 +
  ((1+flag (t j) r) * c j - c x * flag (t j) r +
    ∑ h ∈ s, c h * flag (max (t j) (t h)) r) / 2 +
  ((1-flag b r)/2) * bias (insert x s) c z j

theorem skip_price (h : ∀ i ∈ s, t i ≤ b) (he : ∀ i ∈ s, e.E (flag (z i)) = z i)
    (hi : i ∈ s) (hj : j ∈ s) (g : t j < r) :
    spin e (adjust z b r) (fun q => if r ≤ t i ∨ q.lt i j then c i else 0) =
      (c i + c i * flag (t i) r + (1-flag b r) * (c i * (z i - z j))
       - (if i = j then c i else 0))/2 := by
  have hz : ∀ a ∈ s, e.E (flag (adjust z b r a)) = adjust z b r a := by
    intro a ha
    by_cases ht : r ≤ b
    · simp only [adjust,ht,↓reduceIte]
      rw [e.congr (g := fun _ => 0) (fun u hu _ => by simp [flag,hu.not_ge]),e.fixed]
    simpa [adjust,ht] using he a ha
  by_cases ij : i = j
  · subst i
    simp [g.not_ge,Ranking.irrefl,flag,spin.fixed]
  by_cases ht : r ≤ t i
  · simp [ht,flag,ht.trans (h _ hi),ij,spin.fixed]
  simp only [ht,false_or,ij,↓reduceIte]
  rw [spin.earlier _ _ _ ij (hz _ hi) (hz _ hj)]
  by_cases hb : r ≤ b <;> simp [flag,adjust,ht,hb] <;> ring

theorem spin_hit (h : ∀ i ∈ s, t i ≤ b) (he : ∀ i ∈ s, e.E (flag (z i)) = z i)
    (hj : j ∈ s) (g : t j < r) :
    spin e (adjust z b r)
        (fun q => ∑ i ∈ s, if r ≤ t i ∨ q.lt i j then c i else 0) =
      (D c s + (∑ i ∈ s, c i * flag (t i) r) +
       (1-flag b r) * bias s c z j - c j)/2 := by
  rw [spin.over]
  rw [sum_congr rfl (fun i hi => skip_price (c := c) h he hi hj g)]
  simp only [div_eq_mul_inv,← sum_mul,sum_sub_distrib,sum_add_distrib,← mul_sum,D,bias]
  simp [hj]

theorem row_raw (hx : x ∉ s) (tx : t x = 0) (hr : 0 < r)
    (h : ∀ i ∈ insert x s, t i ≤ b) (he : ∀ i ∈ insert x s, e.E (flag (z i)) = z i)
    (hj : j ∈ insert x s) :
    spin e (adjust z b r) (fun q => cost (insert x s) c (inject p x t r q) x j) =
      raw s c t z x j b r := by
  by_cases g : r ≤ t j
  · have hb := g.trans (h _ hj)
    have fg : ∀ i, flag (max (t j) (t i)) r = 1 := fun i => by
      simp [flag,g.trans (le_max_left (t j) (t i))]
    simp only [new_miss hx tx hr g,spin.fixed,raw,fg,mul_one]
    simp only [flag,g,hb,↓reduceIte,D_insert hx]
    unfold D
    ring
  have y := lt_of_not_ge g
  have fg : ∀ i, flag (max (t j) (t i)) r = flag (t i) r := fun i => by
    simp [flag,le_max_iff,g]
  simp only [new_hit tx hr y,spin.add,spin.fixed]
  rw [spin_hit h he hj y,raw]
  simp only [fg,sum_insert hx,show flag (t j) r = 0 by simp [flag,g],
    show flag (t x) r = 0 by simp [flag,tx,hr.not_ge]]
  ring

theorem raw_average {d : Draw 1} (hb : d.E (flag b) = b)
    (ht : ∀ i ∈ insert x s, d.E (flag (t i)) = t i) (hj : j ∈ insert x s) :
    d.E (raw s c t z x j b) =
      c x + D c (insert x s)/2 + score s c t x j/2 +
        (1-b)/2 * bias (insert x s) c z j := by
  have h : ∀ i ∈ s, d.E (flag (max (t j) (t i))) = max (t j) (t i) := by
    intro i hi
    rcases le_total (t j) (t i) with y|y
    · rw [max_eq_right y,ht _ (mem_insert_of_mem hi)]
    rw [max_eq_left y,ht _ hj]
  have a := sum_congr (s₁ := s) (s₂ := s) rfl (fun i hi =>
    congrArg (fun y => c i*y) (h i hi))
  unfold raw score
  simp only [div_eq_mul_inv,d.mul,d.add,d.scale,d.sub,d.fixed,hb,ht _ hj,d.over]
  rw [a]

end PairSearch
end
