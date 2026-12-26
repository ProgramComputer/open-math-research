import NData
import NQuestion

/-!
For each output rule the three gradient queries are at indices 0, 1, 2.
Index 3 in a plan is where we evaluate the output gradient. This need
not be the last position produced by the three updates.
-/

noncomputable section
namespace Stationarity
open Average

variable {d : ℕ} {σ : Fin 4 → ℝ}

def q : ℝ := 3/40
def w₀ (σ : Fin 4 → ℝ) : ℝ := (14/9) * σ 0
def w₁ (σ : Fin 4 → ℝ) : ℝ := (11/6) * (σ 0 + σ 1)
def w₂ (σ : Fin 4 → ℝ) : ℝ := (978/719) * (σ 0 + σ 1 + σ 2)
def time (σ : Fin 4 → ℝ) : ℝ := w₀ σ + w₁ σ + w₂ σ
def drift (σ : Fin 4 → ℝ) (g : ℕ → V d) : V d :=
  w₀ σ • g 0 + w₁ σ • g 1 + w₂ σ • g 2

lemma sum4 (f : Fin 4 → ℝ) :
    ∑ i, f i = f 0 + (f 1 + (f 2 + f 3)) := by
  rw [show (Finset.univ : Finset (Fin 4)) = {0,1,2,3} by decide]
  simp

lemma mass (hs : Simplex σ) : σ 0 + σ 1 + σ 2 + σ 3 = 1 := by
  have m := hs.2
  rw [sum4] at m
  simpa only [add_assoc] using m

lemma weights (hs : Simplex σ) : 0 ≤ w₀ σ ∧ 0 ≤ w₁ σ ∧ 0 ≤ w₂ σ := by
  unfold w₀ w₁ w₂
  exact ⟨mul_nonneg (by norm_num) (hs.1 0),
    mul_nonneg (by norm_num) (add_nonneg (hs.1 0) (hs.1 1)),
    mul_nonneg (by norm_num) (add_nonneg (add_nonneg (hs.1 0) (hs.1 1)) (hs.1 2))⟩

lemma last_valid : Simplex (Last 3) := by
  constructor
  · intro i
    unfold Last
    split <;> norm_num
  · rw [sum4]
    norm_num [Last]

lemma last_value (x : ℕ → V d) : Output (Last 3) x = x 3 := by
  funext j
  unfold Output
  rw [sum4]
  norm_num [Last]

lemma pos_time (hs : Simplex σ) (ne : σ ≠ Last 3) : 0 < time σ := by
  by_contra! he
  unfold time w₀ w₁ w₂ at he
  apply ne
  funext j
  have h0 := hs.1 0
  have h1 := hs.1 1
  have h2 := hs.1 2
  have h3 := mass hs
  have hj := (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) j
  rcases hj with rfl|rfl|rfl|rfl <;> norm_num [Last] <;> linarith

structure Plan (σ : Fin 4 → ℝ) (x g : ℕ → V d) : Prop where
  grad : g 4 = 0
  one : x 1 = x 0 - (14/9:ℝ) • g 0
  two : x 2 = x 1 - (11/6:ℝ) • g 1
  out : x 3 = x 2 - (978/719:ℝ) • g 2 + drift σ g
  origin : x 4 = 0

lemma History.plan {x g : ℕ → V d} (p : History x g) : Plan (Last 3) x g := by
  refine ⟨p.grad, p.one, p.two, ?_, p.origin⟩
  norm_num [p.three, drift, w₀, w₁, w₂, Last]

def track (x g : ℕ → V d) (i : ℕ) : V d :=
  if i = 3 then x 2 - (978/719:ℝ) • g 2 else x i

lemma Plan.average {x g : ℕ → V d} (p : Plan σ x g) (hs : Simplex σ) :
    Output σ (track x g) = x 3 := by
  funext j
  unfold Output
  rw [sum4, p.out]
  norm_num [track, drift, w₀, w₁, w₂, p.two, p.one]
  have h3 : σ 3 = 1 - σ 0 - σ 1 - σ 2 := by linarith only [mass hs]
  rw [h3]
  ring

end Stationarity
