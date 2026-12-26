import NGeometry

/-! Moving the three inputs. The shift includes a small multiple of the
endpoint gradient, leaving room in both directions of interpolation. -/

noncomputable section
namespace Stationarity
open Average

variable {d : ℕ} {x g : ℕ → V d} {v : ℕ → ℝ} {σ : Fin 4 → ℝ}

def shift (σ : Fin 4 → ℝ) (g : ℕ → V d) : V d :=
  drift σ g + (time σ / 20) • g 3

lemma time_nn (hs : Simplex σ) : 0 ≤ time σ :=
  add_nonneg (add_nonneg (weights hs).1 (weights hs).2.1) (weights hs).2.2

lemma shift_le (hs : Simplex σ) (u : V d) (c : ℝ)
    (hu : ∀ i : ℕ, i ≤ 3 → dot u (g i) ≤ c) :
    dot u (shift σ g) ≤ 21/20 * time σ * c := by
  obtain ⟨a,b,e⟩ := weights hs
  have j := mul_le_mul_of_nonneg_left (hu 3 (by decide)) (time_nn hs)
  unfold time at j
  simp only [shift, drift, time, ad, md]
  linarith only [j, mul_le_mul_of_nonneg_left (hu 0 (by decide)) a,
    mul_le_mul_of_nonneg_left (hu 1 (by decide)) b,
    mul_le_mul_of_nonneg_left (hu 2 (by decide)) e]

namespace High
variable (r : High x g v)
include r

lemma cost (hs : Simplex σ) (j : ℕ) (hj : j ≤ 3) :
    dot (g j) (shift σ g) ≤ 21/20 * time σ * (1/20) := by
  apply shift_le hs
  intro i hi
  linarith only [two_dot (g j) (g i), r.small i hi, r.small j hj]

lemma deficit (hs : Simplex σ) (i : ℕ) (hi : i < 3) :
    dot (g i - g 3) (shift σ g) ≤ 11/10000 * time σ := by
  have c := shift_le hs (g i - g 3) (1/1000) (g:=g) (fun j hj => r.cross i j hi hj)
  linarith only [c,time_nn hs]

lemma reserve (hs : Simplex σ) (hq : time σ ≤ q) :
    11/10000 * time σ ≤ time σ / 20 *
      (Average.sq (g 3) - dot (g 3) (shift σ g)) := by
  have a : (11:ℝ)/500 ≤ Average.sq (g 3) - dot (g 3) (shift σ g) := by
    unfold q at hq
    linarith only [r.base, hq, r.cost hs 3 (by decide)]
  linarith only [mul_le_mul_of_nonneg_left a (time_nn hs)]

lemma saved (hs : Simplex σ) (hq : time σ ≤ q) :
    Average.sq (x 0 - shift σ g) ≤ (1 - time σ/10)^2 := by
  have lin : 11/100 * time σ ≤ dot (x 0) (shift σ g) := by
    have a (i : ℕ) (hi : i ≤ 3) : dot ((-1:ℝ) • x 0) (g i) ≤ -(11/100) := by
      rw [dm]
      rcases hi.eq_or_lt with e|e
      · rw [e]
        linarith only [r.radial]
      · linarith only [r.start i e]
    have k := shift_le hs _ _ a
    rw [dm] at k
    linarith only [k,time_nn hs]
  have quad : Average.sq (shift σ g) ≤ (time σ)^2 /16 := by
    have b := shift_le hs (shift σ g) _ (g:=g)
      (fun i hi => (dc _ _).le.trans (r.cost hs i hi))
    unfold Average.sq
    linarith only [b,sq_nonneg (time σ)]
  have ht := time_nn hs
  have e := mul_le_mul_of_nonneg_left hq ht
  unfold q at e
  have ini := r.ini
  simp only [Average.sq, sd, dc] at lin quad ini ⊢
  linarith only [lin,quad,e,ht,ini]

end High
end Stationarity
