import NTarget
import NNear
import NFar

/-! The two constructions cover the entire simplex.
No worst-case function needs to attain the supremum. -/
noncomputable section
namespace Stationarity
open Average (Simplex Last snn)

variable {σ : Fin 4 → ℝ}

lemma score (σ : Fin 4 → ℝ) : Score 1 1 h σ = sSup (GapsNorm 1 1 h σ) := by
  simp [Score]

lemma endpoint_bounds :
    B < Score 1 1 h (Last 3) ∧ Score 1 1 h (Last 3) ≤ B + tilt * eps := by
  rw [score]
  obtain ⟨a,ha,hb⟩ := witness
  refine ⟨lt_of_lt_of_le hb (le_csSup (bounded last_valid) ha), csSup_le ⟨a,ha⟩ ?_⟩
  intro k hk
  obtain ⟨d,_,x,g,v,p,m,_,ini,rfl⟩ := actual hk
  exact (estimate p m ini).1

lemma narrow :
    Score 1 1 h (Last 3) < (1 + 3/1000000000) * B :=
  lt_of_le_of_lt endpoint_bounds.2 (by norm_num [B,tilt,eps,D])

lemma close_case (hs : Simplex σ) (t : 0 < time σ) (l : time σ ≤ q) :
    Score 1 1 h (Last 3) < Score 1 1 h σ := by
  let f := factor (time σ)
  have h1 : 1 < f := improved t l
  have hf : 0 < f := lt_trans zero_lt_one h1
  obtain ⟨a,ha,hb⟩ := witness
  have upperK (k : ℝ) (hk : k ∈ GapsNorm 1 1 h (Last 3)) (hB : B < k) :
      k ≤ Score 1 1 h σ / f := by
    rw [le_div_iff₀ hf, mul_comm,score]
    exact le_csSup (bounded hs) (near hs l hk hB)
  have z : Score 1 1 h (Last 3) ≤ Score 1 1 h σ / f := by
    rw [score]
    refine csSup_le ⟨a,ha⟩ ?_
    intro k hk
    rcases le_or_gt k B with s|s
    · exact (s.trans hb.le).trans (upperK a ha hb)
    · exact upperK k hk s
  have pos := lt_trans (by norm_num [B,D] : 0 < B) endpoint_bounds.1
  exact lt_of_lt_of_le (lt_mul_of_one_lt_right pos h1) ((le_div_iff₀ hf).mp z)

theorem strict (hs : Simplex σ) (ne : σ ≠ Last 3) :
    Score 1 1 h (Last 3) < Score 1 1 h σ := by
  rcases le_total (time σ) q with t|t
  · exact close_case hs (pos_time hs ne) t
  · have upper : Score 1 1 h (Last 3) < 1/(D-q)^2 :=
      lt_of_le_of_lt endpoint_bounds.2 (by norm_num [B,D,tilt,eps,q])
    apply lt_of_lt_of_le upper
    rw [score]
    exact le_csSup (bounded hs) (Scalar.example_far hs t)

theorem optimal : BestScore 1 1 h = Score 1 1 h (Last 3) := by
  let S := {a | ∃ σ, Simplex σ ∧ a = Score 1 1 h σ}
  have last : Score 1 1 h (Last 3) ∈ S := ⟨_,last_valid,rfl⟩
  have lo : ∀ y ∈ S, Score 1 1 h (Last 3) ≤ y := by
    rintro _ ⟨w,hw,rfl⟩
    by_cases e : w = Last 3
    · exact le_of_eq (by rw [e])
    · exact (strict hw e).le
  exact le_antisymm (csInf_le ⟨_,lo⟩ last) (le_csInf ⟨_,last⟩ lo)

theorem resolution : Disproof := by
  intro conj
  have pos (i : Fin 3) : 0 < h i := by unfold h; split <;> norm_num
  have eq : Benchmark h = B := by
    unfold Benchmark B D
    rw [show (Finset.univ : Finset (Fin 3)) = {0,1,2} by decide]
    norm_num [h]
  have l := (conj 3 (by decide) 1 1 (by norm_num) (by norm_num) h pos).mpr
    (show Score 1 1 h (Last 3) > Benchmark h by rw [eq]; exact endpoint_bounds.1)
  exact (not_lt_of_ge optimal.ge) l

#print axioms Stationarity.resolution
end Stationarity
