import RationalAmplitudeRadial
import RationalAmplitudeActualHeight

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances.RationalAmplitude
open Real

/-- A validated set of cutoff weights together with the range they cover. -/
structure CertifiedCutoffGroup where
  first : ℕ
  last : ℕ
  factors : List ℕ
  valid : factorsValid first factors = true
  length : factors.length = last-1

def CertifiedCutoffGroup.key (g : CertifiedCutoffGroup) : ℕ × ℕ × List ℕ :=
  (g.first,g.last,g.factors)

def boxKey (pair : ScalarBox × List ℕ) : ℕ × ℕ × List ℕ :=
  (pair.1.firstCutoff,pair.1.lastCutoff,pair.2)

def CutoffGroupsCover (groups : List CertifiedCutoffGroup) : Prop :=
  ∀ k, 8 ≤ k → k ≤ 499 → ∃ g ∈ groups, g.first ≤ k ∧ k ≤ g.last

/-- A closed finite coverage check gives the cutoff-group selection rule. -/
theorem cutoffGroupsCover_of_check {groups : List CertifiedCutoffGroup}
    (h : groups.flatMap (fun g => List.range' g.first (g.last+1-g.first)) =
      List.range' 8 492) :
    CutoffGroupsCover groups := by
  intro k hk hk'
  have hm : k ∈ List.range' 8 492 := List.mem_range'_1.mpr ⟨hk,by omega⟩
  rw [←h] at hm
  obtain ⟨g,hg,hspan⟩ := List.mem_flatMap.mp hm
  obtain ⟨h₀,h₁⟩ := List.mem_range'_1.mp hspan
  exact ⟨g,hg,h₀,by omega⟩

/-- The uniform conclusion on a single height interval. -/
def HeightBudget (first last : ℕ) : Prop :=
  ∀ {n k : ℕ} {s : ℝ}, 8 ≤ k → k ≤ 499 → 1000 ≤ n → 20*k ≤ n →
    0 ≤ s → (first:ℝ)/2 ≤ s → s ≤ (last:ℝ)/2 →
    1 ≤ (n:ℝ)*(π/numeratorRadius s)^2 →
    TwoCircleBudget n k s (numeratorRadius s)
      (radialAmplitudeCost k (fun j => ‖numeratorLogSeries s j‖))

def AllFrequencies : Prop :=
  ∀ (s : ℝ) (first k : ℕ), k ≤ 499 → (first:ℝ)/2 ≤ s → FrequencyBox s first k

/-- Transfer the traced coefficient vector and the accepted scalar boxes to
one real height interval by selecting the validated group containing k. -/
theorem selectedHeightBudget {first last c₁ : ℕ} {costs tracedCosts : List ℕ}
    {inputs : HeightInputs} {q qHalf : UpDyadic} {state : HeightState}
    {boxes : List (ScalarBox × List ℕ)} {groups : List CertifiedCutoffGroup}
    (hfrequencies : AllFrequencies)
    (hgroups : CutoffGroupsCover groups)
    (hkeys : boxes.map boxKey = groups.map CertifiedCutoffGroup.key)
    (hcount : costs.length = 498)
    (hvalid : inputs.initialValid first last c₁ q qHalf state = true)
    (htrace : HeightTrace inputs 2 state tracedCosts)
    (hmatch : costs = c₁ :: tracedCosts)
    (hlayout : boxes.all (fun (box, _) =>
      decide (box.radius = inputs.radius ∧ box.firstHeight = first ∧ box.lastHeight = last)) = true)
    (haccept : boxes.all (fun (box, factors) => box.accepts costs factors) = true) :
    HeightBudget first last := by
  intro n k s hk hk' hn hnk hs hu hv hphase
  obtain ⟨g,hg,hg₀,hg₁⟩ := hgroups k hk hk'
  have hgm : g.key ∈ boxes.map boxKey := by
    rw [hkeys]
    exact List.mem_map_of_mem hg
  obtain ⟨⟨box,factors⟩,hmem,heq⟩ := List.mem_map.mp hgm
  have hfirst : box.firstCutoff = g.first := congrArg Prod.fst heq
  have hlast : box.lastCutoff = g.last := congrArg (fun key => key.2.1) heq
  have hfactor : factors = g.factors := congrArg (fun key => key.2.2) heq
  obtain ⟨hr,hlo,hhi⟩ : box.radius = inputs.radius ∧ box.firstHeight = first ∧
      box.lastHeight = last := of_decide_eq_true (List.all_eq_true.mp hlayout _ hmem)
  obtain ⟨hrU,hcoeff⟩ :=
    actualHeightCoefficients hvalid htrace hk hs hu hv (hfrequencies s first k hk' hu)
  rw [←hmatch] at hcoeff
  have hweight : factorsValid box.firstCutoff factors = true := by
    rw [hfirst,hfactor]
    exact g.valid
  have hlen : k-1 ≤ factors.length := by rw [hfactor,g.length]; omega
  have hcs : k-1 ≤ costs.length := by omega
  have hR := numeratorRadius_pos s
  have hRsq : (numeratorRadius s)^2 = s^2+π^2 := Real.sq_sqrt (by positivity)
  apply ScalarBox.twoCircleBudget (List.all_eq_true.mp haccept _ hmem) hweight
    (fun j => ‖numeratorLogSeries s j‖) hk (by simpa [hfirst] using hg₀)
    (by simpa [hlast] using hg₁) hn hnk hs (by simpa [hlo] using hu)
    (by simpa [hhi] using hv) hR hRsq hphase (by simpa [hr] using hrU) hcs hlen
  intro j hj
  exact ⟨norm_nonneg _,hcoeff j (hj.trans_le hcs) (by omega)⟩

theorem HeightBudget.join {first middle last : ℕ} (left : HeightBudget first middle)
    (right : HeightBudget middle last) : HeightBudget first last := by
  intro n k s hk hk' hn hnk hs hu hv hphase
  rcases le_total s ((middle:ℝ)/2) with h | h
  · exact left hk hk' hn hnk hs hu h hphase
  · exact right hk hk' hn hnk hs h hv hphase

/-- These are the exact size and height constraints supplying the checked
domain. The bound on n is on the old row. -/
theorem HeightBudget.actual {n k : ℕ} {s : ℝ} (budget : HeightBudget 0 630)
    (hk : 8 ≤ k) (hnlo : 1000 ≤ n) (hnhi : n < 10000) (haspect : 20*k ≤ n)
    (hs : 0 ≤ s) (hphase : 1 ≤ (n:ℝ)*(π/numeratorRadius s)^2) :
    TwoCircleBudget n k s (numeratorRadius s)
      (radialAmplitudeCost k (fun j => ‖numeratorLogSeries s j‖)) := by
  have hR := numeratorRadius_pos s
  have hRsq : (numeratorRadius s)^2 = s^2+π^2 := Real.sq_sqrt (by positivity)
  have h₀ : s^2+π^2 ≤ (n:ℝ)*π^2 := by
    have h := (le_div_iff₀ (sq_pos_of_pos hR)).1 (show 1 ≤ (n:ℝ)*π^2/(numeratorRadius s)^2 by
      simpa only [div_pow,←mul_div_assoc] using hphase)
    simpa only [one_mul,hRsq] using h
  have hn' : (n:ℝ) ≤ 10000 := by exact_mod_cast hnhi.le
  have hP := pow_le_pow_left₀ pi_pos.le pi_enclosure.2 2
  have hSq : s^2 ≤ (315:ℝ)^2 := by
    have h₁ := mul_le_mul_of_nonneg_right hn' (sq_nonneg π)
    have h₂ := mul_le_mul_of_nonneg_left hP (by norm_num : (0:ℝ) ≤ 9999)
    norm_num [piUpper] at h₂
    linarith only [h₀,h₁,h₂]
  have hhi : s ≤ 315 := (sq_le_sq₀ hs (by norm_num)).mp hSq
  exact budget hk (by omega) hnlo haspect hs (by simpa using hs) (by norm_num; exact hhi) hphase

#print axioms selectedHeightBudget
#print axioms HeightBudget.actual
end OpenMathResearch.LongCycleExcedances.RationalAmplitude
