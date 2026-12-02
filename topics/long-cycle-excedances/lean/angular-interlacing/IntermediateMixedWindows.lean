import IntermediateAngularMiddle
import RepositoryStrictHalfWindows
import RepositoryCenterSign
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open LongCycles LongCycleFinite Real Polynomial OpenMathResearch.LongCycleExcedances
open private exists_zero_of_signed_grid_endpoints from CellReadout

/-- A rank can be supplied by an analytic old zero or a dyadic sign change.
Only the two endpoint values of the reduced successor are needed. -/
def intermediateWindow (P Q : ℝ[X]) (rank : ℕ) (l u : ℝ) : Prop :=
  ((l = u ∧ P.IsRoot (-l)) ∨ (l < u ∧ P.eval (-l)*P.eval (-u) < 0)) ∧
  0 < (-1:ℝ)^rank*Q.eval (-l) ∧ 0 < (-1:ℝ)^rank*Q.eval (-u)

/-- The middle comparison on an open angular cell gives a singleton
window if the old row changes sign at its boundaries and its successor
has the required sign at each old zero inside. -/
theorem intermediateWindow_of_analytic_signs {P Q : ℝ[X]} {a b : ℝ} (hab : a < b)
    (j : ℕ) (ha : 0 < (-1:ℝ)^(j+1)*P.eval (-a))
    (hb : 0 < (-1:ℝ)^(j+2)*P.eval (-b))
    (hQ : ∀ x ∈ Set.Ioo a b, P.IsRoot (-x) → 0 < (-1:ℝ)^j*Q.eval (-x)) :
    ∃ l u : ℝ, a < l ∧ u < b ∧ intermediateWindow P Q j l u := by
  have continuous : ContinuousOn (fun x : ℝ => P.eval (-x)) (Set.Icc a b) :=
    (P.continuous.comp continuous_neg).continuousOn
  obtain ⟨x,hx,hz⟩ := exists_zero_of_signed_grid_endpoints hab.le _ continuous (j+1) ha hb
  exact ⟨x,x,hx.1,hx.2,Or.inl ⟨rfl,hz⟩,hQ x hx hz,hQ x hx hz⟩

/-- Complete original interlacing follows from its literal signed exterior
roots and one certified interval strictly inside each subsequent phase cell.
Singletons and positive-width intervals can be mixed at arbitrary ranks. -/
theorem original_interlacing_of_mixed_phase_cells {n k : ℕ} (hn : 144 ≤ n)
    (hk : 2 ≤ k) (hkn : k ≤ n)
    (front : ∃ f : Fin (uniformJoinRank n) → ℝ, StrictMono f ∧ ∀ i,
      0 < f i ∧ f i < exp (-exteriorIntegerSeamLog n) ∧
      (enumerator n k).eval (-f i) = 0 ∧
      0 < (-1:ℝ)^(i.val+2)*(enumerator (n+1) k).eval (-f i))
    (middle : ∀ j : ℕ, uniformJoinRank n+1 ≤ j → j+1 ≤ n/2 →
      ∃ l u : ℝ, exp (-angleCoordinate (integerPhaseAngle n j)) < l ∧
        u < exp (-angleCoordinate (integerPhaseAngle n (j+1))) ∧
        intermediateWindow (enumerator n k).divX (enumerator (n+1) k).divX j l u) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
    WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) := by
  obtain ⟨f,hf,hfront⟩ := front
  let H := uniformJoinRank n
  let y (j : ℕ) := exp (-angleCoordinate (integerPhaseAngle n j))
  let P := (enumerator n k).divX
  let Q := (enumerator (n+1) k).divX
  have hn0 : 0 < n := by omega
  obtain ⟨hstart,_,_,hseam⟩ := intermediate_integer_middle_first_sample hn
  have domain {j : ℕ} (hj : H+1 ≤ j) (hc : j ≤ n/2) :
      integerPhaseAngle n j ∈ Set.Ioc 0 (π/2) := by
    refine ⟨hstart.trans_le ((integerPhaseAngle_strictMono hn0).monotone hj),?_⟩
    have a : (2:ℝ)*(j:ℝ) ≤ n := by exact_mod_cast (show 2*j ≤ n by omega)
    apply (div_le_iff₀ (by exact_mod_cast hn0 : 0 < (n:ℝ))).mpr
    nlinarith only [mul_le_mul_of_nonneg_right a pi_pos.le]
  have mono {i j : ℕ} (first : H+1 ≤ i) (ord : i ≤ j) (last : j ≤ n/2) :
      y i ≤ y j := angular_modulus_strictMonoOn.monotoneOn
        (domain first (ord.trans last)) (domain (first.trans ord) last)
        ((integerPhaseAngle_strictMono hn0).monotone ord)
  have below {j : ℕ} (first : H+1 ≤ j) (last : j ≤ n/2) : y j ≤ 1 := by
    have d := domain first last
    have h := angular_modulus_strictMonoOn.monotoneOn d
      (show π/2 ∈ Set.Ioc 0 (π/2) from ⟨by positivity,le_rfl⟩) d.2
    simpa only [y,angleCoordinate,cos_pi_div_two,mul_zero,zero_div,neg_zero,exp_zero] using h
  have heval (m : ℕ) (hm : 0 < m) (v : ℝ) :
      (enumerator m k).eval (-v)=(-v)*(enumerator m k).divX.eval (-v) := by
    have h := (LongCycleBounds.Band.actual_general_cycle_row hk hm).trans
      (congrArg (fun R : ℝ[X] => X*R) (generalCycleQuotient_eq_divX m k hm hk))
    exact (congrArg (fun R : ℝ[X] => R.eval (-v)) h).trans (by simp)
  have frontWindow (i : Fin H) : intermediateWindow P Q (i.val+1) (f i) (f i) := by
    obtain ⟨hp,_,hz,hs⟩ := hfront i
    rw [heval n hn0] at hz
    rw [heval (n+1) (by omega),pow_succ (-1:ℝ) (i.val+1)] at hs
    have e : (-1:ℝ)^(i.val+1)*(-1)*((-f i)*Q.eval (-f i)) =
        f i*((-1:ℝ)^(i.val+1)*Q.eval (-f i)) := by ring
    rw [show (enumerator (n+1) k).divX=Q from rfl,e] at hs
    have sign := pos_of_mul_pos_right hs hp.le
    exact ⟨Or.inl ⟨rfl,(mul_eq_zero.mp hz).resolve_left (neg_ne_zero.mpr hp.ne')⟩,sign,sign⟩
  let I := Fin ((n-2)/2)
  have endpoints (i : I) : ∃ l u : ℝ, intermediateWindow P Q (i.val+1) l u ∧
      (∀ hi : i.val < H, l=f ⟨_,hi⟩ ∧ u=f ⟨_,hi⟩) ∧
      (H ≤ i.val → y (i.val+1) < l ∧ u < y (i.val+2)) := by
    by_cases hi : i.val < H
    · exact ⟨_,_,frontWindow ⟨i.val,hi⟩,fun _=>⟨rfl,rfl⟩,fun h=>by omega⟩
    · have il := i.isLt
      obtain ⟨l,u,hl,hu,h⟩ := middle (i.val+1) (by omega) (by omega)
      exact ⟨l,u,h,fun h=>False.elim (hi h),fun _=>⟨hl,hu⟩⟩
  choose l u win small large using endpoints
  apply original_strict_and_weak_of_half_axis_windows hk hkn l u
  · intro i
    by_cases hi : i.val < H
    · rw [(small i hi).1]; exact (hfront ⟨_,hi⟩).1
    · exact (exp_pos _).trans (large i (by omega)).1
  · intro i
    by_cases hi : i.val < H
    · rw [(small i hi).2]
      exact (hfront ⟨_,hi⟩).2.1.trans_le (hseam.le.trans (by
        obtain ⟨hp,hh,_,_⟩ := intermediate_integer_middle_first_sample hn
        exact (angular_modulus_lt_one ⟨hp,hh⟩).le))
    · have il := i.isLt
      exact (large i (by omega)).2.trans_le (below (by omega) (by omega))
  · intro i j hij
    have ij : i.val < j.val := hij
    by_cases hj : j.val < H
    · have hi := ij.trans hj
      rw [(small i hi).2,(small j hj).1]
      exact hf (show (⟨i.val,hi⟩ : Fin H) < ⟨j.val,hj⟩ from hij)
    · have jl := j.isLt
      have hlow := (large j (by omega)).1
      by_cases hi : i.val < H
      · rw [(small i hi).2]
        exact ((hfront ⟨_,hi⟩).2.1.trans_le hseam.le).trans
          ((mono (i:=H+1) (j:=j.val+1) le_rfl (by omega) (by omega)).trans_lt hlow)
      · exact (large i (by omega)).2.trans_le
          ((mono (i:=i.val+2) (j:=j.val+1) (by omega) (by omega) (by omega)).trans hlow.le)
  · exact fun i => (win i).1
  · exact fun i => (win i).2.1
  · exact fun i => (win i).2.2
  · exact original_next_center_sign hk hkn

#print axioms intermediateWindow_of_analytic_signs
#print axioms original_interlacing_of_mixed_phase_cells
end RepositoryQuotientAudit
