import TuzaLean.Final
import JointCover
import TuzaSwitchCover
import Balance

noncomputable section
namespace TuzaJoint
open Tuza Tuza.FaceStats Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {O A P : Finset (Finset V)} {τ : ℕ}
  {gs : List (Sym2 V × Finset (Finset V))}

/-- Inventory of the free pages and the surviving threats, charged together. -/
theorem repaired [Fintype V] (h : ScoreOptimal G O A P) (ht : CoverNumber G τ)
    (hg : GreedyGrouping (singleSides G O A P) (singleSources G O A P) gs) :
    τ + cp G O A P + v G O A P + (P.filter (TwoBlue G O)).card + 2 * t G O P +
      8 * (privateHinges G O A P gs).card ≤
      3 * (A.card + P.card) + 2 * (privateHinges G O A P gs).card +
        2 * (2 * v G O A P + 2 * cu G O A P + 3 * c₃ G O A P) +
        u G O A P + 2 * alpha G O A P τ + 2 * sigma G O A P := by
  obtain ⟨B,F,he,_⟩ := TetraFamily.of_hinges h.toOptimal privateMark univ
    (fun a _ => privateMark_private a) (fun a _ => privateMark_blue a) privateMark_inj
    (fun a _ b _ => privateMark_sides h.toOptimal hg a b)
  obtain ⟨L,hL,hcost,hfree⟩ := TuzaUniform.Bridge.switch_cover h F he
  rw [Fintype.card_coe] at hcost
  change L.card ≤ 2 * (privateHinges G O A P gs).card +
    2 * (faceScore G O A (A ∪ P) - 4 * (privateHinges G O A P gs).card) at hcost
  have hj := jointRepair h.toOptimal ht hL hfree
  have hscore := grouped_score h hg
  have heq : faceScore G O A (A ∪ P) = 2*v G O A P + 2*cu G O A P + 3*c₃ G O A P := rfl
  omega

/-- Apply the integer certificate to a single choice of optimal packing. -/
theorem applyBalance [Fintype V] (h : ScoreOptimal G O A P) (ht : CoverNumber G τ)
    (hg : GreedyGrouping (singleSides G O A P) (singleSources G O A P) gs) :
    1273 * τ ≤ 3378 * O.card := by
  have ho := h.toOptimal
  have he := estimates_of_grouped_bounds ho ht hg (ho.double_bounds ht)
      (ho.residual_bounds ht hg) (ho.page_cover ht hg) (coloring_bound ho ht hg)
  have hi := ho.occupied_identity
  rw [ho.parameters.1,← paired_split] at hi
  have hd := grouped_gap ho ht hg
  have ht' : t G O P + (P.filter (TwoBlue G O)).card = P.card :=
    Nat.sub_add_cancel (card_filter_le _ _)
  have hr : t G O P ≤ alpha G O A P τ + sigma G O A P := by
    have := alpha_exact he.link
    have := he.region
    omega
  exact balance (Nat.sub_add_cancel ho.parameters.2) ht' (alpha_exact he.link)
    (sigma_exact ho) hi hd.exact_sum hd.enough he.matching hr he.boundary he.charge
    (repaired h ht hg)

theorem countBound [Finite V] {k : ℕ} (hk : PackingNumber G k) (ht : CoverNumber G τ) :
    1273 * τ ≤ 3378 * k := by
  let _ := Fintype.ofFinite V
  obtain ⟨O,A,P,h,rfl⟩ := score_optimal_exists hk
  obtain ⟨gs,hg⟩ := optimal_greedyGrouping (G:=G) (O:=O) (A:=A) (P:=P)
  exact applyBalance h ht hg

/-- Every finite simple graph admits a triangle cover of size at most
3378/1273 times its maximum triangle packing size. -/
theorem uniformRepair [Finite V] (G : SimpleGraph V) :
    1273 * triangleCoverNumber G ≤ 3378 * trianglePackingNumber G :=
  countBound (trianglePackingNumber_spec G) (triangleCoverNumber_spec G)

#print axioms repaired
#print axioms uniformRepair
end TuzaJoint
