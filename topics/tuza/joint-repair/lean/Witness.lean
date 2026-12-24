import UniformRepair
import StageStatement

noncomputable section
namespace TuzaJoint
open Tuza Tuza.FaceStats Finset
open scoped Classical

/-- Realize the two successive families of edges in the proposed construction.
The second family pays only for threats that survived the first choice. -/
theorem stageTheorem : StageStatement := by
  intro V _ G O A P gs τ J h ht hg hJ
  subst J
  have ho := h.toOptimal
  obtain ⟨B,F,he,_⟩ := TetraFamily.of_hinges ho privateMark univ
    (fun a _ => privateMark_private a) (fun a _ => privateMark_blue a) privateMark_inj
    (fun a _ b _ => privateMark_sides ho hg a b)
  obtain ⟨L,hL,hcost,hfree⟩ := TuzaUniform.Bridge.switch_cover h F he
  rw [Fintype.card_coe] at hcost
  change L.card ≤ 2 * (privateHinges G O A P gs).card +
    2 * (faceScore G O A (A ∪ P) - 4 * (privateHinges G O A P gs).card) at hcost
  obtain ⟨C,hc,hcount,residual⟩ := openAll ho hL hfree
  have hscore := grouped_score h hg
  -- Each remaining triangle contributes three labels. The page label has
  -- one common edge even when different threats strike different gates.
  let I := {W : Finset V // G.IsNClique 3 W ∧ Disjoint (triangleEdges G W) C}
  let W : I → Finset V := Subtype.val
  choose page gate free base th nl using
    fun i : I => residual (W i) i.property.1 i.property.2
  let pos : I → ↥A := fun i => ⟨page i,(th i).page⟩
  obtain ⟨Z,hZ⟩ := ho.retain_doubles
  have limit : ∀ M : Finset I, Ryser.Pack pos free base M →
      M.card ≤ alpha G O A P τ - (t G O P - sigma G O A P) := by
    intro M hM
    have hmatch := hZ.exchange ho ht (J := pos) th nl hM
    have hgain := hZ.gain
    unfold alpha
    omega
  obtain ⟨D,hsize,hd,hit⟩ := repair_threats (W := W) ho.outer (fun _ hx => ho.outerMax hx)
    (J := pos) (f := free) (e := base) (fun i => (th i).atGate ho)
    (fun i => (th i).free_in) (fun i => (th i).base_in) limit
  refine ⟨C,D,hc,hd,by omega,residual,hsize,?_,?_⟩
  · intro e he
    exact (mem_union.mp he).elim (hc e) (hd e)
  intro T hT
  by_cases hm : Disjoint (triangleEdges G T) C
  · obtain ⟨e,he,hs⟩ := hit ⟨T,hT,hm⟩
    exact ⟨e,mem_union_right _ he,hs⟩
  obtain ⟨e,he,hec⟩ := not_disjoint_iff.mp hm
  exact ⟨e,mem_union_left _ hec,(mem_triangleEdges.mp he).2⟩

#print axioms stageTheorem
end TuzaJoint
