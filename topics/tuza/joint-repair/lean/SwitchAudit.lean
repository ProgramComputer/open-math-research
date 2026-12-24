import SwitchStatement
import TuzaSwitchCover

namespace TuzaUniform.Specification

theorem switch_matches : switchStatement := by
  classical
  intro V I _ _ G O A P B ref h F he
  obtain ⟨L, valid, size, hit⟩ := Bridge.switch_cover h F he
  refine ⟨L, valid, size, ?_⟩
  intro q hp hb keep W hw
  have hkeep : q ∉ Tuza.Boundary.links G O A P \ Tuza.privateLinks G O A (A ∪ P) := by
    intro hn
    obtain ⟨hl, hpr⟩ := Finset.mem_sdiff.mp hn
    exact keep.elim (fun h' => h' hl) (fun h' => hpr h')
  obtain ⟨e, he, hl⟩ := Finset.not_disjoint_iff.mp (hit q (Finset.mem_filter.mpr ⟨hp,hb⟩) hkeep W hw)
  exact ⟨e,hl,he⟩

end TuzaUniform.Specification

#check TuzaUniform.Bridge.switch_cover
#print axioms TuzaUniform.Bridge.switch_cover
#print axioms TuzaUniform.Specification.switch_matches
#print axioms TuzaUniform.Bridge.candidate
#print axioms TuzaUniform.Bridge.Page.system
#print axioms TuzaUniform.Bridge.Page.faceInputs
#print axioms TuzaUniform.Bridge.Page.balance
#print axioms TuzaUniform.Bridge.Page.optimal_after
#print axioms TuzaUniform.Bridge.block_faces
