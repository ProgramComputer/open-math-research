"""Apply name and tactic compatibility edits to a pinned, private build copy."""
from pathlib import Path
import hashlib
import sys
target = Path(sys.argv[1])
compose=[
('ChargeGeometry','import Mathlib.Tactic\n', 'import Aesop\n'),
# Expose these existing lemmas for reuse, with their proofs unchanged.
('Intermediate','private theorem retained_card ', 'theorem retained_card '),
('Intermediate','private theorem opposite_edges ', 'theorem opposite_edges '),
('ResidualRepair','private theorem nonlink_repair ', 'theorem nonlink_repair '),
('*','card_insert_of_not_mem','card_insert_of_notMem'),
('*','exists_mem_not_mem_of_card_lt_card','exists_mem_notMem_of_card_lt_card'),
('*','erase_eq_of_not_mem','erase_eq_of_notMem'),
('*','not_mem_erase','notMem_erase'),
('*','not_mem_empty','notMem_empty'),
('Graph','G.loopless _','G.loopless.irrefl _'),
('PortCoupling','  apply Relation.ReflTransGen.symmetric\n  rintro e f ⟨hne, v, he, hf⟩\n  exact ⟨hne.symm, v, hf, he⟩',"""  letI : Std.Symm G.Adj := ⟨by
    rintro e f ⟨hne,v,he,hf⟩
    exact ⟨hne.symm,v,hf,he⟩⟩
  exact fun _ _ h => (Relation.ReflTransGen.stdSymm (r := G.Adj)).symm _ _ h"""),
('*','card_sdiff ', 'card_sdiff_of_subset '),
('Selection','  dsimp only at h\n',''),
('Chains','Finsupp.finset_sum_apply','Finsupp.finsetSum_apply'),
('Encoding','simpa only [List.length_map] using List.toFinset_card_le','simpa only [evalL,List.length_map] using List.toFinset_card_le'),
('Encoding','fun _ he => List.disjoint_left.mp hdis he','fun a he ha => hdis a he a ha rfl'),
('PageMixedContact','simpa [edges_union,Finset.disjoint_union_left]', 'simpa only [edges_union,edges_singleton,Finset.disjoint_union_left]'),
('PageMixedContact','simpa [I,edges_union,Finset.disjoint_union_right]', 'simpa only [I,edges_union,edges_singleton,Finset.disjoint_union_right,and_assoc]'),
('Contacts','simp [eval_side,hx,hz] at he','simp only [evalL_append,evalL_cons,evalL_nil,eval_side,hx,hz,Finset.mem_union,Finset.mem_singleton] at he'),
('Coupling','cases s p <;> cases A.side r p <;> simp','cases h₁ : s p <;> cases h₂ : A.side r p <;> simp [h₁,h₂]'),
('*','filter_card_add_filter_neg_card_eq_card _','card_filter_add_card_filter_not _'),
('*','(Finset.univ : Finset R).toSet.PairwiseDisjoint','(↑(Finset.univ : Finset R) : Set R).PairwiseDisjoint'),
('*','(Finset.univ : Finset ↥O).toSet.PairwiseDisjoint','(↑(Finset.univ : Finset ↥O) : Set ↥O).PairwiseDisjoint'),
('Contacts','simp only [evalL_append,evalL_cons,evalL_nil,eval_side,hx,hz,Finset.mem_union,Finset.mem_singleton] at he','rw [evalL_append, Finset.mem_union,evalL_cons,evalL_nil,eval_side,hx,hz] at he'),
('Contacts','exact he.elim (h.graph _) (fun he => he.symm ▸ hed)','exact he.elim (h.graph _) (fun hmem => (Finset.mem_singleton.mp hmem).symm ▸ hed)'),
('RootOccupancy','simp only [Finset.mem_filter, F.total_eq,OneBlue]\n  rfl','rw [Finset.mem_filter,Finset.mem_filter,F.total_eq]\n  rfl'),
('RootOccupancy','simp only [Finset.mem_filter, F.total_eq,ThreeBlue]','rw [Finset.mem_filter,Finset.mem_filter,F.total_eq]\n  rfl'),
('Budget', 'simpa only [evalL_cons,evalL_nil] using ', 'simpa only [evalL_cons,evalL_nil] using! '),
('Budget', 'simpa only [evalL_cons,evalL_nil] using\n', 'simpa only [evalL_cons,evalL_nil] using!\n'),
('Lift','List.idxOf_getElem','List.Nodup.idxOf_getElem'),
]
for f in target.rglob('*.lean'):
    src=f.read_text()
    txt=src
    for file,old,new in compose:
        if file in ('*',f.stem):txt=txt.replace(old,new)
    if txt!=src:f.write_text(txt)

# Fail closed if the transformed dependency differs from the audited tree.
digest = hashlib.sha256()
for f in sorted(target.rglob("*.lean")):
    digest.update(f.relative_to(target).as_posix().encode()+b"\0")
    digest.update(hashlib.sha256(f.read_bytes()).digest())
print("Dependency source digest", digest.hexdigest())
if digest.hexdigest() != "f6b47de4faa84aa7f5b82c831c3e0f4a88b612f724aedf94da13e5cff76d3c77":
    sys.exit("Unexpected dependency sources")
