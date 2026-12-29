import Decision

namespace Inventory

theorem difference : drops := by
  obtain ⟨_,⟨h₂,e₂⟩,_,⟨h₃,e₃⟩,⟨h₅,e₅⟩,⟨h₆,e₆⟩⟩ := witnesses
  refine ⟨2+624775/15625,5+508150/15625,3+553900/15625,6+428275/15625,
    ⟨middle,h₂,rfl,by rw [e₂],?_⟩,
    ⟨waitFive,h₅,rfl,by rw [e₅],?_⟩,
    ⟨waitThree,h₃,rfl,by rw [e₃],?_⟩,
    ⟨waitSix,h₆,rfl,by rw [e₆],?_⟩,by norm_num,by norm_num,by norm_num⟩
  · exact fun p h z => add_le_add_right (noneCost p h z).2.1 _
  · exact fun p h z => add_le_add_right (noneCost p h z).2.2.2.1 _
  · exact fun p h z => add_le_add_right (noneCost p h z).2.2.1 _
  · exact fun p h z => add_le_add_right (noneCost p h z).2.2.2.2 _

theorem resolution : Claim := by
  obtain ⟨a,b,c⟩ := minima
  obtain ⟨⟨_,u⟩,⟨_,v⟩,⟨_,w⟩,_⟩ := witnesses
  refine ⟨optimum 3,intervals,⟨first,a,rfl,u⟩,forced.1,forced.2,
    ⟨middle,b,rfl,v⟩,fun p h z => (paidCost p h z).2.1,
    ⟨third,c,rfl,w⟩,fun p h z => (noneCost p h z).2.2.1,difference,?_⟩
  intro h
  have g : orders 3 := ⟨third,c,by rw [forced.2 _ c]; norm_num⟩
  obtain ⟨p,hp,e⟩ := h 3 2 (by norm_num) g
  rw [(intervals 2 p hp).2 (by norm_num [band])] at e
  exact lt_irrefl _ e

#print axioms resolution
end Inventory
