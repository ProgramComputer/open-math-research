import ESupport
import EDeriv

/-! The path is fixed. Only the number of uncharged vehicles changes. -/
noncomputable section
namespace EV

def network : Grid :=
  ⟨238^2, ⟨216^2,192^2,192^2⟩, ⟨238^2,238^2,238^2⟩, ⟨4000,4000,4000⟩,
   ⟨2000,2000,2000⟩, 10⟩

def before : Three := ⟨24,1560,484⟩
def after : Three := ⟨147,1764,507⟩
def old : Three := ⟨9,9/4,144/121⟩
def new : Three := ⟨144/49,16/9,256/169⟩

def profile (b : ℝ) : W := ⟨216^2,b^2,192^2,238*216,216*b,b*192⟩

theorem grid_valid : Valid network := by
  refine ⟨?_,?_,?_,?_,?_,⟨?_,?_,?_,⟨2000,?_⟩,⟨2000,?_⟩,⟨2000,?_⟩⟩,?_⟩ <;>
    norm_num [network]

theorem old_pop : Population network before := by
  refine ⟨⟨?_,?_,?_,⟨24,?_⟩,⟨1560,?_⟩,⟨484,?_⟩⟩,?_,?_,?_⟩ <;>
    norm_num [network, before]

theorem new_pop : Population network after := by
  refine ⟨⟨?_,?_,?_,⟨147,?_⟩,⟨1764,?_⟩,⟨507,?_⟩⟩,?_,?_,?_⟩ <;>
    norm_num [network, after]

theorem feasible_old : Feasible network before old (profile 195) ∧
    RankOne network (profile 195) := by
  norm_num [Feasible, network, before, old, profile, Balance, loss, PSD, RankOne]

theorem feasible_new : Feasible network after new (profile 196) ∧
    RankOne network (profile 196) := by
  norm_num [Feasible, network, after, new, profile, Balance, loss, PSD, RankOne]

theorem old_optimal : Optimal network utility before old (profile 195) := by
  apply certify (k := ⟨16,32,44⟩) feasible_old.1 feasible_old.2
  · norm_num [Prices, before, old]
  intro q v hf
  obtain ⟨_,_,_,⟨h1,_⟩,_,⟨h3,_⟩,bal,u,d,e,f,h,i,j⟩ := hf
  have t1 := edge u d h 238 216
  have t2 := edge d e i 216 195
  have t3 := edge e f j 195 192
  obtain ⟨a1,a2,a3⟩ := buses bal
  unfold bill
  rw [a1,a2,a3]
  norm_num [network, before, old] at t1 t2 t3 h1 h3 ⊢
  linarith only [t1,t2,t3,h1,h3]

theorem new_optimal : Optimal network utility after new (profile 196) := by
  apply certify (k := ⟨28,36,39⟩) feasible_new.1 feasible_new.2
  · norm_num [Prices, after, new]
  intro q v hf
  obtain ⟨_,_,_,⟨h1,_⟩,_,⟨h3,_⟩,bal,u,d,e,f,h,i,j⟩ := hf
  have t1 := edge u d h 238 216
  have t2 := edge d e i 216 196
  have t3 := edge e f j 196 192
  obtain ⟨a1,a2,a3⟩ := buses bal
  unfold bill
  rw [a1,a2,a3]
  norm_num [network, after, new] at t1 t2 t3 h1 h3 ⊢
  linarith only [t1,t2,t3,h1,h3]

theorem resolution : Counterexample := by
  refine ⟨network, utility, before, after, old, new, profile 195, profile 196,
    grid_valid, admissible, old_pop, new_pop, ?_, old_optimal, new_optimal,
    Or.inr (Or.inr ?_)⟩
  · norm_num [before, after]
  · norm_num [old, new]

#print axioms EV.resolution

end EV
