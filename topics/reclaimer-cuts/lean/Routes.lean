import YardClaim
import Mathlib.Tactic.Linarith

noncomputable section
namespace Yard
open Job

def left : Route := [⟨199,199,none⟩,⟨200,20,some second⟩,⟨0,200,none⟩]
def right : Route :=
  [⟨189,11,none⟩,⟨198,180,some opposite⟩,⟨200,2,none⟩,
   ⟨200,26,none⟩,⟨199,1,none⟩,⟨190,180,some first⟩,⟨200,10,none⟩,⟨200,9,none⟩]

set_option maxHeartbeats 2000000 in
theorem serve : schedule 419 left right := by
  refine ⟨?_,?_,?_,?_⟩
  · norm_num [trip,left,legal,interval]
  · norm_num [trip,right,legal,interval]
  · intro j
    cases j <;> decide +kernel
  intro t lo hi
  simp only [left,right,position]
  split_ifs <;> linarith

end Yard
end
