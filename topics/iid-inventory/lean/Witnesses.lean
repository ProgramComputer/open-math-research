import Endpoints

namespace Inventory
open Plan
noncomputable section

def policy (q r s : ℝ) : Plan 3 :=
  let f := fun q => order q done done
  order q (order r (f s) (f 3)) (order 3 (f 3) (f 3))

def first := policy 3 0 2
def middle := policy 0 2 2
def third := policy 3 0 0
def waitThree := policy 0 3 0
def waitFive := policy 0 0 1
def waitSix := policy 0 0 0

set_option maxHeartbeats 2000000 in
theorem witnesses :
    (legal first ∧ cost 1 first = 641025/15625) ∧
    (legal middle ∧ cost 2 middle = 624775/15625) ∧
    (legal third ∧ cost 3 third = 553275/15625) ∧
    (legal waitThree ∧ cost 3 waitThree = 553900/15625) ∧
    (legal waitFive ∧ cost 5 waitFive = 508150/15625) ∧
    (legal waitSix ∧ cost 6 waitSix = 428275/15625) := by
  norm_num [legal,cost,purchase,penalty,policy,first,middle,third,waitThree,
    waitFive,waitSix,max_def]

theorem noneCost (p : Plan 3) (h : legal p) (z : root p = 0) :
    926650/15625 ≤ cost 1 p ∧ 624775/15625 ≤ cost 2 p ∧
    553900/15625 ≤ cost 3 p ∧ 508150/15625 ≤ cost 5 p ∧ 428275/15625 ≤ cost 6 p := by
  obtain ⟨e₁,e₂,e₃,_,e₅,e₆⟩ := endpoints
  have a := zeroBound 1 p h z
  have b := zeroBound 2 p h z
  have c := zeroBound 3 p h z
  have d := zeroBound 5 p h z
  have e := zeroBound 6 p h z
  norm_num only [e₁,e₂,e₃,e₅,e₆,Int.cast_ofNat,Int.cast_one] at a b c d e
  exact ⟨by linarith only [a],by linarith only [b],by linarith only [c],
    by linarith only [d],by linarith only [e]⟩

theorem paidCost (p : Plan 3) (h : legal p) (z : 0 < root p) :
    641025 + (3-root p) ≤ 15625 * cost 1 p ∧ 625400/15625 ≤ cost 2 p ∧
    553275 + (3-root p) ≤ 15625 * cost 3 p := by
  obtain ⟨e₁,e₂,e₃,e₄,e₅,e₆⟩ := endpoints
  have aux (k : ℤ) (l : 0 ≤ k) (u : k ≤ 3) :
      641025 + 1*(3-(k:ℝ)) ≤ 15625*(5-((1:ℤ):ℝ)) + G 2 (1+k) ∧
      625400 + 0*(3-(k:ℝ)) ≤ 15625*(5-((2:ℤ):ℝ)) + G 2 (2+k) ∧
      553275 + 1*(3-(k:ℝ)) ≤ 15625*(5-((3:ℤ):ℝ)) + G 2 (3+k) := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;>
      norm_num [e₁,e₂,e₃,e₄,e₅,e₆]
  have x := positiveBound 1 641025 1 (fun k l u => (aux k l u).1) p h z
  have y := positiveBound 2 625400 0 (fun k l u => (aux k l u).2.1) p h z
  have t := positiveBound 3 553275 1 (fun k l u => (aux k l u).2.2) p h z
  norm_num only [Int.cast_one,Int.cast_ofNat] at x y t
  exact ⟨by linarith only [x],by linarith only [y],by linarith only [t]⟩

end
end Inventory
