import PhysicalCompanionSigns

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real Finset LongCycleBounds.Band

def tripleMomentCost (T V W : ℝ) : ℝ :=
  min ((2*(1/2+T+V+T*V)+W)^2/8) (1/8+(1+T)*(1+V)*(1+W)-1)

/-- The principal phases of two companions add to the projected residual
phase. The competing product bounds both apply to the same original moments. -/
theorem physical_triple_loss {n k i j : ℕ} (hn : 251 ≤ n) (h4 : n ≤ 4*k)
    (hi : k ≤ i) (hj : k ≤ j) (hij : i+j ≤ n) (hr : k ≤ n-i-j)
    {θ : ℝ} (hS : 0 < sin θ) (hC : 0 ≤ cos θ) (ha : 6/5 ≤ (n:ℝ)*sin θ^2) :
    let α := (n:ℝ)*θ
    let r := π/sin θ
    let M := scaledMoment r (-exp (-(r*cos θ)))
    let d := twoCycleContrast (sin (α+θ)/sin θ) (sin α/sin θ) M
    (-(tripleMomentCost (cycleTableBudget n i false) (cycleTableBudget n j false)
      (cycleTableBudget n (n-i-j) true))) ≤ M i*M j*d (n-i-j) := by
  let α := (n:ℝ)*θ
  have x := (three_cycle_physical (m:=i) hn (by omega) hS hC ha α).1
  have y := (three_cycle_physical (m:=j) hn (by omega) hS hC ha α).1
  have z := (three_cycle_physical (m:=n-i-j) hn (by omega) hS hC ha α).2
  have identity : α-((n-i-j:ℕ):ℝ)*θ = (i:ℝ)*θ+(j:ℝ)*θ := by
    rw [Nat.cast_sub (by omega : j ≤ n-i),Nat.cast_sub (by omega : i ≤ n)]
    dsimp only [α]
    ring
  rw [identity] at z
  exact three_companion_loss x y z

/-- The single new companion pays the improved signed price at the actual
successor boundary, including the equal-length case. -/
theorem physical_single_boundary {n k : ℕ} (hn : 251 ≤ n) (h4 : n ≤ 4*k)
    (h2 : 2*k ≤ n+1) (hkn : k ≤ n+1) {θ : ℝ}
    (hS : 0 < sin θ) (hC : 0 ≤ cos θ) (ha : 6/5 ≤ (n:ℝ)*sin θ^2) :
    let α := (n:ℝ)*θ
    let r := π/sin θ
    let M := scaledMoment r (-exp (-(r*cos θ)))
    sin α*M k*M (n+1-k) ≤ (1+(cycleTableBudget n k false:ℝ))*(1+(cycleTableBudget n (n+1-k) false:ℝ))-1/4 := by
  let α := (n:ℝ)*θ
  have x := (three_cycle_physical (m:=k) hn h4 hS hC ha α).1
  have y := (three_cycle_physical (m:=n+1-k) hn (by omega) hS hC ha α).1
  apply two_companion_successor_price (θ:=θ) _ hS.le x y
  rw [Nat.cast_sub hkn,Nat.cast_add,Nat.cast_one]
  ring

#print axioms physical_triple_loss
#print axioms physical_single_boundary
end OpenMathResearch.LongCycleExcedances
