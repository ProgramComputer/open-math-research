import Bend
import InitialAux
import BlockPath
import BlockRange
import Family

noncomputable section
namespace CellAverage

theorem via_spatial : SpatialTest := by
  intro k hn he
  let n := k / 2
  have hp : 0 < n := by unfold n; omega
  obtain ⟨rate,moves,Q,qstart,good,continuous⟩ := via_block_path n hp
  have auxOK (u : ℝ) (lo : 0 < u) (hi : u ≤ 1) :
      Degree (n+1) (second n u) ∧
      ∀ f : Poly, Degree (n-1) f → residual u (blockRate n u) (product (second n u) f) = 0 :=
    auxiliary n u (blockRate n u) (bend n ((1+u)*blockRate n u) ((1-u)*blockRate n u))
      hn (block_range hp lo hi)
  apply via_family k
  refine ⟨{
    q := Q
    b := second n
    a := blockRate n
    positive := hp
    nonnegative := fun u lo hi => (good u lo hi).1.le
    degreeQ := fun u lo hi => (good u lo hi).2.1.degree
    degreeB := fun u lo hi => (auxOK u lo hi).1
    corner := fun u lo hi => (good u lo hi).2.2.1
    annQ := fun u lo hi => (good u lo hi).2.1.annQ
    annB := fun u lo hi => (auxOK u lo hi).2
    coefQ := continuous
    rate := moves
    coefB := ?_
    initial := ?_
    exclude := fun u lo hi => he u lo hi _ (good u lo hi.le).2.1 (good u lo hi.le).2.2.1
  }⟩
  · intro w u lo hi v range hv
    have hx := ((Near.const 1).add hv).mul (moves u lo hi v range hv)
    have hy := ((Near.const 1).sub hv).mul (moves u lo hi v range hv)
    have h := block_range hp lo hi
    exact near_aux hx hy (near_bend hn hx hy h) h w
  · obtain ⟨_,f,eq,df,top⟩ := via_block_end n hp _ (good 1 zero_lt_one le_rfl).2.1
    have e : (1+1)*blockRate n 1 * capacity n = 1 := by linarith only [rate]
    obtain ⟨v,ev,dv⟩ := initial_aux e (eq.symm.trans qstart)
    refine ⟨f,legendre (n+1),v,eq,?_,df,top,leg_degree _,legendre_ne _,leg_orth _,dv⟩
    have eb : bend n ((1+1)*blockRate n 1) 0 = 0 := by simp [bend,e]
    simpa only [second,sub_self,zero_mul,eb] using ev

#print axioms via_spatial
#print axioms scaled_test
#print axioms legendre_tilted
#print axioms auxiliary
#print axioms via_block_path
#print axioms via_product_pos
end CellAverage
