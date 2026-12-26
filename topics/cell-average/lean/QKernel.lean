import QPair
import QValue
import QReproduce
import BlockRange
import BlockPath

/-!
The optimizer and cd times the kernel have equal moments against
every monomial through degree n for the strict product form.
Evaluating the resulting polynomial identity at the corner gives
the scalar equation for the rate.
-/
noncomputable section
namespace CellAverage

variable {n : ℕ} {u : ℝ} {q : Poly}

theorem BlockRoot.kernel_eq (hn : 0 < n) (lo : 0 < u) (hi : u < 1)
    (h : BlockRoot n u q) (one : val q 1 1 = 1) :
    let c := (1+u)*blockRate n u
    let d := (1-u)*blockRate n u
    q = (fun w => c*d*qKernel n c d w) := by
  intro c d
  obtain ⟨hc,hd⟩ := block_strict n lo hi
  have r := block_range hn lo hi.le
  have s : KernelRange n d c := by
    refine ⟨fun j hj => r.2 j hj.le,?_⟩
    intro j hj
    rcases hj.eq_or_lt with rfl|lt
    · exact hc
    exact r.1 j lt
  have e : (fun w => q w - c*d*qKernel n c d w) = (0 : Poly) := by
    apply tilted_zero_row hn hc hd (h.degree.minus ((qKernel_degree n c d).constMul (c*d)))
    intro i j ij
    exact sub_eq_zero.mpr ((h.tilted_moment one ij).trans
      (congrArg (c*d*·) (qKernel_reproduces s hd ij).symm))
  funext w
  exact sub_eq_zero.mp (congrFun e w)

theorem via_q_kernel : QKernelTest := by
  intro n hn u lo hi c d
  obtain ⟨_,_,Q,_,good,_⟩ := via_block_path n hn
  obtain ⟨_,hq,one,_⟩ := good u lo hi.le
  have e : c*d*val (qKernel n c d) 1 1 = 1 := by
    rw [hq.kernel_eq hn lo hi one] at one
    exact one
  exact ⟨by rw [← qKernel_one,e],e,fun _ h a => h.kernel_eq hn lo hi a⟩

#print axioms via_q_kernel
end CellAverage
