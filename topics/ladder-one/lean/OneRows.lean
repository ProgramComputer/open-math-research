import SixTransfer
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
namespace OneLadder
open Polynomial
noncomputable section
abbrev P := Six.poly 1

private theorem advance (f : Six.State → ℝ[X]) :
    Six.bridge 1 (Six.transfer 1 (Six.transfer 1 (Six.transfer 1 f))) (.split 0 0) =
    (1 + 2 * X) * Six.bridge 1 (Six.transfer 1 (Six.transfer 1 f)) (.split 0 0)
      + X * Six.bridge 1 (Six.transfer 1 f) (.split 0 0)
      - X^3 * Six.bridge 1 f (.split 0 0) := by
  simp [Six.transfer, Six.move, Six.bridge, Six.accept, Six.State.cap,
    Six.State.slide, Six.State.link, Six.State.flip]
  ring

theorem p0 : P 0 = 1 := by rw [P, Six.poly_output]; rfl
theorem p1 : P 1 = 1+X := by
  rw [P, Six.poly_output]
  simp [Six.output, Six.future, Six.bridge, Six.accept, Six.State.link, Six.State.cap, Six.State.finish]
theorem p2 : P 2 = 1+4*X+2*X^2 := by
  rw [P, Six.poly_output]
  simp [Six.output, Six.future, Six.transfer, Six.move, Six.bridge, Six.accept, Six.State.cap,
    Six.State.slide, Six.State.link, Six.State.flip, Six.State.finish]
  ring

theorem recP (n : ℕ) : P (n+3) = (1+2*X)*P (n+2)+X*P (n+1)-X^3*P n := by
  cases n with
  | zero =>
    simp only [P, Six.poly_output]
    norm_num [Six.output, Six.future, Six.transfer, Six.move, Six.bridge, Six.accept, Six.State.cap,
      Six.State.slide, Six.State.link, Six.State.flip, Six.State.finish]
    ring
  | succ n =>
    simp only [P, Six.poly_output]
    exact advance (Six.future 1 n)

end
end OneLadder
