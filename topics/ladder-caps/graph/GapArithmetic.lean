import FreeJets
import LiteralMarkedPolynomial

namespace LadderMark

open Polynomial

noncomputable def cappedTransfer (s n : ℕ) : ℝ[X] :=
  Free.poly (n + 1) - X * ∑ k ∈ Finset.Ioc s (3*n + 1), markedC (X : ℝ[X]) n k

def finishCappedJ (a b : ℤ) (s n : ℕ) (u : JetTable) (v : List Jet) : Jet :=
  jscale (b*b*b) (readFreeJ v) - jmulX a b
    (∑ k ∈ Finset.Ioc s (3*n + 1), readMarkedJ a b u k)

def cappedJ (a b : ℤ) (s n : ℕ) : Jet :=
  finishCappedJ a b s n (tableJ a b (3*n + 1) n) (freeTableJ a b n)

theorem cappedJet_rep (a b : ℤ) (hb : b ≠ 0) (s n : ℕ) :
    JetRep a b ((b : ℝ) * jetScale b (n+2)) (cappedJ a b s n) (cappedTransfer s n) := by
  rw [cappedJ, finishCappedJ, cappedTransfer]
  apply jetRep_sub
  · simpa [show n + 2 = (n + 1) + 1 by omega, jetScale, pow_two, mul_assoc] using
      jetRep_scale (c := b*b*b) (readFreeJ_rep a b hb n)
  · apply jetRep_mulX hb
    apply jetRep_finset_sum
    intro k hk
    exact readMarkedJ_rep a b hb _ n (Finset.mem_Ioc.mp hk).2

theorem cappedTransfer_laguerre_of_check (a b : ℤ) (hb : b ≠ 0) (s n : ℕ)
    (h : jlaguerre (cappedJ a b s n) < 0) :
    ((cappedTransfer s n).derivative.eval (point a b))^2 -
      (cappedTransfer s n).eval (point a b) *
        (cappedTransfer s n).derivative.derivative.eval (point a b) < 0 :=
  negative_of_jetRep (cappedJet_rep a b hb s n) h

theorem cappedTransfer_eq_poly (s n : ℕ) (h : 3*n + 1 < 2*(s+1))
    (hmark : ∀ k ∈ Finset.Ioc s (3*n + 1),
      (markedU (X : ℝ[X]) n).coeff k =
        Six.markedAtSizeValue (X : ℝ[X]) (Six.grid (n+1)) k) :
    cappedTransfer s n = Six.poly s (n + 1) := by
  have h' : (Six.grid (n+1)).card < 2*(s+1) := by rwa [Six.grid_card_succ]
  rw [Six.poly_eq_free_sub_marked_tail s (n + 1) h', Six.grid_card_succ, cappedTransfer]
  congr 2
  apply Finset.sum_congr rfl
  intro k hk
  rw [← coeff_markedU, hmark k hk]

end LadderMark
