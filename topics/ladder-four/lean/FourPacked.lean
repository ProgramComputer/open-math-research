import Radix
import FourData
namespace Four.Packed
open Ladder
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

def hom (u v : Code) : ℕ → Co → Code
  | _, [] => C 0
  | 0, a::_ => C a
  | n+1, a::p => C a * v^(n+1) + u * hom u v n p

def sumC : (n : ℕ) → (Fin n → Code) → Code
 | 0, _ => C 0
 | n+1, f => sumC n (fun i => f i.castSucc) + f (Fin.last n)

def history (u v : Code) : ℕ → ℕ → Code
  | 0, i => if h : i < 15 then hom u v (14-i) (initial ⟨14-i,by omega⟩) else C 0
  | n+1, i => if i = 0 then sumC 15 (fun j =>
        hom u v (j.val+1) (lagCoeffs j) * history u v n j.val)
      else history u v n (i-1)

def row (u v : Code) (n : ℕ) : Code :=
  if h : n < 15 then hom u v n (initial ⟨n,h⟩)
  else history u v (n-14) 0

def det (u v : Code) (n : ℕ) : Code :=
  row u v (n+1) ^ (2:ℕ) - row u v n * row u v (n+2)

end Four.Packed
