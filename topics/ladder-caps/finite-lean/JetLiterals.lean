import DeficiencyFast
import Lean.Elab.Term

namespace LadderMark

open Lean Elab Term

private def integerExpr (s : String) : TermElabM Expr := do
  let some z := s.toInt? | throwError "Invalid integer literal {s}"
  match z with
  | .ofNat n => pure <| mkApp (Lean.mkConst ``Int.ofNat) (mkNatLit n)
  | .negSucc n => pure <| mkApp (Lean.mkConst ``Int.negSucc) (mkNatLit n)

private def jetExpr (cell : String) : TermElabM Expr := do
  let [x, y, z] := (cell.splitOn ",") | throwError "Invalid jet {cell}"
  let int := Lean.mkConst ``Int
  let prod := Lean.mkConst ``Prod [Level.zero, Level.zero]
  let pair := Lean.mkConst ``Prod.mk [Level.zero, Level.zero]
  let tail := mkApp4 pair int int (← integerExpr y) (← integerExpr z)
  return mkApp4 pair int (mkApp2 prod int int) (← integerExpr x) tail

private def listExpr (elem : Expr) (data : List Expr) : Expr :=
  data.foldr (fun item rest => mkApp3 (Lean.mkConst ``List.cons [Level.zero]) elem item rest)
    (mkApp (Lean.mkConst ``List.nil [Level.zero]) elem)

private def jetRowExpr (row : String) : TermElabM Expr := do
  let elems ← if row.isEmpty then pure [] else (row.splitOn ";").mapM jetExpr
  return listExpr (Lean.mkConst ``Jet) elems

elab "jetRow%" s:str : term => jetRowExpr s.getString

elab "jetTable%" s:str : term => do
  let rows ← (s.getString.splitOn "|").mapM jetRowExpr
  return listExpr (mkApp (Lean.mkConst ``List [Level.zero]) (Lean.mkConst ``Jet)) rows

end LadderMark
