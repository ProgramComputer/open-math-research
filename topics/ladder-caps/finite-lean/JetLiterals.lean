import DeficiencyFast
import Lean.Elab.Term

namespace LadderMark

/-- A sign bit and an absolute-value field, using the constructors of Int. -/
private def readSignedField (n : Nat) : Int :=
  if n % 2 = 0 then .ofNat (n >>> 1) else .negSucc (n >>> 1)

private def readJetFields (width mask : Nat) : Nat → Nat → List Jet → List Jet
  | 0, _, tail => tail
  | n+1, data, tail =>
    let a := readSignedField (data &&& mask)
    let b := readSignedField ((data >>> width) &&& mask)
    let c := readSignedField ((data >>> (2 * width)) &&& mask)
    (a, b, c) :: readJetFields width mask n (data >>> (3 * width)) tail

/-- Decode a short list of jets from an exact natural-number literal. -/
def readJetBlock (width count data : Nat) (tail : List Jet) : List Jet :=
  readJetFields width ((1 <<< width) - 1) count data tail

open Lean Elab Term

private def integerField (s : String) : TermElabM Nat := do
  let some value := s.toInt? | throwError "Invalid integer literal {s}"
  return match value with
    | .ofNat n => 2 * n
    | .negSucc n => 2 * n + 1

private def listExpr (elem : Expr) (data : List Expr) : Expr :=
  data.foldr (fun item rest => mkApp3 (Lean.mkConst ``List.cons [Level.zero]) elem item rest)
    (mkApp (Lean.mkConst ``List.nil [Level.zero]) elem)

private def jetRowExpr (row : String) : TermElabM Expr := do
  let mut tail := mkApp (Lean.mkConst ``List.nil [Level.zero]) (Lean.mkConst ``Jet)
  if row.isEmpty then return tail
  let cells := (row.splitOn ";").toArray
  let blockSize := 12
  for group in (List.range ((cells.size + blockSize - 1) / blockSize)).reverse do
    let first := group * blockSize
    let last := min cells.size (first + blockSize)
    let mut fields : Array Nat := #[]
    let mut width := 1
    for i in [first:last] do
      let [a,b,c] := cells[i]!.splitOn "," | throwError "Invalid jet {cells[i]!}"
      for text in [a,b,c] do
        let field ← integerField text
        fields := fields.push field
        width := max width (field.log2 + 1)
    let data := fields.foldr (fun field acc => (acc <<< width) + field) 0
    tail := mkApp4 (Lean.mkConst ``readJetBlock) (mkNatLit width) (mkNatLit (last-first))
      (mkNatLit data) tail
  return tail

elab "jetRow%" s:str : term => jetRowExpr s.getString

elab "jetTable%" s:str : term => do
  let rows ← (s.getString.splitOn "|").mapM jetRowExpr
  return listExpr (mkApp (Lean.mkConst ``List [Level.zero]) (Lean.mkConst ``Jet)) rows

end LadderMark
