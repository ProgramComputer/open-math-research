prelude
import Init.Omega
import Init.Data.Int.Basic
import Init.Data.List.Lemmas
import Init.Data.Nat.Bitwise.Lemmas
namespace LadderMark
abbrev Jet := Int × Int × Int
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


namespace Checked
def enc : Int → Nat
  | .ofNat n => 2*n
  | .negSucc n => 2*n+1

private theorem signed_inv (z : Int) : readSignedField (enc z) = z := by
  cases z with
  | ofNat n =>
    simp only [enc, readSignedField, Nat.shiftRight_eq_div_pow]
    rw [if_pos (by omega : 2*n%2=0)]
    congr 1
    omega
  | negSucc n =>
    simp only [enc, readSignedField, Nat.shiftRight_eq_div_pow]
    rw [if_neg (by omega : ¬(2*n+1)%2=0)]
    congr 1
    omega

def push (w d acc : Nat) := (acc <<< w) + d

private theorem takeField (w d acc : Nat) (h : d < 2^w) :
    (push w d acc &&& ((1 <<< w)-1)) = d := by
  simp only [push, Nat.shiftLeft_eq, Nat.one_mul]
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]

private theorem dropField (w d acc : Nat) (h : d < 2^w) : push w d acc >>> w = acc := by
  simp only [push, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos w), Nat.div_eq_of_lt h,
    Nat.zero_add]

def encRow (w : Nat) : List Jet → Nat
  | [] => 0
  | (a,b,c)::xs => push w (enc a) (push w (enc b) (push w (enc c) (encRow w xs)))

def fits (w : Nat) (j : Jet) :=
  enc j.1 < 2^w ∧ enc j.2.1 < 2^w ∧ enc j.2.2 < 2^w

theorem generic_roundtrip (w : Nat) (xs suffix : List Jet)
    (h : ∀ j ∈ xs, fits w j) :
    readJetBlock w xs.length (encRow w xs) suffix = xs ++ suffix := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a,b,c⟩ := x
    obtain ⟨ha,hb,hc⟩ := h (a,b,c) (by simp)
    have hxs : ∀ j ∈ xs, fits w j := fun j hj => h j (by simp [hj])
    simp only [readJetBlock, List.length_cons, encRow, readJetFields, List.cons_append]
    rw [show 2*w=w+w by omega,show 3*w=(w+w)+w by omega]
    simp only [Nat.shiftRight_add, dropField _ _ _ ha, dropField _ _ _ hb, dropField _ _ _ hc,
      takeField _ _ _ ha, takeField _ _ _ hb, takeField _ _ _ hc, signed_inv]
    exact congrArg (List.cons (a,b,c)) (ih hxs)

def digitWidth (d : Nat) := d.log2 + 1
def cellWidth (j : Jet) :=
  max (max (digitWidth (enc j.1)) (digitWidth (enc j.2.1))) (digitWidth (enc j.2.2))
def blockWidth : List Jet → Nat
  | [] => 1
  | j :: js => max (cellWidth j) (blockWidth js)

private theorem width_bound (xs : List Jet) (j : Jet) (h : j ∈ xs) :
    cellWidth j ≤ blockWidth xs := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    cases List.mem_cons.mp h with
    | inl same => subst j; exact Nat.le_max_left _ _
    | inr rest => exact Nat.le_trans (ih rest) (Nat.le_max_right _ _)

private theorem digit_fits (d w : Nat) (h : digitWidth d ≤ w) : d < 2^w := by
  by_cases hz : d = 0
  · subst d; exact Nat.two_pow_pos _
  · apply (Nat.log2_lt hz).mp
    unfold digitWidth at h
    omega

theorem chosen_width_roundtrip (xs suffix : List Jet) :
    readJetBlock (blockWidth xs) xs.length (encRow (blockWidth xs) xs) suffix = xs ++ suffix := by
  apply generic_roundtrip
  intro j hj
  have hw := width_bound xs j hj
  unfold cellWidth at hw
  exact ⟨digit_fits _ _ (by omega), digit_fits _ _ (by omega), digit_fits _ _ (by omega)⟩

#print axioms chosen_width_roundtrip

def decodeBlocks (blocks : List (List Jet)) (suffix : List Jet) : List Jet :=
  blocks.foldr (fun xs tail =>
    readJetBlock (blockWidth xs) xs.length (encRow (blockWidth xs) xs) tail) suffix

theorem blocks_roundtrip (blocks : List (List Jet)) (suffix : List Jet) :
    decodeBlocks blocks suffix = blocks.flatten ++ suffix := by
  induction blocks with
  | nil => rfl
  | cons xs xss ih =>
    change readJetBlock (blockWidth xs) xs.length (encRow (blockWidth xs) xs)
      (decodeBlocks xss suffix) = (xs ++ xss.flatten) ++ suffix
    rw [chosen_width_roundtrip, ih, List.append_assoc]
#print axioms blocks_roundtrip

#print axioms generic_roundtrip
end Checked
end LadderMark
