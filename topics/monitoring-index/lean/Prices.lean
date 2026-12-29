import Comparison

/-! Direct single-step checks at the three rows and their first four predictions.
The two rational gains are deliberately separated by a small strict margin. -/
noncomputable section
namespace Monitor
open Classical
set_option maxHeartbeats 4200000

def A2 : Vec := ⟨4669/5000, 179/10000, 483/10000⟩
lemma moveA2 : advance A = A2 := by
  norm_num [advance,Vec.mk.injEq,A,A2,A,B,C]

def A3 : Vec := ⟨40881/500000, 252967/1000000, 665271/1000000⟩
lemma moveA3 : advance A2 = A3 := by
  norm_num [advance,Vec.mk.injEq,A2,A3,A,B,C]

def A4 : Vec := ⟨43810589/50000000, 3378779/100000000, 9000043/100000000⟩
lemma moveA4 : advance A3 = A4 := by
  norm_num [advance,Vec.mk.injEq,A3,A4,A,B,C]

def A5 : Vec := ⟨677289561/5000000000, 2381529407/10000000000, 6263891471/10000000000⟩
lemma moveA5 : advance A4 = A5 := by
  norm_num [advance,Vec.mk.injEq,A4,A5,A,B,C]

def B2 : Vec := ⟨333/2500, 239/1000, 3139/5000⟩
lemma moveB2 : advance B = B2 := by
  norm_num [advance,Vec.mk.injEq,B,B2,A,B,C]

def B3 : Vec := ⟨207057/250000, 23511/500000, 499/4000⟩
lemma moveB3 : advance B2 = B3 := by
  norm_num [advance,Vec.mk.injEq,B2,B3,A,B,C]

def B4 : Vec := ⟨4504973/25000000, 451619/2000000, 29699579/50000000⟩
lemma moveB4 : advance B3 = B4 := by
  norm_num [advance,Vec.mk.injEq,B3,B4,A,B,C]

def B5 : Vec := ⟨1961070217/2500000000, 295549071/5000000000, 156462099/1000000000⟩
lemma moveB5 : advance B4 = B5 := by
  norm_num [advance,Vec.mk.injEq,B4,B5,A,B,C]

def C2 : Vec := ⟨191/5000, 2649/10000, 6969/10000⟩
lemma moveC2 : advance C = C2 := by
  norm_num [advance,Vec.mk.injEq,C,C2,A,B,C]

def C3 : Vec := ⟨458419/500000, 22581/1000000, 60581/1000000⟩
lemma moveC3 : advance C2 = C3 := by
  norm_num [advance,Vec.mk.injEq,C2,C3,A,B,C]

def C4 : Vec := ⟨4878871/50000000, 24860369/100000000, 65381889/100000000⟩
lemma moveC4 : advance C3 = C4 := by
  norm_num [advance,Vec.mk.injEq,C3,C4,A,B,C]

def C5 : Vec := ⟨4307326539/5000000000, 378561661/10000000000, 1006785261/10000000000⟩
lemma moveC5 : advance C4 = C5 := by
  norm_num [advance,Vec.mk.injEq,C4,C5,A,B,C]


lemma target_eq : focus = C3 := by
  rw [focus,moveC2,moveC3]

def lowPrice : ℝ := 43/200
def lowUpper : ℝ := 3760178552468963637650719/10362352565288960000000000
def lowBias : Vec := ⟨0, 17815592919437580286123/414494102611558400000000, -104489397836850494935707/414494102611558400000000⟩
def lowLower : ℝ := 1814346489/5000000000
def lowShift : Vec := ⟨0, 429815353/10000000000, -503977971/2000000000⟩

def lowRule (b : Vec) : Bool :=
  if b = A ∨ b = A2 ∨ b = A3 ∨ b = C ∨ b = C2 ∨ b = C3 then false else true

lemma lowRegular : Regular lowRule := by
  apply active_regular
  intro b l u
  unfold lowRule
  split
  · rename_i hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [A,A2,A3,C,C2,C3] at l <;> norm_num [A,A2,A3,C,C2,C3] at u
  · rfl

lemma lowAtA : lowRule A = false := by
  norm_num [lowRule,A,A2,A3,C,C2,C3,Vec.mk.injEq]

lemma lowAtA2 : lowRule A2 = false := by
  norm_num [lowRule,A2,A,A3,C,C2,C3,Vec.mk.injEq]

lemma lowAtA3 : lowRule A3 = false := by
  norm_num [lowRule,A3,A,A2,C,C2,C3,Vec.mk.injEq]

lemma lowAtA4 : lowRule A4 = true := by
  norm_num [lowRule,A4,A,A2,A3,C,C2,C3,Vec.mk.injEq]

lemma lowAtB : lowRule B = true := by
  norm_num [lowRule,B,A,A2,A3,C,C2,C3,Vec.mk.injEq]

lemma lowAtC : lowRule C = false := by
  norm_num [lowRule,C,A,A2,A3,C2,C3,Vec.mk.injEq]

lemma lowAtC2 : lowRule C2 = false := by
  norm_num [lowRule,C2,A,A2,A3,C,C3,Vec.mk.injEq]

lemma lowAtC3 : lowRule C3 = false := by
  norm_num [lowRule,C3,A,A2,A3,C,C2,Vec.mk.injEq]

lemma lowAtC4 : lowRule C4 = true := by
  norm_num [lowRule,C4,A,A2,A3,C,C2,C3,Vec.mk.injEq]

lemma lowReady (b : Vec) : ready lowRule 3 b := by
  by_cases hx : b = A ∨ b = A2 ∨ b = A3 ∨ b = C ∨ b = C2 ∨ b = C3
  · rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [ready,moveA2,moveA3,moveA4,lowAtA4]
    · simp [ready,moveA3,moveA4,lowAtA4]
    · simp [ready,moveA4,lowAtA4]
    · simp [ready,moveC2,moveC3,moveC4,lowAtC4]
    · simp [ready,moveC3,moveC4,lowAtC4]
    · simp [ready,moveC4,lowAtC4]
  · exact Or.inl (by unfold lowRule; rw [ite_eq_right hx])

lemma lowAUp : lower lowPrice lowUpper lowBias lowRule 3 A = lowBias.x := by
  simp [lower,stop,lowAtA,lowAtA2,lowAtA3,moveA2,moveA3,moveA4]
  norm_num [lowPrice,lowUpper,lowBias,A,A2,A3,A4,H,dot]

lemma lowADown (π : Policy) :
    lowShift.x ≤ lower lowPrice lowLower lowShift π 4 A := by
  simp only [lower,stop,moveA2,moveA3,moveA4,moveA5]
  split_ifs <;> norm_num [lowPrice,lowLower,lowShift,A,A2,A3,A4,A5,H,dot]

lemma lowATail : 0 ≤ drift lowLower lowShift (row4 A) := by
  simp only [row4,drift,moveA2,moveA3,moveA4,moveA5]
  norm_num [lowLower,lowShift,A4,A5,H,dot]

lemma lowBUp : lower lowPrice lowUpper lowBias lowRule 3 B = lowBias.y := by
  simp [lower,lowAtB]
  norm_num [lowPrice,lowUpper,lowBias,B,H,dot]

lemma lowBDown (π : Policy) :
    lowShift.y ≤ lower lowPrice lowLower lowShift π 4 B := by
  simp only [lower,stop,moveB2,moveB3,moveB4,moveB5]
  split_ifs <;> norm_num [lowPrice,lowLower,lowShift,B,B2,B3,B4,B5,H,dot]

lemma lowBTail : 0 ≤ drift lowLower lowShift (row4 B) := by
  simp only [row4,drift,moveB2,moveB3,moveB4,moveB5]
  norm_num [lowLower,lowShift,B4,B5,H,dot]

lemma lowCUp : lower lowPrice lowUpper lowBias lowRule 3 C = lowBias.z := by
  simp [lower,stop,lowAtC,lowAtC2,lowAtC3,moveC2,moveC3,moveC4]
  norm_num [lowPrice,lowUpper,lowBias,C,C2,C3,C4,H,dot]

lemma lowCDown (π : Policy) (bad : π focus ≠ false) :
    lowShift.z ≤ lower lowPrice lowLower lowShift π 4 C := by
  simp only [lower,stop,moveC2,moveC3,moveC4,moveC5]
  rw [target_eq] at bad
  have hb : π C3 = true := by cases he : π C3 <;> simp_all
  simp [hb]
  split_ifs <;> norm_num [lowPrice,lowLower,lowShift,C,C2,C3,C4,C5,H,dot]

lemma lowCTail : 0 ≤ drift lowLower lowShift (row4 C) := by
  simp only [row4,drift,moveC2,moveC3,moveC4,moveC5]
  norm_num [lowLower,lowShift,C4,C5,H,dot]

lemma lowForces : Forces (43/200) false := by
  have u : Small lowPrice lowUpper lowBias := by
    norm_num [Small,lowPrice,lowUpper,lowBias]
  have l : Small lowPrice lowLower lowShift := by
    norm_num [Small,lowPrice,lowLower,lowShift]
  exact certify u l (by norm_num [lowUpper,lowLower])
    lowRegular lowReady ⟨lowAUp,lowBUp,lowCUp⟩
    (fun π bad => ⟨lowADown π,lowBDown π,lowCDown π bad⟩)
    ⟨lowATail,lowBTail,lowCTail⟩

def highPrice : ℝ := 47/200
def highUpper : ℝ := 183244750633908262370169/497750109100480000000000
def highBias : Vec := ⟨0, 1167924841402643218253/19910004364019200000000, -4891275947505229913053/19910004364019200000000⟩
def highLower : ℝ := 3681461793/10000000000
def highShift : Vec := ⟨0, 293301001/5000000000, -1227846277/5000000000⟩

def highRule (b : Vec) : Bool :=
  if b = A ∨ b = A2 ∨ b = A3 ∨ b = C ∨ b = C2 then false else true

lemma highRegular : Regular highRule := by
  apply active_regular
  intro b l u
  unfold highRule
  split
  · rename_i hs
    rcases hs with rfl | rfl | rfl | rfl | rfl <;> norm_num [A,A2,A3,C,C2] at l <;> norm_num [A,A2,A3,C,C2] at u
  · rfl

lemma highAtA : highRule A = false := by
  norm_num [highRule,A,A2,A3,C,C2,Vec.mk.injEq]

lemma highAtA2 : highRule A2 = false := by
  norm_num [highRule,A2,A,A3,C,C2,Vec.mk.injEq]

lemma highAtA3 : highRule A3 = false := by
  norm_num [highRule,A3,A,A2,C,C2,Vec.mk.injEq]

lemma highAtA4 : highRule A4 = true := by
  norm_num [highRule,A4,A,A2,A3,C,C2,Vec.mk.injEq]

lemma highAtB : highRule B = true := by
  norm_num [highRule,B,A,A2,A3,C,C2,Vec.mk.injEq]

lemma highAtC : highRule C = false := by
  norm_num [highRule,C,A,A2,A3,C2,Vec.mk.injEq]

lemma highAtC2 : highRule C2 = false := by
  norm_num [highRule,C2,A,A2,A3,C,Vec.mk.injEq]

lemma highAtC3 : highRule C3 = true := by
  norm_num [highRule,C3,A,A2,A3,C,C2,Vec.mk.injEq]

lemma highAtC4 : highRule C4 = true := by
  norm_num [highRule,C4,A,A2,A3,C,C2,Vec.mk.injEq]

lemma highReady (b : Vec) : ready highRule 3 b := by
  by_cases hx : b = A ∨ b = A2 ∨ b = A3 ∨ b = C ∨ b = C2
  · rcases hx with rfl | rfl | rfl | rfl | rfl
    · simp [ready,moveA2,moveA3,moveA4,highAtA4]
    · simp [ready,moveA3,moveA4,highAtA4]
    · simp [ready,moveA4,highAtA4]
    · simp [ready,moveC2,moveC3,highAtC3]
    · simp [ready,moveC3,highAtC3]
  · exact Or.inl (by unfold highRule; rw [ite_eq_right hx])

lemma highAUp : lower highPrice highUpper highBias highRule 3 A = highBias.x := by
  simp [lower,stop,highAtA,highAtA2,highAtA3,moveA2,moveA3,moveA4]
  norm_num [highPrice,highUpper,highBias,A,A2,A3,A4,H,dot]

lemma highADown (π : Policy) :
    highShift.x ≤ lower highPrice highLower highShift π 4 A := by
  simp only [lower,stop,moveA2,moveA3,moveA4,moveA5]
  split_ifs <;> norm_num [highPrice,highLower,highShift,A,A2,A3,A4,A5,H,dot]

lemma highATail : 0 ≤ drift highLower highShift (row4 A) := by
  simp only [row4,drift,moveA2,moveA3,moveA4,moveA5]
  norm_num [highLower,highShift,A4,A5,H,dot]

lemma highBUp : lower highPrice highUpper highBias highRule 3 B = highBias.y := by
  simp [lower,highAtB]
  norm_num [highPrice,highUpper,highBias,B,H,dot]

lemma highBDown (π : Policy) :
    highShift.y ≤ lower highPrice highLower highShift π 4 B := by
  simp only [lower,stop,moveB2,moveB3,moveB4,moveB5]
  split_ifs <;> norm_num [highPrice,highLower,highShift,B,B2,B3,B4,B5,H,dot]

lemma highBTail : 0 ≤ drift highLower highShift (row4 B) := by
  simp only [row4,drift,moveB2,moveB3,moveB4,moveB5]
  norm_num [highLower,highShift,B4,B5,H,dot]

lemma highCUp : lower highPrice highUpper highBias highRule 3 C = highBias.z := by
  simp [lower,highAtC,highAtC2,highAtC3,moveC2,moveC3]
  norm_num [highPrice,highUpper,highBias,C,C2,C3,H,dot]

lemma highCDown (π : Policy) (bad : π focus ≠ true) :
    highShift.z ≤ lower highPrice highLower highShift π 4 C := by
  simp only [lower,stop,moveC2,moveC3,moveC4,moveC5]
  rw [target_eq] at bad
  have hb : π C3 = false := by cases he : π C3 <;> simp_all
  simp [hb]
  split_ifs <;> norm_num [highPrice,highLower,highShift,C,C2,C3,C4,C5,H,dot]

lemma highCTail : 0 ≤ drift highLower highShift (row4 C) := by
  simp only [row4,drift,moveC2,moveC3,moveC4,moveC5]
  norm_num [highLower,highShift,C4,C5,H,dot]

lemma highForces : Forces (47/200) true := by
  have u : Small highPrice highUpper highBias := by
    norm_num [Small,highPrice,highUpper,highBias]
  have l : Small highPrice highLower highShift := by
    norm_num [Small,highPrice,highLower,highShift]
  exact certify u l (by norm_num [highUpper,highLower])
    highRegular highReady ⟨highAUp,highBUp,highCUp⟩
    (fun π bad => ⟨highADown π,highBDown π,highCDown π bad⟩)
    ⟨highATail,highBTail,highCTail⟩

end Monitor
