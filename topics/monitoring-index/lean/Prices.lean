import Comparison

/-! Direct single-step checks at the three rows and their first four predictions.
The two rational gains are deliberately separated by a small strict margin. -/
noncomputable section
namespace Monitor
set_option maxHeartbeats 1800000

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
def lowUpper : ℝ := 1814345989/5000000000
def lowBias : Vec := ⟨0, 429815353/10000000000, -504177971/2000000000⟩
def lowLower : ℝ := 1814346489/5000000000
def lowShift : Vec := ⟨0, 429815353/10000000000, -503977971/2000000000⟩

lemma lowAUp : upper lowPrice lowUpper lowBias 4 A ≤ lowBias.x := by
  simp only [upper,stop,moveA2,moveA3,moveA4,moveA5]
  norm_num [lowPrice,lowUpper,lowBias,A,A2,A3,A4,A5,H,dot,min_def]

lemma lowADown (π : Policy) :
    lowShift.x ≤ lower lowPrice lowLower lowShift π 4 A := by
  simp only [lower,stop,moveA2,moveA3,moveA4,moveA5]
  split_ifs <;> norm_num [lowPrice,lowLower,lowShift,A,A2,A3,A4,A5,H,dot]

lemma lowATail : 0 ≤ drift lowLower lowShift (row4 A) := by
  simp only [row4,drift,moveA2,moveA3,moveA4,moveA5]
  norm_num [lowLower,lowShift,A4,A5,H,dot]

lemma lowBUp : upper lowPrice lowUpper lowBias 4 B ≤ lowBias.y := by
  simp only [upper,stop,moveB2,moveB3,moveB4,moveB5]
  norm_num [lowPrice,lowUpper,lowBias,B,B2,B3,B4,B5,H,dot,min_def]

lemma lowBDown (π : Policy) :
    lowShift.y ≤ lower lowPrice lowLower lowShift π 4 B := by
  simp only [lower,stop,moveB2,moveB3,moveB4,moveB5]
  split_ifs <;> norm_num [lowPrice,lowLower,lowShift,B,B2,B3,B4,B5,H,dot]

lemma lowBTail : 0 ≤ drift lowLower lowShift (row4 B) := by
  simp only [row4,drift,moveB2,moveB3,moveB4,moveB5]
  norm_num [lowLower,lowShift,B4,B5,H,dot]

lemma lowCUp : upper lowPrice lowUpper lowBias 4 C ≤ lowBias.z := by
  simp only [upper,stop,moveC2,moveC3,moveC4,moveC5]
  norm_num [lowPrice,lowUpper,lowBias,C,C2,C3,C4,C5,H,dot,min_def]

lemma lowCDown (π : Policy) (bad : π focus ≠ false) :
    lowShift.z ≤ lower lowPrice lowLower lowShift π 4 C := by
  simp only [lower,stop,moveC2,moveC3,moveC4,moveC5]
  rw [target_eq] at bad
  have hb : π C3 = true := by cases he : π C3 <;> simp_all
  simp only [hb, Bool.false_eq_true, if_true, if_false]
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
    ⟨lowAUp,lowBUp,lowCUp⟩
    (fun π bad => ⟨lowADown π,lowBDown π,lowCDown π bad⟩)
    ⟨lowATail,lowBTail,lowCTail⟩

def highPrice : ℝ := 47/200
def highUpper : ℝ := 3681460793/10000000000
def highBias : Vec := ⟨0, 293301001/5000000000, -1228346277/5000000000⟩
def highLower : ℝ := 3681461793/10000000000
def highShift : Vec := ⟨0, 293301001/5000000000, -1227846277/5000000000⟩

lemma highAUp : upper highPrice highUpper highBias 4 A ≤ highBias.x := by
  simp only [upper,stop,moveA2,moveA3,moveA4,moveA5]
  norm_num [highPrice,highUpper,highBias,A,A2,A3,A4,A5,H,dot,min_def]

lemma highADown (π : Policy) :
    highShift.x ≤ lower highPrice highLower highShift π 4 A := by
  simp only [lower,stop,moveA2,moveA3,moveA4,moveA5]
  split_ifs <;> norm_num [highPrice,highLower,highShift,A,A2,A3,A4,A5,H,dot]

lemma highATail : 0 ≤ drift highLower highShift (row4 A) := by
  simp only [row4,drift,moveA2,moveA3,moveA4,moveA5]
  norm_num [highLower,highShift,A4,A5,H,dot]

lemma highBUp : upper highPrice highUpper highBias 4 B ≤ highBias.y := by
  simp only [upper,stop,moveB2,moveB3,moveB4,moveB5]
  norm_num [highPrice,highUpper,highBias,B,B2,B3,B4,B5,H,dot,min_def]

lemma highBDown (π : Policy) :
    highShift.y ≤ lower highPrice highLower highShift π 4 B := by
  simp only [lower,stop,moveB2,moveB3,moveB4,moveB5]
  split_ifs <;> norm_num [highPrice,highLower,highShift,B,B2,B3,B4,B5,H,dot]

lemma highBTail : 0 ≤ drift highLower highShift (row4 B) := by
  simp only [row4,drift,moveB2,moveB3,moveB4,moveB5]
  norm_num [highLower,highShift,B4,B5,H,dot]

lemma highCUp : upper highPrice highUpper highBias 4 C ≤ highBias.z := by
  simp only [upper,stop,moveC2,moveC3,moveC4,moveC5]
  norm_num [highPrice,highUpper,highBias,C,C2,C3,C4,C5,H,dot,min_def]

lemma highCDown (π : Policy) (bad : π focus ≠ true) :
    highShift.z ≤ lower highPrice highLower highShift π 4 C := by
  simp only [lower,stop,moveC2,moveC3,moveC4,moveC5]
  rw [target_eq] at bad
  have hb : π C3 = false := by cases he : π C3 <;> simp_all
  simp only [hb, Bool.false_eq_true, if_true, if_false]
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
    ⟨highAUp,highBUp,highCUp⟩
    (fun π bad => ⟨highADown π,highBDown π,highCDown π bad⟩)
    ⟨highATail,highBTail,highCTail⟩

end Monitor
