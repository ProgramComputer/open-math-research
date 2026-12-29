import House
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! The five vote profiles, their coalitions and the deterministic quota implications. -/
namespace Apportion
noncomputable section

def base : Profile := ![567,495,63,7,1,1]
def first : Finset Party := {0,1}
def four : Finset Party := {0,1,2,3}
def three : Finset Party := {0,1,2}

lemma six (x : Profile) :
    total x = x 0 + (x 1 + (x 2 + (x 3 + (x 4 + x 5)))) := by
  simp [total, Fin.sum_univ_succ]

lemma base_pos : Positive base := by
  unfold Positive
  decide

lemma first_floor (x : Profile) (hq : Quota base 566 x) :
    530 ≤ seats first x := by
  have hs := hq.1
  rw [six] at hs
  have h0 := hq.2 0
  have h1 := hq.2 1
  norm_num [six, base, seats, first, four] at *
  omega

lemma four_floor (x : Profile) (hq : Quota base 504 x) :
    503 ≤ seats four x := by
  have hs := hq.1
  rw [six] at hs
  have h0 := hq.2 0
  have h1 := hq.2 1
  have h2 := hq.2 2
  have h3 := hq.2 3
  norm_num [six, base, seats, first, four] at *
  omega

def w04 : Profile := ![566,495,63,7,2,1]
def T04 : Finset Party := {1,2,4}

lemma positive04 : Positive w04 := by
  unfold Positive
  decide

lemma favors04 : Favors T04 base w04 := by
  unfold Favors
  decide

lemma floor04 (x : Profile) (hq : Quota w04 559 x) :
    554 ≤ seats three x := by
  have hs := hq.1
  rw [six] at hs
  have h0 := hq.2 0
  have h1 := hq.2 1
  have h2 := hq.2 2
  norm_num [six, w04, seats, first, four, three, T04] at *
  omega

lemma excess04 (x : Profile) (hq : Quota w04 567 x) :
    281 ≤ seats T04 x → 563 ≤ seats three x := by
  have hs := hq.1
  rw [six] at hs
  have h0 := hq.2 0
  have h1 := hq.2 1
  have h2 := hq.2 2
  have h4 := hq.2 4
  norm_num [six, w04, seats, first, four, three, T04] at *
  omega

def w05 : Profile := ![566,495,63,7,1,2]
def T05 : Finset Party := {1,2,5}

lemma positive05 : Positive w05 := by
  unfold Positive
  decide

lemma favors05 : Favors T05 base w05 := by
  unfold Favors
  decide

lemma floor05 (x : Profile) (hq : Quota w05 559 x) :
    554 ≤ seats three x := by
  have hs := hq.1
  rw [six] at hs
  have h0 := hq.2 0
  have h1 := hq.2 1
  have h2 := hq.2 2
  norm_num [six, w05, seats, first, four, three, T05] at *
  omega

lemma excess05 (x : Profile) (hq : Quota w05 567 x) :
    281 ≤ seats T05 x → 563 ≤ seats three x := by
  have hs := hq.1
  rw [six] at hs
  have h0 := hq.2 0
  have h1 := hq.2 1
  have h2 := hq.2 2
  have h5 := hq.2 5
  norm_num [six, w05, seats, first, four, three, T05] at *
  omega

def w14 : Profile := ![567,494,63,7,2,1]
def T14 : Finset Party := {0,2,4}

lemma positive14 : Positive w14 := by
  unfold Positive
  decide

lemma favors14 : Favors T14 base w14 := by
  unfold Favors
  decide

lemma floor14 (x : Profile) (hq : Quota w14 558 x) :
    553 ≤ seats three x := by
  have hs := hq.1
  rw [six] at hs
  have h0 := hq.2 0
  have h1 := hq.2 1
  have h2 := hq.2 2
  norm_num [six, w14, seats, first, four, three, T14] at *
  omega

lemma excess14 (x : Profile) (hq : Quota w14 567 x) :
    317 ≤ seats T14 x → 563 ≤ seats three x := by
  have hs := hq.1
  rw [six] at hs
  have h0 := hq.2 0
  have h1 := hq.2 1
  have h2 := hq.2 2
  have h4 := hq.2 4
  norm_num [six, w14, seats, first, four, three, T14] at *
  omega

def w15 : Profile := ![567,494,63,7,1,2]
def T15 : Finset Party := {0,2,5}

lemma positive15 : Positive w15 := by
  unfold Positive
  decide

lemma favors15 : Favors T15 base w15 := by
  unfold Favors
  decide

lemma floor15 (x : Profile) (hq : Quota w15 558 x) :
    553 ≤ seats three x := by
  have hs := hq.1
  rw [six] at hs
  have h0 := hq.2 0
  have h1 := hq.2 1
  have h2 := hq.2 2
  norm_num [six, w15, seats, first, four, three, T15] at *
  omega

lemma excess15 (x : Profile) (hq : Quota w15 567 x) :
    317 ≤ seats T15 x → 563 ≤ seats three x := by
  have hs := hq.1
  rw [six] at hs
  have h0 := hq.2 0
  have h1 := hq.2 1
  have h2 := hq.2 2
  have h5 := hq.2 5
  norm_num [six, w15, seats, first, four, three, T15] at *
  omega

end
end Apportion
