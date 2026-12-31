import Arrival
import Offline

noncomputable section
namespace AdmissionClaim
variable {m : ℕ}

/-- Construct k pairs in order. The online increment stays bounded by the
change in occupancy times the nominal job length. Offline each pair uses
a fresh machine and loses at most six units from twice that length. -/
lemma burst (A : Algorithm m) {xs : List Job} {a b : ℝ}
    (ha : 0 ≤ a) (hab : 4 < b-a) (h : Stream xs) (he : Early xs (a+2))
    (k : ℕ) (hk : k ≤ m) :
    ∃ (ys : List Job) (s : Schedule m) (y : ℝ),
      Stream (xs ++ ys) ∧ Early (xs ++ ys) (a+2) ∧
      Feasible ys s ∧ Inside s (a+1) (2*b-a) k ∧
      2*(k:ℝ)*(b-a-3) ≤ load s ∧
      load (A.run (xs ++ ys)) + (b-a)*pop (A.run xs) b ≤
        load (A.run xs) + (b-a)*pop (A.run (xs ++ ys)) y ∧
      (b-1 < y ∧ y ≤ b) := by
  induction k with
  | zero =>
    refine ⟨[],[],b,by simpa,by simpa,?_,?_,?_,?_,by constructor <;> linarith⟩
    · simp [Feasible]
    · simp [Inside]
    · simp [load]
    · simp
  | succ k ih =>
    have hkm : k < m := hk
    obtain ⟨ys,s,y,hs,hl,hf,hi,lo,up,hy⟩ := ih hkm.le
    obtain ⟨i,u,h₁,e₁,w₁,p₁,a₁⟩ := advance A ha hab hs hl hy
    obtain ⟨j,z,h₂,e₂,w₂,p₂,a₂⟩ := advance A ha hab h₁ e₁ p₁
    obtain ⟨t,ft,it,lt⟩ := add_pair hkm hf hi w₁ w₂ hab
    refine ⟨ys ++ [i,j],t,z,?_,?_,ft,it,?_,?_,p₂⟩
    · simpa using h₂
    · simpa using e₂
    · rw [Nat.cast_succ]
      linarith
    · simp only [List.append_assoc,List.cons_append,List.nil_append] at a₁ a₂ ⊢
      linarith only [a₁,a₂,up]

end AdmissionClaim
