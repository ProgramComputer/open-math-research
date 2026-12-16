import PlantBase

namespace Economic
noncomputable section
def center (b : Data) := 1 - b.m/2
def input (b : Data) (N i : ℕ) := center b + if i+1=N then (1-b.L)/2 else 0
def plan (b : Data) (N : ℕ) : Plan where
  x := fun i => if i=0 then b.w else input b N (i-1)
  u := input b N
  lam := fun i => if i=N then b.L else 1
end
end Economic
