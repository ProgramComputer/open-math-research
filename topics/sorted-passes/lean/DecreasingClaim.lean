import Mathlib.Data.List.Basic

/-! The proposed First Fit Decreasing bound for repeated sorted lists.
See Baghel, Ravsky and Segal-Halevi, Section 5.2 (SAGT 2024).
Items are numbered in sorted order. Equal sizes have distinct indices. -/
namespace Decreasing

abbrev Bin := List ℕ

structure Instance where
  capacity : ℕ
  copies : ℕ
  items : ℕ
  size : ℕ → ℕ

namespace Instance

def admissible (x : Instance) : Prop :=
  1 < x.copies ∧ 0 < x.items ∧
  ∀ i ∈ List.range x.items, 1 ≤ x.size i ∧ x.size i ≤ x.capacity ∧
    ∀ j ∈ List.range i, x.size i ≤ x.size j

def load (x : Instance) (b : Bin) : ℕ := (b.map x.size).sum

def legal (x : Instance) (bs : List Bin) : Prop :=
  (∀ b ∈ bs, x.load b ≤ x.capacity ∧ b.Nodup ∧ ∀ i ∈ b, i < x.items) ∧
    ∀ i ∈ List.range x.items, bs.flatten.count i = x.copies

def insertOne (x : Instance) (i : ℕ) : List Bin → List Bin
  | [] => [[i]]
  | b :: bs =>
    if x.size i + x.load b ≤ x.capacity ∧ i ∉ b then (i :: b) :: bs
    else b :: insertOne x i bs

def allocate (x : Instance) : List Bin :=
  (List.replicate x.copies (List.range x.items)).foldl
    (fun bs pass => pass.foldl (fun acc i => x.insertOne i acc) bs) []

end Instance

def Claim : Prop :=
  ∃ (x : Instance) (bs : List Bin), x.admissible ∧ x.legal bs ∧
    11 * bs.length + 6 < 9 * x.allocate.length

end Decreasing
