import MovingDet

noncomputable section
namespace CellAverage

variable {n : ℕ} {q b : Poly} {Q B : ℕ → Poly}
  {x y c d : ℕ → ℝ} {s r u a : ℝ}

theorem jac_tends (dq : Degree n q) (dQ : ∀ i, Degree n (Q i))
    (db : Degree (n+1) b) (dB : ∀ i, Degree (n+1) (B i))
    (cq : TendsPoly Q q) (cb : TendsPoly B b) (hx : Near x s) (hy : Near y r) :
    Near (fun i => jac (Q i) (B i) (x i) (y i)) (jac q b s r) := by
  have z := near_val (det_degree dq db s r)
    (fun i => det_degree (dQ i) (dB i) (x i) (y i))
    (det_tends dq dQ db dB cq cb hx hy) hx hy
  simp only [det_self dq db, fun i => det_self (dQ i) (dB i)] at z
  exact z

theorem signed_tends (dq : Degree n q) (dQ : ∀ i, Degree n (Q i))
    (db : Degree (n+1) b) (dB : ∀ i, Degree (n+1) (B i))
    (cq : TendsPoly Q q) (cb : TendsPoly B b) (hx : Near x s) (hy : Near y r)
    (hc : Near c u) (hd : Near d a) :
    Near (fun i => signedJac (c i) (d i) (Q i) (B i) (x i) (y i)) (signedJac u a q b s r) :=
  (jac_tends dq dQ db dB cq cb hx hy).mul ((det_tends dq dQ db dB cq cb hx hy).cost hc hd)

theorem GoodNodes.simple {w z : ℕ → ℝ} (g : GoodNodes n u a q b w z)
    (i : ℕ) (hi : i < n*(n+1)) :
    jac q b (w i) (z i) ≠ 0 := by
  intro e
  have h := g.signs i hi
  rw [signedJac,e,zero_mul] at h
  exact lt_irrefl _ h

theorem sign_weight (h : 0 < signedJac u a q b s r) :
    0 < residual u a (detPoly q b s r) / jac q b s r := by
  unfold signedJac at h
  rcases mul_pos_iff.mp h with p | p
  · exact div_pos p.2 p.1
  exact div_pos_of_neg_of_neg p.2 p.1

end CellAverage
