import GainControl

/-! Metric formulation of the regulation problem. The metric on U includes
the input weight and the metric on Y includes the output weight. W is the
invariant prediction domain. Every u : U is admissible at every plant state. -/
namespace Gain
noncomputable section

def sqGap {P W : Type} [MetricSpace P] [MetricSpace W] (x y : P × W) : ℝ :=
  dist x.1 y.1 ^ 2 + dist x.2 y.2 ^ 2

structure Plant (P W U Y : Type) [MetricSpace P] [MetricSpace W] [MetricSpace U]
    [MetricSpace Y] where
  fp : P → U → W → P
  s : W → W
  h : P → U → W → Y
  zero : Y
  px : W → P
  pu : W → U
  cfp : Continuous (fun z : (P × W) × U => fp z.1.1 z.2 z.1.2)
  cs : Continuous s
  ch : Continuous (fun z : (P × W) × U => h z.1.1 z.2 z.1.2)
  cpu : Continuous pu
  reg : ∀ w, fp (px w) (pu w) w = px (s w)
  track : ∀ w, h (px w) (pu w) w = zero
  Vs : P → P → W → ℝ
  lo : ℝ
  hi : ℝ
  r : ℝ
  hlo : 0 < lo
  hhi : 0 < hi
  hr : 0 ≤ r
  hr1 : r < 1
  sl : ∀ p z w, lo * dist p z ^ 2 ≤ Vs p z w
  su : ∀ p z w, Vs p z w ≤ hi * dist p z ^ 2
  inc : ∀ p z u w, Vs (fp p u w) (fp z u w) (s w) ≤ r * Vs p z w
  Vo : P → P → W → ℝ
  ol : ℝ
  oh : ℝ
  ro : ℝ
  cu : ℝ
  cy : ℝ
  hol : 0 < ol
  hoh : 0 < oh
  hro : 0 ≤ ro
  hro1 : ro < 1
  hcu : 0 < cu
  hcy : 0 < cy
  lowO : ∀ p z w, ol * dist p z ^ 2 ≤ Vo p z w
  highO : ∀ p z w, Vo p z w ≤ oh * dist p z ^ 2
  detect : ∀ p z u v w, Vo (fp p u w) (fp z v w) (s w) ≤
    ro * Vo p z w + cu * dist u v ^ 2 + cy * dist (h p u w) (h z v w) ^ 2
  L : ℝ
  hL : 0 < L
  plantLip : ∀ p u w v, dist (fp p u w) (fp p u v) ^ 2 ≤ L * dist w v ^ 2
  exoLip : ∀ w v, dist (s w) (s v) ^ 2 ≤ L * dist w v ^ 2
  outLip : ∀ p z u w v, dist (h p u w) (h z u v) ^ 2 ≤ L * sqGap (p,w) (z,v)
  targetLip : ∀ w v, dist (px w) (px v) ^ 2 ≤ L * dist w v ^ 2
  inputLip : ∀ w v, dist (pu w) (pu v) ^ 2 ≤ L * dist w v ^ 2

namespace Plant
variable {P W U Y : Type} [MetricSpace P] [MetricSpace W] [MetricSpace U] [MetricSpace Y]
    (A : Plant P W U Y)

def step (x : P × W) (u : U) : P × W := (A.fp x.1 u x.2, A.s x.2)
def loss (x : P × W) (u : U) : ℝ :=
  dist (A.h x.1 u x.2) A.zero ^ 2 + dist u (A.pu x.2) ^ 2
def residual (x : P × W) : ℝ := dist x.1 (A.px x.2) ^ 2

end Plant
end
end Gain
