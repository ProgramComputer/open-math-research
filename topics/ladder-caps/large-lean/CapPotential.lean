import LadderMarkCoefficients
import MarkedAggregate
import Mathlib.Tactic
noncomputable section
namespace CapSum
open LadderMark Polynomial

def edge {R : Type*} [CommRing R] (u : R) (weights : List Weight) : R :=
  (weights.map fun w => (-1 : R)^w.2 * u^w.1).sum

def resolventScale : ℕ := 2555156180

/-- Integer polynomial solution of the twelve terminal-state equations. -/
def potential {R : Type*} [CommRing R] (u : R) : Stage → R
  | .before .empty => -1616919059272 + 873998024162*u^1 + 224691931108*u^2 + 87271523196*u^3 + 3491903608*u^4 + -3341273480*u^5 + -284715712*u^6
  | .before .single => -2060865537856 + -1075209981334*u^1 + 267713323744*u^2 + 65239100628*u^3 + -13622228216*u^4 + -3472886840*u^5 + 422889224*u^6
  | .before .separate => 5640553551480 + 1254602760070*u^1 + -747125098620*u^2 + -214027506940*u^3 + 23346526280*u^4 + 10111200200*u^5 + -551471920*u^6
  | .before .joined => -6204608906628 + -1380063036077*u^1 + 821837608482*u^2 + 235430257634*u^3 + -25681178908*u^4 + -11122320220*u^5 + 606619112*u^6
  | .during .idle => 27328689990720 + -2643203611220*u^1 + -3431213844950*u^2 + -843438224220*u^3 + 166582935820*u^4 + 46664435500*u^5 + -4996604180*u^6
  | .during .active => -33464993067340 + 266795785940*u^1 + 4498396988710*u^2 + 1431800065020*u^3 + -74860673240*u^4 + -62756516600*u^5 + 504339860*u^6
  | .during .joined => 30396841529030 + -266795785940*u^1 + -1436523701750*u^2 + 11599816780*u^3 + 4996604180*u^4
  | .during .separate => 1321601805610*u^3 + -11599816780*u^4 + -4996604180*u^5
  | .after .empty => 24102386311260 + -2095859679240*u^1 + -4100595024600*u^2 + -774556837980*u^3 + 128762645700*u^4 + 37638311820*u^5 + -3789669840*u^6 + 172257720*u^7
  | .after .single => -30554993670180 + 2656955971320*u^1 + 5198392117800*u^2 + 981918511140*u^3 + -163234535100*u^4 + -47714710260*u^5 + 4804227120*u^6 + -218373960*u^7
  | .after .separate => 36374992464500 + -3163042823000*u^1 + -6188562045000*u^2 + -1168950608500*u^3 + 194326827500*u^4 + 56803226500*u^5 + -5719318000*u^6 + 259969000*u^7
  | .after .joined => -40012491710950 + 3479347105300*u^1 + 6807418249500*u^2 + 1285845669350*u^3 + -213759510250*u^4 + -62483549150*u^5 + 6291249800*u^6 + -285965900*u^7

theorem potential_step {R : Type*} [CommRing R] (u : R) (s : Stage) :
    23 * potential u s =
      (stages.map fun d => edge u (stepWeights s d) * potential u d).sum +
      resolventScale * MarkedAggregate.den u * edge u (finishWeights s) := by
  cases s <;> rename_i i <;> cases i <;>
    simp [potential, stages, edge, stepWeights, finishWeights, Stage.kind, Ordinary.kind,
      OpenMark.kind, table, terminalTable, resolventScale, MarkedAggregate.den] <;> ring

def initialPotential {R : Type*} [CommRing R] (u : R) : R :=
  (stages.map fun s => edge u (startWeights s) * potential u s).sum

theorem initial_value {R : Type*} [CommRing R] (u : R) :
    initialPotential u = 46835852015540 + 24604369294675*u^1 + -6082693936250*u^2 + -1479096563750*u^3 + 310976596340*u^4 + 78865277300*u^5 + -9671304960*u^6 := by
  simp [initialPotential, edge, startWeights, initialTable, stages, potential, Stage.kind,
    Ordinary.kind, OpenMark.kind] <;> ring

theorem initial_tail {R : Type*} [CommRing R] (u : R) :
    1022062472 * (MarkedAggregate.den u * initialPotential (1:R) -
        MarkedAggregate.den (1:R) * initialPotential u) =
      (1-u) * resolventScale * MarkedAggregate.den (1:R) * MarkedAggregate.tailNum u := by
  rw [initial_value, initial_value]
  unfold MarkedAggregate.den MarkedAggregate.tailNum resolventScale
  ring

#print axioms potential_step
#print axioms initial_tail
end CapSum
