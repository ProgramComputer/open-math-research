import RClaims
import RMean
import RExact
import RWitness
import RSharp
import RSharpPositive

namespace Recharge

theorem online_optimum : OnlineOptimum := fun p g => ⟨greedy_iff p g,optimality p g⟩

theorem sharp : Sharp := SharpExamples.sharp_of_online online_optimum

theorem guarantees : Guarantees :=
  ⟨online_optimum,sharp,fun _ hn _ hc => SharpPositive.ex_positive_sharp hn hc,
    rational_optimum,random_comparison⟩

#print axioms guarantees
#print axioms online_optimum
#print axioms sharp
#print axioms SharpPositive.ex_positive_sharp

end Recharge
