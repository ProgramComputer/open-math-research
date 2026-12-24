import Specification
import Transfer

namespace RamseyCover

theorem verified : Claim := by
  intro V E S p q hd
  dsimp only
  intro t h d w pos hw
  let G : TriangleThreshold.Graph V E := ⟨S,p,q,hd⟩
  obtain ⟨Q,a,b,R,⟨c,e,f⟩,ind⟩ :=
    TriangleThreshold.arbitraryDenominator (t := t) (G := G) (w := w) pos h hw
  exact ⟨Q,a,b,R,c,e,f,ind⟩

#print verified
#print axioms verified
end RamseyCover
