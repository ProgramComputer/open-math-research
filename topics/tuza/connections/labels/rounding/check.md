# Independent check of the six-owner exclusion

24 December 2026. Agent-assisted, nonblind mathematical review by the coordinating agent. A separate agent developed the [six-owner proof](six.md). I checked the original definitions of a maximum packing and its units and verified the reduction by [a second enumeration](check_six.py). The six-owner exclusion passes. No formal verification is claimed.

For $j$ five-cliques through one terminal the union of available incident edges has size at least $4j-\binom j2-3$, which suffices for two representatives per clique for $j=2,3$. One list has two edges unless the clique contains all three forbidden spokes. Inserting $056,124,157$ and the pages on $01,02,03,13$ would replace six owners by seven triangles. The page terminals form a clique, and the tips at repeated terminals differ by $012,013,023$. Thus the five-clique at $0$ is necessary, and the symmetry gives the one at $1$.

The proof handles the missing pairs $07,16$ by letting each forced five-clique avoid an extra shared edge. The outside-vertex rule suffices even if two spokes need changes at $6$. I also deduced the same forced labels from the reviewed [three alternatives](../localization/localization.md).

In $056$, the private spoke $1t_A$ lies in the five-clique at $1$. It cannot be packed in a four-clique. Thus $3t_C$ and $7t_F$ must be the two labeled spokes. The second alternative requires the five-clique at $1$ to share an edge with a unit at $3$, impossible since $13$ belongs to $D$. The third requires $0t_A$ to be packed in a four-clique, impossible since it is in the five-clique at $0$. Thus $3t_C$ and $7t_F$ have the same label. Symmetry gives the same conclusion for $4t_E$ and $6t_F$. The two labels differ by separation at $67$.

For the final exchange the only unseparated groups are $3$ and $4$. In one four-clique their packed spokes are incident since they lie in its packed face. In two units with a common edge at least one can avoid it with its required spoke since the opposite labels differ. The new packing gains one member.

The Python calculation gave 89,105 incidence systems and exactly the indicated 360 exceptions. It compared the set directly with the orbit. Only the exchange excludes realizations in a maximum packing.
