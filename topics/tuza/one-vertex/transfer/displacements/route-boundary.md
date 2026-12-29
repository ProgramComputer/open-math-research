# Two individually permissible reversals can conflict

Partial result for [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343), 29 December 2026 UTC. Independent agent-assisted review. No Lean or Rocq proof.

## 1. Instance

The [orientation test](route.md) is not automatic. The obstruction below persists when only **actual issued requests from dropped sources** are considered, even with freedom to choose all prescribed leaves.

Use lowercase heads and uppercase exterior vertices. A native triangle contributes its three edges. Add exactly these ordinary labels and matching labels.

~~~text
natives   abR ahS adP bdT afT fhV cdD chK cbQ cgT ghW brX rsA dtY tuB alA cmB
ordinary  RS RP TV DK DQ TW XA YB SA KB
matching  RX DY SK PN QO TU VZ WH AC BE
~~~

Each native tip is exposed. Each ordinary label has one contact. No owner has both legs on ordinary contacts. The native triangles are edge-disjoint, and the three exact packing ranks are all 17.

The only hard matching contacts are $bRX,dDY,hSK$. All their owners have active opposite legs. No request touches these matching contacts. Thus all three are designated, in any order. After closure the live rows have the single retained edges $aRS$ and $cDK$. In particular $abR,ahS,cdD,chK$ have two internal contacts each and can never be prescribed leaves. No optional leaf at one of these owners gets listed. The two rows each keep an ordinary residual edge after removing reservations and unresolved pairs, so neither switches to the all-bases payment.

## 2. Obstruction

The only two requests from clean witnesses are the following.

* $abT$ from $abR$ via $aRS$ has partner $ahS$. Its ordinary receiver $afT$ has the active leg $fT$ in $fTV$ with partner $fhV$. The shared outside head $h$ prevents the exchange. Its second contact $aRP$ is dirty at $bdT$. Reversing it to $bT$ is individually allowed. The owner $bdT$ is idle. Its paired partner $adP$ at $aRP$ has only one internal contact.
* $cdT$ from $cdD$ via $cDK$ has partner $chK$. Its ordinary receiver $cgT$ has the active leg $gT$ in $gTW$ with partner $ghW$. The same $h$ prevents the exchange. The second contact $cDQ$ is dirty at $bdT$. Reversing it to $dT$ is individually allowed, with idle owner $bdT$ and single-contact paired partner $cbQ$.

Both clean contact labels are assigned regardless of order. Both requests must reverse. The resulting legs belong to the same owner $bdT$ but are different, and their sources have no common incoming head. Thus there is no simultaneous orientation even if the choices are delayed until all assignments have settled. If one permits just the one usual payment at $bdT$ and leaves the other rules unchanged, the two alternates needing coverage are edge-disjoint.

For clarity, the comparison with the three designations, eleven unblocked natives and two row contacts has size 16. The base cover has size 32. The spoke construction before any purchase at $bdT$ has size 32 and misses precisely $abT,cdT$. Its dropped graph on $ab,ah,cd,ch$ is triangle-free. Both legs $bT,dT$ together repair the spoke cover at size 34. Hence this is an obstruction to the orientation method only. The comparison in this example has enough slack for that repair.

## 3. Why the common outside head matters

If instead the second obstruction used a distinct outside head $k$ and all other indicated heads remained distinct, the local pattern would itself violate the rank with spokes. Replace the eleven natives

$$
abR,\ ahS,\ adP,\ bdT,\ afT,\ fhV,\ cdD,\ ckK,\ cbQ,\ cgT,\ gkW
$$

by the twelve triangles

$$
ahS,\ ckK,\ aRP,\ cDQ,\ fTV,\ gTW,\ adT,\ cbT,\ xab,\ xcd,\ xfh,\ xgk.
$$

The displayed unchanged natives may of course be retained. In the actual example the spokes $xfh,xgh$ would share $xh$. The single common partner head across the two failures is what allows this instance.

## 4. Check

Run with Python 3.10 or later, assertions enabled, and [the rank routine](../local/rebuild.py) available.

~~~sh
python3 -B route-boundary.py | diff -u route-boundary.txt -
~~~

The [checker](route-boundary.py) recomputes all ranks, contacts, activity, incoming choices and both final covers. It checks all 1,296 valid prescribed leaf sets. Expect an empty difference against [the recorded output](route-boundary.txt).
