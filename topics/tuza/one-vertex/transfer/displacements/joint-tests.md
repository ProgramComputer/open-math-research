# Tests of the immediate-step rule

Use Python 3.10 or later with assertions enabled. Keep the [rank routine](../local/rebuild.py) in the indicated location. There are no third-party dependencies. Run from this directory.

~~~sh
python3 -B joint.py | diff -u joint.txt -
~~~

An empty difference reproduces the [recorded output](joint.txt). The [checker](joint.py) adapts the [witness checker](witnesses.py) to the [immediate-step rule](joint.md). It reconstructs the graphs and their triangles, checks the hypotheses and three ranks, and builds both covers and the comparison packing. The output gives distinct outcomes over 12 seeded orders per example, except for 80 orders on the early-designation graph and the reviewer's simultaneous-step graph. Each entry in the forced-step column gives the number of immediate steps taken together and how many of their targets already had requests on both legs when the designation was made.

The new fixtures include four tests of the change.

* The [rank-nine boundary graph](paired-review/review.md#5-wording-and-boundary-checks) now gives a free step at $T$. The spoke and base covers have sizes 19 and 17. The comparison packs nine triangles.
* The rank-13 graph separates the designation times of $abR$ and $bcS$. In some orders the contact $aTU$ is designated while only $cT$ is requested, and $aT$ is requested later. The target payment changes to $bT$. In other orders both requests already exist when $aTU$ is designated.
* In the first rank-18 graph a single designation $aTU$ blocks idle owners $acT$ and $adU$, taking both $cbT$ and $dlU$ immediately. Both are free steps. The spoke and base covers have sizes 38 and 34, and the comparison packs 18 triangles.
* The independent agent reviewer supplied a second rank-18 graph. Here both ends already have two requests at designation. The free steps are $cbT$ and $mkU$. The spoke and base covers have sizes 36 and 34.

These are checks of specific instances. The proof is independent of the choice of designation order.
