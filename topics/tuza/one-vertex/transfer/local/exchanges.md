# Exchanges used in the two proofs

Use the three equal ranks and the native packing in the [support theorem](support.md#1-result-and-idea). In particular the head graph is triangle-free. A spoke triangle on base $ab$ is $xab$. These are the local exchanges used below, with the numbering of the reviewed proofs preserved.

## Row redirection

**Lemma 2.** All ordinary contacts on a joint owner can be met by one
edge, if any occur.

*Proof.* If they use one leg, take it. Otherwise let $acT$ be the joint
owner, and take contacts $aTR,cTS$ with partner owners $abR,cdS$.
If $R\ne S$, replace these three owners by

$$
aTR,\quad cTS,\quad xab,\quad xcd .
$$

Base uniqueness excludes $b=c,d=a$ and triangle-freeness excludes
$b=d$. The two contacts have different labels and rows. This gains a
triangle in $(F-M)+xU$, a contradiction. Thus each contact on one leg
has the same label as every contact on the other. Buy that label. $\square$

## Joint exchanges

All exchanges are in the graph without the matching and with the spokes. Every base has a unique owner by its spoke triangle, and every ordinary contact has both legs packed by the one-owner exchange in Section 2 of the support argument.

**Lemma 2.** Suppose $abR,ahS$ are owners with ordinary contact $aRS$, and $abT$ is an alternate on the first base. Then $aT$ is packed.

*Proof.* If $aT$ were free, replace the two owners by $aRS,xah,abT$. Any owner of $bT$ moves to its spoke triangle. The other endpoint cannot be $a$ by base uniqueness or $h$ by triangle-freeness. This gains a triangle. $\square$

In the next two lemmas the letters denoting heads may be rows or columns. A request at $aT$ from $abR$ with ordinary contact $aRS$ is supported by that contact if $T$ is outside $R,S$.

**Lemma 3.** Opposite supported requests on one owner have the same supporting label.

*Proof.* Let the owner be $acT$, the requests $abT,cdT$, the starting owners $abR,cdP$, and the support partners $ahS,ckQ$. The bases $ab,ah,cd,ck$ are different from $ac$. Triangle-freeness implies that $b,h,d,k$ are distinct and do not equal $a,c$. Suppose the labels differ. Replace these five owners by

$$
aRS,\quad cPQ,\quad abT,\quad cdT,\quad xah,\quad xck .
$$

Move the owners of $bT,dT$, if present, to their spoke triangles, moving a common owner once. They do not meet $a,c$ at their bases, since $acT$ is packed. The two auxiliary bases form a matching if distinct. No $bh$ or $dk$ exists, since each would give a head triangle. Only $bkT$ and $dhT$ can obstruct the exchange.

If $bkT$ occurs, use $ckT,xcd$ instead of $cdT,xck$. Move just $bkT$ to $xbk$. The spokes on $ah,cd,bk$ are disjoint. The shifted triangles use the legs released by $acT,bkT$. The same repair with the sides exchanged works for $dhT$ in the absence of $bkT$. Every case gives a gain. This proves the lemma. $\square$

**Lemma 4.** Suppose the joint owner $acT$ receives a supported request $abT$ at $aT$ from $abR$ with partner $ahS$. If an ordinary contact $cTV$ occurs at the other leg, write its partner as $cdV$. Then $dbT$ is an owner, $dTV$ is ordinary, and $cdV$ is joint. In particular the label at $cT$ is unique, as is the predecessor base of any supported request at $aT$.

*Proof.* Replace $abR,ahS,acT,cdV$ by $aRS,xah,abT,cTV,xcd$. The labels differ because the first excludes $T$. The two spoke triangles have disjoint bases by triangle-freeness and base uniqueness. If $bT$ is packed, move its owner to its spoke triangle. The far endpoint cannot equal $a,c$ since $acT$ is packed, or $h$ by triangle-freeness. The only way to prevent a gain is for that owner to be $dbT$. Now $dT,dV,TV$ form an ordinary contact, so $d$ is a row. For a fixed request the owner of $bT$ determines $d$ and then $cd$ determines $V$. Conversely the owner of $cV$ determines $d$ and the owner of $dT$ determines $b$. $\square$

In particular an alleged blocked mixed partner $cdV$ is impossible. The forced contact at $d$ puts it in the unblocked joint class.
