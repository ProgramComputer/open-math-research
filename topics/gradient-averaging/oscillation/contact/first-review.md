# Review of the first departure in arbitrary dimension

**Verdict — Pass for the conditional partial theorem.** Independent agent-assisted mathematical and readability review, 26 December 2026. I found no mathematical gap. One test count needs a more precise label, as explained below. No Lean or Rocq verification was performed.

## Exact scope

I compared [the proposed extension](first-face.md) with [the planar argument](planar-contact.md) and its underlying [endpoint variation](https://github.com/ProgramComputer/open-math-research/blob/377ea8ed922d0cae588c5256b6d6672111f3a78c/topics/gradient-averaging/dual/variation.md) and [terminal contact results](https://github.com/ProgramComputer/open-math-research/blob/377ea8ed922d0cae588c5256b6d6672111f3a78c/topics/gradient-averaging/dual/terminal.md). The target of [issue 693](https://github.com/ProgramComputer/open-math-research/issues/693) is the objective-gap implication in [Anonymous, version 0.1.0-candidate, §15, Conjecture 1, printed p. 19](https://zenodo.org/records/25459872/files/gradient-descent-averaging-two-steps-0.1.0-candidate.pdf#page=19). It compares fixed convex averages with the actual worst final iterate over all finite dimensions.

Fix steps in $[1,2]$, an unrestricted endpoint maximizer with $U>B$, all suffix inequalities and $v_i=0$ at every finite site. For a reduced optimal dual with no returns to the first two maximal runs, the first new gradient must be among the sampled labels on the initially exposed face. There must also be at least three distinct sampled labels on that face. In particular, if exactly two tie, every reduced optimal dual must have a return into at least one of those runs. A return is a positive arc into the run from a site strictly after it. A later visit to the same gradient by itself is a different condition.

The result imposes no rank cap. It leaves open cases with returns, larger first faces and noncontact trajectories. It does not settle the averaging conjecture. Three distinct labels need not span a two-dimensional face.

## Mathematical checks

**Dimension-independent inputs.** The optimal dual supplies a positive path to $N$ from each finite site. This follows from connected support and flow balance after removing terminal outflow and returns to the minimizer. The gradients have rank at least two, their affine hull contains zero and $u_i>0$ at every finite site. Thus a first change exists and $a=A\cdot n>0$. Contact gives $(g_i-g_j)\cdot y_i\ge0$, with equality on positive arcs. This comparison extends to convex combinations of the sampled gradients. In particular $g_i$ is the unique Euclidean projection of $x_i$ onto their convex hull. These facts and the norm and tie rules in §1 of the planar proof require no restriction to a plane.

**The repeated-label row.** Vary only the trial gradients on the run together. A later target equal to $G$ on the actual trajectory stays fixed in this variation. For an exit from index $i$ write $R_i=1+\sum_{j\le b<i}h_b$. Its contribution to the fixed-start derivative, divided by its mass, is $-(x_j-R_iG)+R_i(G-g_l)$. Only exits at $r$ can contribute a nonzero second term. Indeed a different label sampled later has norm at most that of $G$, so a tie earlier in the run would strictly beat $G$ at its last lift. All exits contribute to the second derivative, including those to repeated labels.

The later lifts and terminal term contribute $H(w_j-m(G-E))$ to the derivative. The Hessian entries for the start, the mixed derivative and the common run variable are $1/P$, $-m$ and $2m\bar R$. Elimination of the start gives $2m\bar R-Pm^2$. This verifies (1) under exactly its stated arc conditions. Reachability ensures $m>0$ for each nonterminal run to which the proof applies it.

**The first row.** In the strict case $A$ never reappears, so the exit mean lies in the convex hull of $F$ and $\bar R=R$. The transverse equation forces $t>0$ and removes all components of $E$ perpendicular to $n,e$. The normal equation gives $Pm>H$. Together with $Pm\le2R$ these yield $R>t$ and $\rho\ge(R-t)/(2t)>0$. I obtained $Z=R(1-H/(Pm))>0$ and checked the two direction comparisons by expanding their numerators.

$$
Q_0M-Jq=\frac{R^2abH\rho}{Z}>0,\qquad
Jc-Q_0a=\frac{R^2ab}{Zt}\big(2t\rho-(R-t)\big)\ge0.
$$

The exit targets occur no earlier than $D$, giving $\Vert E\Vert\le\Vert D\Vert$ by convexity of the norm. Positive support gives $\Vert D\Vert<\Vert X\Vert$. If $q<c$, these inequalities imply $M>a$. The point $a n-q e$ lies between $A$ and $E$, and subtracting it from $X$ gives a positive multiple of the outward normal $n$. Projection uniqueness forces $D$ to equal that point, contradicting the norm bound. Hence $q\ge c$ and (2) implies $M>a$.

**Exclusion of an immediate departure.** If $D$ lies outside $F$, some exit target of the first run must occur after the second run, so the latter ends before $N$. The first run sends nothing to $D$. The comparison with $E$ gives $c<f<q$. If $Bd\ge M$, then $d>0$ and $Bf\ge Mf/d>Mc/a>q$, contradicting positive support. Thus $M-Bd>0$ on the second run. The comparison with $E$ now gives $q-Bf>0$, so $A$ loses to $E$ at each of these lifts. This excludes every exit to an earlier site. The no-return hypothesis excludes the remaining external finite inputs. Both conditions of (1) are therefore justified before using the second row.

I checked the orthogonal term by writing the slack in (3) as $S=q'(f-c)-M'(a-d)-R'\Vert z\Vert^2\ge0$ and setting

$$
T=\bar R'(a-d)-t'x,\qquad V=\bar R'(f-c)-t'y.
$$

Here $T\ge0$ since $x\le a-d$ and $0\le t'\le\bar R'$. The tie at the last lift and the orthogonal row give $q'V=\bar R'S+M'T\ge0$. Since $q'>0$, also $V\ge0$. This does not divide by $t'$ and includes $t'=0$. The two other row components imply

$$
Q_0(M-\bar R'a)-J(q-\bar R'c)=-Q_0T-JV\le0.
$$

The left side is strictly positive by the two numerator identities above. This checks the contradiction with arbitrary orthogonal components and with exits to repeated labels.

**Exactly two labels.** In the strict case $D=C=E$. On the run of $C$, comparison with $A$ gives $Bc\le q$, and (2) implies $M-Ba>0$. At $Bc=q$ the lift exposes only $F$. Otherwise $(q-Bc)/(M-Ba)<c/a$. Any off-face tie would have norm strictly greater than that of $C$ by the squared-norm calculation in §4. The only earlier label is $A$ and it belongs to $F$. The first change away from $C$ cannot preserve the norm, so $C$ cannot recur after its run.

In the equal-norm case the first change gives $t=1$ and $D\in F$ by the consecutive tie rule. The first row permits early exits to repeated labels. The exit mean cannot equal $A$ because $x_0=Ln+RA$ and $A$ are linearly independent. With just two labels in $F$, the first row therefore places $C$ in the plane of $n,e$, and equal norm gives $C=a n-b e$. The first arrival lift is $(L-2a)n$ with positive coefficient by support. Each further norm-preserving change must alternate the two labels. Subtraction of $A+C=2a n$ preserves the line of the lifts and positive support fixes the sign. The no-repeat rule excludes a stay after any such switch.

In both cases a positive path from the first run stays among $A,C$, so $k\in F$. Norm monotonicity now forces the entire suffix to remain among those two gradients. This contradicts the affine hull condition since $n\cdot g=a>0$ throughout.

## Readability and regression checks

The paragraph on the two direction ratios explains why a second row can obstruct departure. The explicit orthogonal component and the warning about interior labels clarify the limit of the previous planar reasoning. For clarity, define a run as a *maximal* consecutive block. At the start of §3 it would help to say explicitly that the remaining first-run target must occur after the whole second run. I found no substantive exposition gap.

I inspected [the supplied checker](check_first_face.py) and ran `python3 -B check_first_face.py` with Python 3.13.5 and assertions enabled. It uses only the standard library. The three counts were 120, 2,208 and 1,296. The first output label in the reviewed draft overstates the number with early exits. All 120 have exits to a repeated label, but $5\cdot3=15$ runs have $j=r$. Only the other 105 have an exit strictly before $r$. Use “Rows with exits to repeated labels” for the total of 120. This is a reporting correction only.

I independently expanded the two numerator identities on all 552 first-row parameter tuples of the direction test. The second numerator was zero in 138 and positive in 414. The extra four choices of the parameter replacing $\bar R'$ give the 2,208 comparisons. The tangent test covers nonzero orthogonal components at positive $t'$. The proof above also checks zero $t'$. These finite tests exercise the algebra and make no claim that the trial data are feasible extremizers.

Reviewed SHA-256 digests before any status or label edits

~~~text
e651e094d7454284cb9e38af1228abb172e24b227d7d3fecd7e997a1290c3d10  first-face.md
5eb0b582d11c182624d98f236897cbd3cd8c71e5dfa82ec48d934a30e3789ec3  check_first_face.py
~~~

**Response.** The checker and proof now label all 120 trials as rows with exits to repeated labels. The definition specifies maximal runs. Section 3 makes the timing explicit.
