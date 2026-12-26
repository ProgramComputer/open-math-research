# Review of the planar contact exclusion

**Verdict — Pass for the partial theorem.** Independent agent-assisted mathematical and readability review, 26 December 2026. I read the argument before suggesting a shorter estimate in Lemma 2, then checked the revised proof. This was an open review. There is no Lean or Rocq coverage.

I found no unresolved mathematical gap. For a fixed schedule in $[1,2]^N$ with $U>B$, an unrestricted endpoint maximizer satisfying all the suffix inequalities must have gradient rank at least three or have some $v_i>0$. This conclusion allows repeated gradients. It leaves [issue 693](https://github.com/ProgramComputer/open-math-research/issues/693) open.

## Scope and dependencies

I checked [Anonymous, version 0.1.0-candidate, §2 and Table 2, p. 4](https://zenodo.org/records/25459872/files/gradient-descent-averaging-two-steps-0.1.0-candidate.pdf#page=4) and [Conjecture 1, §15, p. 19](https://zenodo.org/records/25459872/files/gradient-descent-averaging-two-steps-0.1.0-candidate.pdf#page=19). The objective-gap part compares a fixed convex average with the actual worst endpoint over all finite dimensions. With unit radius and smoothness its normalized endpoint and benchmark are $2U$ and $2B$. The draft correctly distinguishes this from the stronger display in [Luner and Grimmer, v4, §3.2.1, p. 12](https://arxiv.org/pdf/2402.12493v4#page=12). The draft gives no improvement guarantee for the entire step range, a fixed-dimensional maximum or the gradient norm.

I compared the local copies of [the separation criterion](https://github.com/ProgramComputer/open-math-research/blob/377ea8ed922d0cae588c5256b6d6672111f3a78c/topics/gradient-averaging/summary.md), [endpoint variation](https://github.com/ProgramComputer/open-math-research/blob/377ea8ed922d0cae588c5256b6d6672111f3a78c/topics/gradient-averaging/dual/variation.md) and [terminal contact](https://github.com/ProgramComputer/open-math-research/blob/377ea8ed922d0cae588c5256b6d6672111f3a78c/topics/gradient-averaging/dual/terminal.md) with the linked commit. The SHA-256 digests match. The first result explains why excluding this particular trajectory matters. If averaging fails, the compact convex image of the unrestricted maximizing face must meet the nonnegative orthant. Otherwise separation and a uniform smoothness bound give one improving average. A low-rank constraint can destroy that convexity.

The hypotheses of the other two results apply to the same maximizing trajectory. They give strictly positive $u_i$, rank at least two, zero in the gradient affine hull, and a positive semidefinite dual form with connected support. The reduced flow has no arcs to the minimizer and no arcs out of $N$. Every finite site reaches $N$. Indeed the set of finite sites unable to reach $N$ has no outgoing arc to its complement. Balance then forbids incoming arcs, contradicting connectivity if the set is nonempty.

Flow balance changes the original sum $\sum_{i,j}\lambda_{ij}g_j\cdot(y_i-y_j)$ into $\sum_i p_i\cdot y_i-k\cdot y_N$. This gives exactly the quadratic in §1. Its start derivative is $x_0/P-\sum_i\psi_i g_i$. Thus the points lie in the gradient plane. The rescaling to unit $k$ is legitimate because $U>0$ implies $k\ne0$, the equations are homogeneous and $P$ remains fixed at the original value. The rescaled values $u_i$ scale quadratically. Contact gives $x_N^{(1)}=1+u_N$. For $i<N$, the segment formula $y_i=(1-1/h_i)x_i+x_{i+1}/h_i$ transfers the strict lower bound to the lifts. At the terminal lift only positivity is needed.

## Verification of the argument

**1. Support, ties and run derivatives.** At contacts the ordered interpolation residual equals $(g_i-g_j)\cdot y_i$. Adding the consecutive residuals gives half the difference between the two sides of the norm inequality in §1. If the norm stays constant through a change, both residuals vanish and $h_i=2$. Repeating the arriving label for one more step would move its lift by a negative multiple of that label. The previous tied label would then have strictly larger support.

For a common scalar variation of the run, internal differences are identically zero. The exit lift varies with coefficient $-R$ and every later lift with coefficient $-H$. The derivative at fixed start is

$$
-mY+Rm(G-E)+\sum_l\rho_l y_l+H\big(w_j-m(G-E)\big).
$$

The Hessian entries for the start and common run variable are $1/P$, $-\alpha$ and $2Rm-2H\sum_l\rho_l$. Eliminating the start gives $2H\alpha-P\alpha^2-2tm$. This verifies (1), including cycles of returns. A positive exit mass follows from reachability in both applications.

**2. First face and tilt.** Strict convexity of the squared norm on the supporting line places the maximal-norm label $A$ at an extreme. A tie with a different label earlier in the initial run is impossible because the later lift subtracts a positive multiple of $A$. In the equal-norm case the consecutive ties and the no-repeat argument confine all visits at that norm to the two extremes. Every lift at an interior label exposes both extremes. A path from $A$ therefore keeps $k$ on the same face.

In the strict case the transverse row and diagonal first give $tm(b+c')\ge HRb/P$ and then $c'\ge (R-t)b/(R+t)$. In particular $c\ge0$ before using the negative-tilt argument. A chord crossing the original second coordinate of $A$ from strictly below to strictly above has smaller first coordinate there than $A$, since the upper label lies strictly off the supporting line. No positive arc can traverse that chord. Exits of $A$ already stay on the face. Thus for $\sigma<0$ the path to $k$ ends between the original second coordinates of $C$ and $A$, forcing $a=\gamma$.

The revised estimate in Lemma 2 rules out a nonpositive normal lift whenever the sign condition with $S$ holds. The bound $-1+\sigma^2/4<0$ requires only $|\sigma|\le1$. For negative tilt, $y\cdot n\le0$ would force $y\cdot e>0$, so $S=A$ suffices. With $y\cdot e<0$, the lower bound $g\cdot e>-b$ follows from $x\cdot e\ge-b$. The next transverse coordinate lies between $x\cdot e$ and $b$. When $y\cdot e=0$, it is $-(h-1)x\cdot e$. Return sources are nonterminal because the reduced flow has no terminal outflow.

The normal row gives $m>H/P$. Combined with $2tm\le H^2/P$, this forces $R>t$ and yields $L-ta\ge t(R+t)a/(R-t)$. Multiplying by the lower bound on $c$ gives the determinant sign in (3). The transverse component of $Pw$ is at most $Rb-HRb/t=-R^2b/t$, as in (4).

**3. First departure.** If the first new label $D$ lies off the face, the sampled $C$ is still to come. With nonnegative tilt and $X\cdot e\ge-c$, a nonpositive normal lift would imply $0<D\cdot n<a$ and $-c<D\cdot e<0$ by positive support. This contradicts norm monotonicity. With $X\cdot e<-c$ the determinant gives $X\cdot n>a$ directly. Negative tilt uses Lemma 2. Thus support forces $D=(d,-f)$ with $d<a$ and $f>c$.

Because $\det(C,D)<0$, the point determinant cannot decrease during this run and the lift determinant is strictly positive. The lift has negative transverse coordinate by comparison with $A$. Hence $0<r'<c/a$. For any tied label of no larger norm the coefficient in $D-E=\eta(-r',-1)$ is positive, since $f-r'd>0$. The inequalities $\eta r'\le a-d\le r'(f-c)$ give $E\cdot(-r',-1)\ge c-r'a>0$. This proves (5) and the same strict estimate for the exit mean. The equal-norm tie rule excludes a later return to the label $D$. Arcs from later sites back into its run remain allowed.

Earlier exits to different labels would violate support at the final lift of $D$. The other hypotheses of (1) hold because $A$ sends only to its face and loses to $C$ at every lift of $D$. The last lift gives $X\cdot\delta=R'D\cdot\delta$. The slope bound leaves a lower bound $\eta'(R-t)Rb/t$ for $(Pw-X)\cdot\delta$. All returning lifts support $D$ over the exit mean. The projected row therefore forces $t'm'>H'R'/P$, whereas $t'\le R'$ and the diagonal in (1) give the reverse weak inequality.

**4. Terminal label and confinement.** The first new gradient on the face must be $C$, since its transverse coordinate lies in $[-c,0]$ and $C$ is sampled. An off-face tie along the first run of $C$ would strictly increase the squared norm even at $r'=c/a$. Revisits require preservation of the norm at every intervening step. The only other label at that norm that could tie with $C$ at departure is $(a,c)$ on the face. The arrival ties and no-repeat argument propagate the alternation. The resulting closed face for the flow contains $k$.

In §5 the interval permits $S=A$ or $S=C$ according to the sign of the transverse lift. The normal estimate applies to either tilt since it only requires $a=\gamma$. Within the interval the transverse lift vanishes and the next transverse point coordinate is $-(h-1)x\cdot e$. Outside it, the comparison with $C$ need not be a tie. To make the invocation of Lemma 3 explicit, for $g=(d,-f)$ off the face the determinant and support give $0<r'<c/a$ and $a-d\le r'(f-c)$. Consequently

$$
\Vert g\Vert^2-\Vert C\Vert^2
=\Vert g-C\Vert^2+2\big[c(f-c)-a(a-d)\big]>0.
$$

This excludes $g$. The update with $C$ preserves the determinant and cannot overshoot the interval from below since $h\le2$. If the trajectory ends before entry, all nonterminal labels in this part were still $C$. At entry, the sign arguments for the new normal coordinate cover both tilts. The final contradiction follows because the affine hull of the gradients lies on the line with normal coordinate $a>0$.

## Readability and checks

The opening roadmap explains why the determinant is used for one run and why flow returns matter. The distinction between the original and rotated coordinates is explicit. The revised draft explains projection, the contact reduction, and the lower bound on the transverse gradient in Lemma 2. It uses a common quadratic estimate in Lemma 2 and §5 in place of two separate slope comparisons. I checked these changes. The short norm calculation above would also help readers in §5. There is no outstanding substantive exposition objection for the research note.

I inspected the supplied checker and ran both scripts with Python 3.13.5 and assertions enabled. Both use only the standard library. From their containing directories run

~~~sh
python3 -B check_contact.py
python3 -B check_contact_review.py
~~~

The first script reproduced 240 run derivatives and minimized diagonals, 5,184 local slope comparisons and confinement counts of 630, 342 and 630 in tilt order. The local tests exercise inequalities separately. They need not assemble into complete trajectories.

My independent checker uses the original interpolation form with the minimizer included. For four steps it enumerates every consecutive nonterminal run and every simple source-to-sink path or directed cycle respecting the run's arc restrictions. It includes flows that bypass the run. For cycles the terminal demand contribution is zero. The checker tests the fixed-start derivative, the run diagonal, the mixed start entry and the minimized diagonal on coordinate directions and five step vectors. Expected output follows.

~~~text
Run and path pairs 242
Run and cycle pairs 93
Scalar probes 8780
~~~

These are algebraic regression checks. The universal assertion rests on the written argument.

**Response.** Section 5 now spells out the suggested norm calculation.

Reviewed SHA-256 digests before whitespace, status, link and explanatory edits

~~~text
1579491d8fe94937cea10eb0d83131f2673dd6a3ee2230eb42961336ba85d580  planar-contact.md
b18ba99b24e17b0e10cbfc4744dba9639eb782f06623e39584878ec45bf06a35  check_contact.py
b3efbd0f332518caf82c3b5354a1558edc9667c9576bf45013b2bc1cfc315f0f  check_contact_review.py
~~~
