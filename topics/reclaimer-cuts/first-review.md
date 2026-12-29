# Blind mathematical and readability review of the two-pad prefix argument

**Independent agent-assisted review, 29 December 2026.** I reviewed the anonymized argument titled *Prefix schedules on two pads* (SHA-256 `4b46f3b57b5dc0d16409940e341c02aa58b1090a4dcd69f5ec62ba8c3b219310`) and the two supplied primary-source PDFs. I had no role in preparing this argument. I did not consult the research issue, authorship, other working notes or earlier assessments. No Lean or Rocq sources were submitted. This review covers the mathematical argument and its exposition only.

## Judgment

**Correction required.** The first routing instruction fails for an explicit input. Switching the order of the right machine's pads in that instruction repairs the proof. I found no further mathematical gap for the two-pad model in which each pad permits an empty or full prefix and a machine may remain idle. With that correction I judge the argument proves the factor $4/3$ for all instances under this convention. The proof allows multiple changes of direction, as the conjecture permits.

**Scope affects truth.** The printed index ranges immediately before Example 2 require a nonempty left prefix on each pad. If enforced literally, that version of the claim is false. An explicit example below also refutes requiring merely that both machines process a pile. A publication must distinguish the two readings. The submitted text leaves the definition implicit and cannot support an unqualified statement that the literal assertion has been proved.

## Comparison with the sources

Enrico Angelelli, Thomas Kalinowski, Reena Kapoor and Martin W. P. Savelsbergh, *A reclaimer scheduling problem arising in coal stockyard management*, [accepted manuscript, printed p. 15](https://ndownloader.figshare.com/files/54422627#page=16) and [arXiv:1402.4178v2, printed p. 15](https://arxiv.org/pdf/1402.4178v2#page=15), state Conjecture 1 in §5.1.2. The model appears in §§4 and 4.1, printed pp. 6–8. The accepted copy has a repository cover sheet naming the [journal article](https://doi.org/10.1007/s10951-015-0436-y). Its manuscript pages match the arXiv text. I could not check the typeset journal copy and make no claim about its precise wording.

The question compares the best contiguous makespan to the unrestricted optimum for fixed locations and arbitrary order. Each positive-length job on one of two pads needs a complete traversal at speed one in one direction by one machine. There is no simultaneous service of two jobs by one machine. Jobs on the same pad have disjoint interiors. Pad changes cost zero. The machines may wait or travel empty at speed $s\ge1$, start and finish at $0,L$ respectively, and satisfy $H_0(t)\le H_1(t)$ throughout. Equality is permitted. Both source documents allow multiple changes of direction. This differs from the contiguous unimodal schedules considered in Theorem 4. The original integral endpoints pose no problem because scaling time and distance by the same positive number preserves all speed and order conditions.

The authors write the cut indices as $j\in\lbrace 1,\ldots,n_1\rbrace$ and $j'\in\lbrace n_1+1,\ldots,n\rbrace$. Example 2 uses an empty second pad, so those indices cannot describe even that example without a convention for empty prefixes. The feasibility conditions in §4.1 do not require that each machine reclaim a pile. These facts support the inclusive cut convention. They do not prove authorial intent for a nonempty pad whose entire load goes right. State the general result with cut sizes $0\le k_i\le n_i$ where $n_i$ is the number of jobs on pad $i$, including the possibility $k_1=k_2=0$.

### A test separating the conventions

Take $L=200$, $s=20$. The first pad has $[190,199]$ and $[199,200]$. The second pad has $[189,198]$. The following breakpoints give an unrestricted schedule. All decimals are exact.

| Machine | Consecutive pairs of time and location |
| --- | --- |
| Left | $(0,0),(9.95,199),(10.95,200),(20.95,0)$ |
| Right | $(0,200),(0.55,189),(9.55,198),(9.65,200),(10.95,200),(11,199),(20,190),(20.50,200)$ |

Left serves the last job of the first pad outward. Right serves the second pad outward and the first job of the first pad inward. Extend the right path by waiting at home. At the union of the breakpoint times the gaps $H_1-H_0$ are respectively $200,178,7,7,1,0,0,171,191,200$. They are affine between breakpoints, proving nonpassing. Any nonempty left prefix on either pad requires a visit at least to $198$ and a service of length $9$. Its duration is therefore at least

$$
\frac{2\cdot198}{20}+\frac{19}{20}\cdot9
=\frac{567}{20}>\frac43\cdot\frac{419}{20}.
$$

Here $419/20$ is the displayed feasible makespan. This disproves the forced nonempty variants even with both pads populated. With empty prefixes, right alone can serve the two first-pad jobs consecutively inward and the second pad outward, returning home in $19.15$.

## Routing correction and audit

The notation below refers to the submitted argument.

1. **Error in lines 21–25.** Sending right in on Q and home on P can leave the entire charge $D$ for the return, which is missing from the proposed bound. Take $s=2$, $L=6$, P having $[0,4]$ on the left and $[4,6]$ on the right, and Q having only $[2,3]$ on the right. Before normalization, $U=4$, $V=2$, $F=6$, $G=11/2$, $N=5$, $A=2$, $B=1/2$, $D=1$. Left reaches $U$ at time $4$. Right on the stated inbound route takes only $1$ to reach $U$. With the required delay it finishes at $3+11/2=17/2$. The claimed bound is $15/2$. This refutes the given implementation of route (1).
2. **Repair.** Have right serve P inward and Q homeward, as in (2), but delay right for (1). Every right P job starts at or beyond $U$. Right reaches $U$ in $q(L-U)+D$ after departure. Delay it by the positive part of $qU+A-q(L-U)-D$. Its completion becomes exactly $\max(G,N+A+B)$. In the numerical example it starts at time $2$ and finishes at $15/2$. Before the right machine reaches $U$ it is at least as far right as left. After the left machine reaches $U$ it returns empty at speed $s$ down to $V$, so it cannot be overtaken. Thereafter it stays at or below $V$.
3. **Remaining routes.** For (2) and (3), the right homeward passage of $x$ occurs by $q(L-V)+J+x-V$, with $J=D$ or $B-b$. For (3) the Q jobs ending beyond $U$ are completed intact on the way in. The other Q jobs end before or at the first right P job, so the homeward route is monotone. If the final left outward passage at $x$ leaves at most $U-x+qU+K$ time, the sum of these bounds is $N+pd+J+K$. Delay the whole left path to finish at the maximum of that bound and the two actual path durations. Thus its outward passage at each $x$ is no earlier than the right homeward passage. Before entering $[V,U]$ the earlier left detours stay at or below $V$. After reaching $U$ left never exceeds $U$, and right never falls below $U$. This proves continuous nonpassing, including ties. The relevant event at $x=L$ is the right return to $L$, since it can wait there afterward.
4. **Short overlap.** Average the two coordination bounds before taking the maximum with the common individual bounds. Using $F+G=2q(L+d)+A+B+C+D$ gives the stated average $(F+G)/2+(1+q)d/2$. The threshold $T$ solves $(1+q)T/2=1/3$. When $d\le0$, serve one pad on each leg within each machine's own interval.

## Assignment and timing audit

**Budgets and the threshold cut.** Select one complete service per job from the reference schedule if traversals are repeated. The charged service segments on a given machine have disjoint time interiors. Its total path length covers travel to its extreme and back. Charging $q$ per unit of path length and $p$ extra per unit of selected service gives the lower bounds. The fixed classes cannot overlap, since a job meeting both definitions would have no possible owner. Sorting flexible jobs by right endpoint respects both pad orders, including an arbitrary tie between pads. If the initial right estimate already meets the threshold, use the initial cut. Otherwise the estimate just before the first crossing forces the opposite estimate below $2/3$. A jump of at most $pT$ suffices. A fixed extreme bounds $d$ directly, and the right flexible job starting at $V$ must reach at least $U$ when both extremes are flexible.

The optional one-pad and load-only arguments also work. A pivot of charge greater than $2/3$ occupies the serving machine for more than $2/3$ time. During that service the opposite machine cannot process any positive length of the relevant predecessors or successors. When comparing to the reference estimates, count only the jobs newly assigned to each machine. These observations are unnecessary for the two-pad conclusion and can be moved aside.

**A spanned overlap.** Extend both reference paths to the common horizon by waiting at home before reversing time. Right visits $V$ by continuity since $V\ge V_{\ast}$. If the left service endpoint at $U$ precedes that visit, left must have traversed $[V,U]$ in service by the visit, whether $U$ starts or ends that service. Its distance up to the visit is at least $U+d$. The remaining right distance is at least $L-V$. This gives $q(L+2d)+pd\le1$.

When both boundary jobs span the overlap, $A+B\ge2pd$, and $C+D\le p[V+(L-U)]$. Substitution gives both upper bounds in the text. For $q\ge1/2$, $qL<1/3$ gives $L+2qd\le(1/q+2)qL<4/3$. For $q<1/2$, $2q-p/q=(2q-1)(1+q)/q<0$ and the substitution of $T$ is correct. With only the fixed left jobs on the left, $F\le1$ and $F\ge2qU+p(U-V_{\ast})>2/3$, so $G<4/3$. Moving the charge $b$ to the left leaves $U$ unchanged and can only increase $V$. If $b>1/3$, the better of (2) and (3) costs at most $F+(2-F-b)/2$ in coordination time, as claimed. Reflection exchanges the machines and reverses the order within each pad.

**Long flexible job.** The original left lower bound is at least $2qw+pw=(1+q)w$ before counting other charges. The opposite crossing of the length $w$ may itself serve jobs on Q. The words “necessary empty return” should be replaced by “a second traversal costing at least $qw$,” with the extra service charges counted separately. The proof does not require that traversal to be empty. The initial Q prefix is valid because every job starting before $a$ ends before $U$ by the three class bounds. All newly left jobs end by $a$. A left excursion containing the selected service uses at least $(1+q)w$ time, during which right cannot serve any positive length below $a$. For an outward service take the first subsequent return to $a$, and for an inward one use the last prior visit to $a$. Thus $h\le H$. Moving the charge $b$ when affordable again leaves $U$ fixed. A surviving overlap then has two spanning jobs. Otherwise $F+b>4/3$ forces $G-b<2/3$.

For the excursion estimate at $x$, choose the initial right approach to $x$ if any counted service precedes the excursion, or the last departure from $x$ if all of it follows. This interval is disjoint in time from both the excursion and the service counted strictly below $x$. Its cost is at least $q(L-x)\ge q(U-x)$. Endpoints have zero service duration. The positivity hypothesis matters.

**Case $V\ge a$.** The Q-first left path adds at most $2q(V-a)=2q(w-d)\le qT$. If $h>0$, combine the excursion bound with $d>T$ to get $h+2q(V-a)\le p/3+q^2T\le1/3$. When $h=0$, $qT\le1/3$ suffices. The last left passage has tail charge $K=E$ on this path and $K=C$ on the ordinary path. Their individual bounds already hold, so one may minimize that charge separately from $J$. Bounding each minimum by its average yields

$$
N+pd+\frac{C+E+D+B-b}{2}
=\frac{F+G}{2}+d-\frac{pw+b}{2}.
$$

The lower bound $b>(1+q)d-2/3$ and $pw\ge pd$ give $pw+b>2d-2/3$, which suffices.

**Case $V<a$.** The first right Q job crosses $a$ and was originally right. It contributes positive service $z$ below $a$, separate from transferred jobs even if their positions overlap on opposite pads. Thus $H\ge qw+z$ follows directly from the excursion estimate, including when $p=0$. For the bound on $X$, choose the order of the two service endpoints by common time reversal. At the first return to $a$ after the left service endpoint at $U$, left has spent at least $q(U+w)+pw$. A descending right service cannot have started its uninterrupted final segment below $a$ before this return, because it would then keep right below left. An ascending service must wait until left has moved down by at least another $z$. The two alternatives therefore each add at least $z+q(L-V)$, giving $X\le1$.

The Q-first path incurs no detour in this case. If its combined bound is insufficient, $h>H-2z$ and $h\le p(H-qw-z)$ imply $(1+q)z>q(H+pw)$. Substituting into $H\ge qw+z$ gives $H>2qw$, hence $w<1/(1+3q)$. Together with $w>T$ this forces $q<1/3$, so $p>0$, $w>1/2$ and $pw>H$. Now

$$
(1+q)(H-h)>2q(H+pw)>4qH
$$

is equivalent at the outer endpoints to $p(H-h)>2q(H+h)$. This pays for the component loops. Each loop stops at the last Q endpoint of its component, even when a P job extends beyond $V$. No loop passes $V$ or interrupts a P job. The total extra distance is at most twice the union length. Also $E+C\le H+h$ by the reference budget. The left duration is below $4/3$, and the final passage has $K=0$. The inequality $X+\min(D,B-b)\le1+(G-b)/2<4/3$ follows. I found no uncovered case at $q=1$, ties of endpoints, empty assignments or equality in the threshold tests.

## Readability and revision recommendations

The distinction between individual path length and interference is the main insight. Lead with that explanation and a roadmap. Give the source comparison and conventions first, then define the two budgets, motivate $T$ by averaging the two coordination bounds, and explain how a long job constrains the opposite machine. Name and number the passage-time lemma, the spanning-jobs lemma, and the excursion lemma. State that $p$ multiplies a service length to give a charge, whereas $h$ already denotes a charge. Define strict straddling by $l<a<r$.

A small diagram or table with the four charges by machine and pad, plus a column for each right approach and each left tail, would clarify why those choices are independent. In particular, (1) and (2) after the correction use identical service orders and opposite choices of which start to delay. Show one component containing a P job that extends past $V$ to illustrate why the Q loop must turn early. Write “no earlier than” where equality is allowed. Spell out the initial cut, the time reversal, the distinction between extra travel and extra service, and the intermediate algebra in the last case. The one-pad digression currently interrupts the proof while adding no necessary hypothesis.

If an algorithmic guarantee is intended, the proof admits an explicit search. Enumerate the prefix sizes on both pads and both spatial orientations. For positive overlap, include corrected (1) and pair both right approaches with the ordinary and Q-first left routes, using the final left P job to define $a$. Include the component route when $V<a$. Compute each delay from actual route durations and its coordination bound. For nonpositive overlap use disjoint routes. The reference schedule is used only to prove that one candidate works. There are $O(n^2)$ cut pairs and each has constantly many routes computable by linear scans of the sorted lists, including a merge for the components. Thus $O(n^3)$ arithmetic operations suffice. This does not require optimizing arbitrary routing for a fixed assignment.

The paper should keep proof status separate from this mathematical judgment. No end-to-end formal proof, kernel replay, novelty search or journal-version comparison is certified by this report.
