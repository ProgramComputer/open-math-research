# Independent statement review of the fixed homogeneous model

**Verdict, 29 December 2026 UTC.** The proposition `FixedArm.Separation` is sufficient to disprove the published relaxation guarantee under Assumption 1. It also specifies a stronger policy comparison for a particular optimal terminal multiplier. The all-start bound applies to every feasible stationary randomized controller and even to time-dependent Markov schedules. The separate comparison against an attainable reward of $`7/8`$ uses the prescribed start and zero terminal multiplier. I found no substantive mismatch with the source in either comparison.

This agent-assisted review compares the statement against [the prior specification](spec-review.md), written before I saw the model or the formalization. I read the two definition modules and the model note, including its outline. I did not inspect the Lean proof modules. This is a statement review and independent numerical reconstruction. It does not certify the proof, give a blind verdict, or replace an independent kernel replay.

## Checked inputs

The source is Gast and Narasimha, [COLT 2025, PMLR 291, 2326–2361](https://proceedings.mlr.press/v291/gast25a.html), [Theorem 1, §4.1, paper p. 7, (11)](https://raw.githubusercontent.com/mlresearch/v291/64bdf945f6cfa99074510575798ee2b985706172/assets/gast25a/gast25a.pdf#page=7). I used the authors’ definitions on pp. 3–7, the rounding procedure on pp. 18–19 and the dual conventions in Appendix F, pp. 30–34.

| Module | SHA-256 of source |
| --- | --- |
| [FixedModel.lean](../lean/FixedModel.lean) | `d0f9526c94e8b4bbb4c016acdeb98646fa332f548b0297b487fceeb6d0b1a90b` |
| [FixedClaim.lean](../lean/FixedClaim.lean) | `629abd240098209616edb93d0fbc1877912dc42394305785ed2c9796ac3c75b8` |

I copied only these two files to an empty directory. With the supplied mathlib search path, Lean 4.37.1, commit `6be762c4573d467cf3159beda61a8e74cc269a36`, elaborated both with warnings treated as errors. I printed the proposition and checked the implicit casts, including the real factor $`1/m`$. The following commands assume Lean and the matching mathlib modules are available, and that the two source files are in the current directory.

```sh
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -DwarningAsError=true -s 64000 -o FixedModel.olean FixedModel.lean
lean -DwarningAsError=true -s 64000 -o FixedClaim.olean FixedClaim.lean
lean -DwarningAsError=true -s 64000 --stdin <<'LEAN'
import FixedClaim
#print FixedArm.Separation
#print FixedArm.Rounded
#print FixedArm.First
#print FixedArm.Feasible
#print FixedArm.Gain
LEAN
```

## Domain and normalization

- `State`, `next`, `reward` and `kernel` match all twelve entries of the [model table](../paper.pdf#page=2). The two possible outcomes in a row have equal weight. Repeating a destination gives a deterministic transition. The kernels and rewards are independent of $`N`$, the horizon and the arm index. `Valid` checks reward bounds and stochasticity.
- `law` implements a prescribed action word in chronological order. `Mixing` runs over all ordered starting pairs and all four Boolean choices. It uses the passive word of the same length on the second start. Its lower bound and attained equality give exactly $`\rho_4=1/4`$. It imposes no assumption on feedback mixing. Starting at $`G`$ with actions $`1000`$ and comparing with passive $`D`$ attains the minimum.
- The two occupancies per state in `validStep` are $`x_i-u_i`$ and $`u_i`$. They are nonnegative, sum to one over all pairs, and have active total at most $`1/2`$. This is precisely (4), (5b) and Appendix F’s occupancy LP. The extraneous second unit simplex in (5a) would make a half-budget model infeasible. `evolve` and `pay` give the single-stage balance and objective. The equality `mass z = evolve z` in `Relaxation` means stationarity of a feasible point.
- The feasible point with half mass on each of $`(A,0)`$ and $`(B,1)`$ earns one. The second conjunct of `Relaxation` bounds the objective by one even with balance and budget dropped. Thus zero multipliers on both constraints are optimal. More explicitly, $`g=1`$, $`\nu=0`$ and $`\lambda_i=0`$ satisfy both dual inequalities at every state. Its last conjunct gives Bellman equality at each state as well. This is a valid normalized dual choice for (8) itself.
- `Plan` and `Optimal` compare real feasible plans of identical length, with no integrality imposed on the look-ahead plan. Each recursive transition enforces (7). A terminal state needs no additional condition because the transition preserves unit mass and the terminal price vanishes. The nonempty list in `First` implements the first action of a horizon of exactly $`\tau\ge1`$.

## Rounding and implementability

The source’s Algorithm 2 adjusts the control to a subvector $`v`$ with total mass $`\min(\sum u_i,\lfloor\alpha N\rfloor/N)`$. For $`N=2b`$, this total is $`\sum u_i`$. Consequently every nonnegative difference $`u_i-v_i`$ must vanish. The missing separate condition $`v_i\ge0`$ in `Rounded` is redundant here. The strict bound on the count error is equivalent for integer counts to choosing a floor or ceiling, including the uniquely forced value at an integer. `Rounded` omits Bernoulli marginal and increment-sum constraints. This enlarges the class for an upper bound. It would be insufficient to prove realizability of a general fractional action by itself.

At the specified start a fluid first action activating all $`W`$ and no $`G`$ attains one and takes the system to the stationary law above. Continue with that law for the remaining steps. Every period has reward at most one, so any optimum must attain one immediately. The other available actions at $`W,G`$ pay $`7/8`$, forcing the same first control. Both state counts are integral, and there is no choice of labels within either state. Algorithm 2 therefore realizes the unique count vector with probability one. The proposition also requires an actual feasible first action for every positive budget and horizon. Subsequent actions need only be feasible. There is a continuation even if one ignores optimization entirely, for instance perpetual passivity. Any permitted later tie breaking and rounding fit the upper bound.

## Stochastic semantics and quantifiers

`Feasible` requires total probability one, nonnegative weights, correct action length and a pathwise cap at every joint state of the prescribed size. All distributions on the finite joint action set have such a list representation. Duplicate entries just split mass. Zero-weight entries can be omitted. The support condition on the first decision therefore entails no restriction on the probability laws in the source. A fixed policy is a constant `Schedule`. A general `Schedule` may vary with time and the current joint state. It has no separate history argument. It covers the source’s stationary comparator and Algorithm 1 with any state- and time-dependent selection of optimizers and rounding laws. A claim about arbitrary histories would need the additional reduction to conditional action laws given time and current state, or a direct proof for that class.

The recursion `joint` integrates the product of independent fair draws in (1). Its unequal-length fallback branches cannot affect a feasible schedule from a valid start. The next configuration has the same number of components. `total` sums the joint-action expected reward and the expected continuation. It uses the unnormalized sum of arm rewards. In `Gain` both terms and the error tolerance are scaled by $`TN`$ as needed for (2), with $`T>0`$ and $`N>0`$ in all applications. Its non-strict tolerance for every positive real is equivalent to the ordinary limit.

The formal proposition has two logically separate comparisons.

1. **Feasible comparison.** For every positive integer $`b`$ it gives a single stationary controller before the quantifier over horizons. Its expected total equals $`7TN/8`$ at every time from the same specified start of $`b`$ arms in $`W`$ and $`b`$ in $`G`$. One such controller activates the $`G`$ arms if there are at most $`b`$, and otherwise does nothing. The invariant count conditions are $`W=b`$ and $`G+H=b`$. Every qualifying first-action implementation followed by any feasible Markov schedule has expected total at most $`3TN/4+C`$ and every gain is at most $`3/4`$. This gives a gap of at least $`1/8`$ to a feasible stationary policy for every horizon and even population. It does not identify the exact feasible optimum or prove this sharper gap for all dual choices.
2. **Relaxation comparison.** For every integer $`m\ge30000`$, take $`b=3m^2`$, hence $`N=6m^2`$. The conclusion covers every valid start and every feasible schedule with no first-action restriction. This includes any terminal multiplier choice. The formal upper bound is $`35TN/36+C`$ and every gain is strictly below the specified lower guarantee. Indeed $`\sqrt{|S|/N}=1/m`$, the rounding correction vanishes, and the coefficient is $`16(3+16)=304`$. With $`\epsilon=1/128`$ the promised bound is $`1-1/64-304/m`$. Its least margin over $`35/36`$ is $`727/360000`$ at $`m=30000`$. The horizon is immaterial. This defeats even a horizon chosen separately for each population, start and tolerance.

In both parts $`C`$ may depend on the schedule, population and start, and is independent of the averaging time. Thus the finite-time clauses imply the limsup bounds whether or not particular time-dependent schedules have limits. The proposition states implications for every putative gain. It need not assert convergence of every nonstationary schedule. For the stationary comparator the exact finite-time equality is stronger than convergence. The formal claim specializes (11) by substituting the square root and the integral budget. It does not contain a symbolic general square-root theorem or an explicit maximum over the feasible policy space. Neither is needed for this disproof.

## Independent reconstruction

Run [reproduce.py](reproduce.py) with Python 3.10 or later and ordinary assertions enabled.

```sh
python3 reproduce.py
```

I transcribed the twelve rows directly from the model table. All 576 ordered start-pair and word tests passed, including the stated minimum. The script checks the static and first-step certificates and the exact margin. It also tests an independently derived potential on every feasible vector of state and action counts in the following populations.

| $`N`$ | All vectors | Vectors supported on $`A,B,D`$ |
| ---: | ---: | ---: |
| 2 | 57 | 15 |
| 4 | 903 | 81 |
| 6 | 7,756 | 281 |
| 8 | 45,729 | 756 |
| 10 | 208,110 | 1,722 |
| Total | 262,555 | 2,855 |

The enumeration splits $`k`$ active and $`N-k`$ passive counts among the six states for each $`0\le k\le b`$. This exhausts the state-action multiplicities. Conditional successor counts depend only on those multiplicities. The two random row types give independent binomial counts. The other rows are deterministic. The script sums the exact binomial weights using integers and checks separate upper bounds of $`15/16`$ universally and $`3/4`$ on the closed subsystem. Every check passed. The stronger universal constant here is an independent mathematical diagnostic outside the stated Lean claim.

### Derivation of the diagnostic potential

Use a state letter for its arm count, and put $`s=W+G+H`$, $`q=G+H`$, $`l=A+B`$, $`N=2b`$. Write $`u`$ for the number moving from $`W,G,H`$ to $`A,B`$, and $`v`$ for the number moving from $`A,B`$ to $`D`$. Given the current state and action, $`s',l',q'`$ are deterministic. The quantity $`2s+l`$ drops by $`u+v`$. Put

$$
Z=(l+q-b)_+,\quad O=(B+G-b)_+,\quad f=2A-l-2G.
$$

Keeping a $`B`$ or $`G`$ in its respective group requires activation. Thus $`O\le u+v`$. Fresh labels give $`\mathbb E f'=-q'`$. With conditional probability at least $`2^{-N}`$ all the next $`l'+q'`$ arms needing a particular label receive $`B`$ or $`G`$, respectively. Hence $`\mathbb E[Z'-2^N O']\le0`$.

The realized total reward $`r`$ satisfies $`r\le N-(s-u)/8`$. It also satisfies $`r\le7s/8+u/8+A+b-G+u`$, since at least $`G-u`$ activations serve $`G`$ and only $`A`$ can earn passively outside the safe group. Add three copies of the first bound to one copy of the second and double. Using $`s-q=W\le q'+u`$ gives

$$
8r\le 6N+2b+s+2A-2G+3u\le15b+Z+f+q'+4u.
$$

Consequently $`F=(4+2^N)(2s+l)+Z-2^NO+f`$ satisfies $`8r+\mathbb E F'\le15b+F`$. On the closed subsystem $`s=0`$, $`r\le b+A`$ gives $`8r\le12b+4(Z+f)`$. There $`K=4(2^N l+Z-2^NO+f)`$ satisfies $`8r+\mathbb E K'\le12b+K`$. The potentials are bounded at each fixed population. Summation and division by $`8NT`$ yield the asserted diagnostic bounds. The first prescribed decision places every arm in the closed subsystem, so a single transient period cannot alter its limiting comparison.
