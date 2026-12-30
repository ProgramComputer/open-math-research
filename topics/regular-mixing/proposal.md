# A regular optimum for two Markov rules

Proposed proof for [#994](https://github.com/ProgramComputer/open-math-research/issues/994). This question strengthens [van der Laan, Theorem 38](https://papers.tinbergen.nl/10036.pdf#page=39). A structural conclusion is at stake. Existence of an optimum without the prescribed form is already known under these contractions.

Consider two stochastic matrices of order two whose maps on the state law have slopes of absolute value less than one. Each matrix has an arbitrary real reward vector. For every pair of rules we propose that there is a single frequency $t$ such that choosing the first rule at the increments of $\lfloor nt\rfloor$ attains the optimal limiting expected average reward from every initial probability. More strongly, the upper bound is uniform over all competing words at each horizon.

The formal statement uses full stochastic kernels. The proof reduces to two scalar affine maps with fixed points zero and one, subtracting a linear potential from the rewards. This substitution works also for coinciding fixed points. For nonnegative slopes, the cost of each finite block depends convexly on the number of occurrences of the first rule. The same regular word attains the affine lower bound at every length. A geometric estimate controls the terminal term uniformly. The supremum of the lower endpoints imposed by feasible affine bounds selects a single optimal frequency. For a negative slope, a square correction compares arbitrary gaps with repetition of a single gap. Two nonpositive slopes need only pure actions and alternation. A prefix adjustment restores the zero-phase floor convention after interchanging labels.

The separate claim about threshold feedback is outside the formal statement.
