# Expected welfare without a prior

[The conjecture](https://proceedings.nips.cc/paper_files/paper/2023/file/06cb881ec90a657a8f949a62f1b4ee5f-Paper-Conference.pdf#page=10) asks whether any rule improves the plurality guarantee. The answer separates three quantifiers. Each comparison uses the ratio of expectations, with the profile fixed and the utility law unknown when the alternative is chosen.

* Each plurality winner improves on $1/\min(n,m)$ at every nontrivial size. At a given level, the difference between first and second scores is the probability of just one success in $m$ independent trials. Add the probability of $m$ successes. Splitting the success probability at one half gives a positive multiple of the first score.
* Fix $n$ and let $m$ increase. Give a different candidate the first position on each ballot, put other first-place winners last and choose a common second. Rare Bernoulli utility forces a contender to have a first vote. Fair Bernoulli utility makes the ratio of each such alternative to the common second tend to $1/n$.
* With nine voters and three alternatives a deterministic rule guarantees $3/4$, and every plurality rule falls short. Four voters rank $x,y,z$ in that order, three rank $y,z,x$ and two rank $z,y,x$. At Bernoulli probability $3/5$ the ratio of $x$ to $y$ is $67/93$. At vanishing probabilities the ratio of $y$ to $x$ tends to $3/4$ and that of $z$ to $x$ tends to $1/2$. The lower guarantee is obtained from two linear tests on the first and top-two counts.

See [issue #947](https://github.com/ProgramComputer/open-math-research/issues/947). The [manuscript](paper.pdf) gives the full argument and the [verification record](verification.md) describes the formal coverage.
