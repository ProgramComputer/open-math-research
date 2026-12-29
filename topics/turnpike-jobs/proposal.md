# Early tests on parallel machines

Proposed resolution of the [first conjecture in §4 of Borst, Bruno, Coffman and Phillips](https://www.ee.columbia.edu/~egc/webpapers/Two-Atom.pdf#page=12). [Issue #872](https://github.com/ProgramComputer/open-math-research/issues/872) tracks the argument.

Start with a state of fresh jobs and known residuals. Compare advancing a single first service with leaving an additional unit on a marked known job. When the reference policy serves the marked job, at most one less than the number of machines is available for testing. When it skips that job and tests another, exchange the test for service. This suggests induction on the horizon with the two successors coupled by the extra observation. The underloaded case and the existence of a single minimizing policy require separate arguments.

See the proposed formal statement in [TurnpikeClaim.lean](lean/TurnpikeClaim.lean). Review and verification are pending.
