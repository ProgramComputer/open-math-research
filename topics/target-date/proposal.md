# The dependence of PackFirstOrDelay on the window length

[Heinz et al., §2.1, p. 7](https://cris.maastrichtuniversity.nl/ws/files/941728/guid-b02dd819-f08f-434d-ac90-6073e7ab017f-ASSET1.0.pdf#page=8) ask whether PackFirstOrDelay improves the guarantee of two for PackTogetherOrDelay. We distinguish an absolute improvement from one depending on the common deferral time.

The [specification](lean/TargetClaim.lean) concerns a uniform constant. For each nonnegative $c<2$ the proposed proof constructs one common deferral time, an input with strictly increasing releases, and two valid assignments. The cost of PackFirstOrDelay exceeds $c$ times the cost of the comparison assignment, and therefore exceeds $c$ times the minimum cost. Daily cost is the least possible number of unit bins after arbitrary repacking.

The companion upper bounds are written arguments. Independent checks are in progress. See [issue #992](https://github.com/ProgramComputer/open-math-research/issues/992).
