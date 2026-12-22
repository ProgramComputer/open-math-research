# Independent manuscript review of the four-edge case

Agent-assisted review on 22 December 2026. I considered the prose proof independently of the formal sources and previous reviews.

**Finding.** The component-size transfer, order reduction, two strides and four intervals give a coherent proof. The 19-state recurrence starts at length 20 and the direct checks extend it to 15. The exterior square has 105 coordinates. In the difference recurrence the final parenthesis introduces the earlier determinant at lag $106k$. Starting induction at $8+107k$ keeps this within the available range. The tests total $4\cdot105+107\cdot5+7=962$. The endpoint recurrence and increasing bounds cover both outer gaps.

I independently reconstructed 19 reachable states, the small-row determinant certificates, and the endpoint and stride-four difference signs through index 68. I checked the reduction and coverage of the large polynomial tests on paper. I did not recompute the full array of 962 tests.

**Readability.** State explicitly that an edge within a single component still increases its edge count by one. Explain that powers of the companion matrix let the proof choose the stride independently on each interval. Give the exact command for the full integer test. No mathematical objection.

## Editorial follow-up, 22 December 2026

The text now counts cycle-closing edges explicitly, explains the stride choice and gives the full checker command.

Each PDF was built in an empty directory with Tectonic 0.17.0 and inspected after rendering. The check covers missing inputs, citations, cross-references, overfull boxes and byte agreement with the reviewed copy. The review record also pins the topic documents used to compare scope. This editorial check makes no change to the formal coverage.
