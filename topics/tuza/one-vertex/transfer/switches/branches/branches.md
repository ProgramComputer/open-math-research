# Paying for both ends of a path

Reviewed partial theorem for [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343). ProgramComputer with OpenAI Codex, 29 December 2026 UTC. No Lean or Rocq proof. Read the [propagation](../adjacent/propagation.md) and [path](../adjacent/paths.md) notes first.

**Theorem.** In the two-head setup of the propagation note, head girth at least six suffices for $`\tau(F+xU)\le 2q`$. In fact it suffices that the head graph have no triangles and that both conclusions of the propagation lemma hold.

The propagation lemma gives safe switches. A single spoke can pay for switching several thick owners at a common head. In a cyclic component we use the same rule even at a head with just one active slot. The new point is how to cover the remaining trees of thin owners when an extra packing triangle could use either of two opposite legs. We record both possibilities. A cycle in an auxiliary graph pays for the choices. In a tree, an incompatible chain of choices would augment the packing in $`F`$.

## 1. The initial accounts

Use the original incidence components in the path note throughout. Each owner costs one base purchase, with the safe switches allowed in exchange. Give each thin owner one extra purchase. A component with at most as many labels as owners can buy all its labels. A remaining component is called a tree. It has one more label than owners, so buying all its labels costs one extra. A tree with no weak gain needs no extra by the path lemma. The same lemma applies after we discard any choices already covered, keeping the original tree and allowing empty choice sets.

Call a thick owner a slot, its thick leg the front and its other leg the back. There are $`t`$ slots and $`t`$ extra purchases left. A back can only be used in a contact on a matching label. The two legs of a contact are at two distinct tips. A gain with $`k`$ labels uses both legs of each of the $`k-1`$ traversed thin owners. Exactly two legs remain, called ends. For a single label they belong to the same contact. Each end can be a front, a back or a free leg. In a weak gain the two ends could coincide, but only on a front. Distinct labels cannot share a back or a free leg since the matching has degree at most one at each tip.

## 2. Grow branches

Process every tree admitting a gain with no front. Choose one such gain for that tree. Call this tree a root. Its gain has at least one back, since otherwise one could replace its path owners by its contacts and increase the packing in $`F`$. Activate the one or two slots whose backs it uses. Each starts one branch of this root. The branch consists of this initial slot and all its descendants. Later we will use just one parent chain inside a branch.

Whenever an unprocessed tree admits a gain with one active front and one back, process the tree, record that gain, and activate the slot of the back as a child of the slot of the front, on the same branch. Stop when no such tree remains. Each activated slot has a matching label at its tip in the tree which activated it, since that gain used its back. Thus a new back is at a new tip. Two backs at a root also have distinct tips, since they are on different matching labels or opposite ends of one label. In particular there is only one active slot at each active tip.

Reserve a leg purchase for each inactive front. Temporarily ignore every choice touching such a front. Every remaining weak gain in an unprocessed tree has at least one active front. If it has just one, the other end is free by the stopping rule. Call it unary. If it has two, call it binary.

**Forced label observation.** A label with a surviving choice using an active front at tip $`R`$ in a different tree from the one which activated the slot has a unique remaining choice. It is ordinary because the matching label at $`R`$ belongs to the activating tree. Every original choice, even one already discarded, must use a packed leg at $`R`$. It cannot be a back. If it were thin, the owner at $`R`$ would have to see the matching label in this same tree since all thin owners of a tree have incidence degree two. Only the unique active front at $`R`$ remains. Its head determines the choice. This applies to the input of each child gain and to every active end of a remaining weak gain.

## 3. What cycles pay for

Make an undirected multigraph with three kinds of vertices.

- Include every root and every head of an active front. For each active slot put one edge from its root to its head. Keep parallel edges even if the slots belong to different branches of the same root.
- Include every unprocessed tree having a remaining weak gain. Join its vertex to a head once for each distinct forced endpoint label of its remaining weak gains at that head. This is well defined because the unique choice fixes the head, even for a singleton with two active ends. Keep parallel edges for distinct labels.

Each processed child tree belongs to the component of its root. Consider a connected component with $`r`$ roots, $`h`$ heads and $`u`$ unprocessed trees. Write $`a`$ for the number of active slots there and $`d`$ for the number of edges from heads to unprocessed trees. The available extra purchases are $`a`$, since we reserved the inactive ones separately.

If the component contains a cycle then $`a+d\ge r+h+u`$. Buy the $`h`$ spokes and switch at those heads. Thus all their active fronts are covered. All inactive fronts remain covered, using the reserved purchases where needed. Buy the labels of the $`r`$ roots. For each child tree buy all labels except the forced input label of its recorded gain. That label is covered by the front of its parent, together with the inactive purchases. In each unprocessed tree of this component buy all labels except its distinct forced endpoint labels, all now covered. Over the thin budgets the cost is at most

$$
h+r+u-d\le a.
$$

No child gains or end choices are required to coexist in this argument. Only their forced labels are used.

## 4. What a tree component requires

Now suppose the multigraph component is a tree. We seek one selected branch per root. We will leave the fronts on that branch unpaid and buy all other active fronts. If every remaining weak gain has a paid front, the path lemma covers each unprocessed tree within its thin budget. Pay for all labels in each root and each child on a selected branch. In a child on an unselected branch omit the forced input label, covered by its parent's paid front. The number of extra label purchases is exactly the number of slots on selected branches, since each contributes one initial slot per root and one slot per selected child. This fits the budget.

A unary gain forbids selecting its branch. A binary weak gain forbids selecting both incident branches. In a tree component a binary weak gain has distinct roots and is a genuine gain. Indeed, for two distinct endpoint labels it gives a walk

$$
\text{root},\ \text{head},\ \text{unprocessed tree},\ \text{head},\ \text{root}.
$$

The middle edges are distinct, so the walk has no immediate reversal. It must be a simple path. For a singleton the two slots are distinct and share the same head. They give the shorter path through that head, again with distinct roots. Moreover its label is isolated in the original thin incidence graph. Neither of its tips can have a choice using a thin owner, by the forced label observation. Thus this singleton tree can witness only this one binary constraint.

## 5. If the branch choices fail

At each root with two branches call them complementary. A root with one branch gets a formal complementary choice which is forbidden and uses no slot. Denote complementation by a bar. Make a directed graph on choices. For a binary conflict of $`A,B`$ insert the two arcs $`A\to\bar B`$ and $`B\to\bar A`$. Let $`D`$ consist of the unary-forbidden choices and all formal choices. The complementary choices of $`D`$ are mandatory.

Every directed walk of positive length projects to a walk with no immediate reversal in our tree component. At an intermediate root we enter using one branch and leave on its complement, hence use distinct slot edges. Formal choices have no outgoing arcs. In particular the directed graph is acyclic.

If there is no directed path from a mandatory choice to a forbidden choice, including paths of length zero, take the closure of the mandatory choices under these arcs. It contains no complementary pair. Otherwise a path from one mandatory choice to one member followed by the reverse complement of a path to the other member would reach a forbidden choice. Complete this closed selection to one choice per root. Among the as yet undecided choices pick a sink in their induced acyclic graph. It has no arc to an already rejected choice since the complementary arc would have selected its opposite. Add this sink and repeat. The result satisfies all constraints.

Suppose instead that such a directed path exists. It starts on the complement of some forbidden choice and ends on a forbidden choice. Include the actual unary witnesses at both ends when the forbiddance is not formal. A unary witness extends the walk from a root through a head to an unprocessed tree. These extensions are on the unused branches at the ends. Thus the full walk is still without immediate reversals, also when it passes through only one root. All roots on it are distinct and all its unprocessed witnesses are distinct. A singleton binary witness lies off the walk, but cannot recur because its one constraint would traverse its head twice. It cannot be used in any other way because its unique surviving choice uses two active fronts.

Every real branch of each visited root now has exactly one specified front on it. For each such branch follow the parent chain from that slot back to its initial slot. Take the recorded gains of all visited roots and of all child trees on those chains. Also take the binary gains on the path and the actual unary witnesses. These gains lie in distinct original trees. On each traversed slot they use the back once, in its activating gain, and the front once, in the next child gain or a path witness. No other slot is touched. There is no conflict on a free leg since its matching label is unique. Each participating label and each traversed thin owner belongs to just one original tree. A path of length zero uses a single root. It has either two actual unary witnesses, or one unary witness and a forbidden formal choice.

For example, suppose two roots each have only one branch. A single contact joining their initial fronts would rule out selecting both. But then we could lift the two root gains and that contact at the cost of just two thick owners, gaining one triangle.

To count, let $`p`$ be the number of visited roots, $`b`$ their total number of real branches and $`j`$ the number of child gains used. There are $`p-1`$ binary witnesses and $`b-2(p-1)`$ actual unary witnesses. Hence the number of gains is

$$
p+j+(p-1)+b-2(p-1)=b+j+1.
$$

Start with the original packing. Delete the $`b+j`$ traversed thick owners. Each gain replaces its traversed thin owners by one more triangle than it removes. The disjointness just checked gives a packing of $`q+1`$ in $`F`$, contrary to the hypothesis. Thus the required choices exist.

Together the components use at most $`q`$ base purchases, $`s`$ extra thin purchases and $`t`$ extra slot purchases. This proves the asserted bound since $`s+t=q`$. The argument does not cover unrestricted transfer or Tuza's full conjecture.
