# Only isolated contacts need the triangle condition

[Reviewed extension](contact-pairs-review.md) of the [proof with two matchings](obstructions/exposed-cut.md) for [Tuza issue 343](https://github.com/ProgramComputer/open-math-research/issues/343). ProgramComputer with Codex, 29 December 2026 UTC. No Lean or Rocq claim.

Keep all assumptions of that proof except the restriction on head triangles. For each active head $`a`$ consider the simple graph of ordinary contact labels at $`a`$, with exterior tips as vertices. A contact $`aRS`$ is isolated if $`RS`$ is a component by itself. Write $`abR,ahS`$ for its two owners.

**Claim.** It suffices to require that $`bh`$ be absent for each isolated contact. In particular, if there are no isolated contacts, arbitrary triangles among heads are allowed subject to independence of the active heads.

Every head triangle contains at least one column-to-column base since active heads are independent. That base is retained. Thus we only need to verify the two short exchanges underlying the vertex cut.

**First exchange.** Suppose $`abR`$ is required and $`abT`$ has $`aT`$ free. For each ordinary contact $`aRS`$ with partner $`ahS`$, the first exchange works unless $`bT`$ is owned by $`bhT`$. Indeed the only additional spoke conflict could be between $`xah`$ and $`xbd`$ with $`d=h`$. Thus this owner exists, and $`h`$ is unique. There is only one partner $`S`$ because the base $`ah`$ occurs just once. Now $`ahT`$ is also an alternate with $`aT`$ free. Applying the same reasoning to $`ahS`$ shows that its only partner is $`abR`$. Thus $`aRS`$ is isolated with $`bh`$ present, a contradiction.

**Second exchange.** Suppose $`abR`$ is required, $`abT`$ is an alternate, $`acT`$ is its row owner and $`acV`$ has $`aV`$ free. Let $`aRS`$ be any ordinary contact with partner $`ahS`$. By the first exchange, $`ab`$ and $`ah`$ are not forbidden. In particular neither $`bV`$ nor $`hV`$ is an edge. The four tips $`R,S,T,V`$ are distinct. If $`cV`$ belongs to $`ceV`$, then $`e`$ cannot equal $`b,h`$ by those missing edges, or $`a`$ by uniqueness of the base $`ac`$. If $`bT`$ belongs to $`bdT`$, then $`d\ne a`$ by base uniqueness and $`d\ne c`$ since the packing already uses $`cT`$ in $`acT`$.

Thus the second exchange works unless $`bT`$ belongs to $`bhT`$. Specifically, remove $`abR,ahS,acT`$ and any of the two auxiliary owners $`bdT,ceV`$ that occur. Insert $`aRS,xah,abT,acV`$. For the auxiliary owners use $`xbd`$ and $`xce`$ as applicable. If both occur and $`d=e`$, use $`xbd`$ and $`cdT`$ instead. The latter triangle uses the base of $`ceV`$ and the released legs $`cT,dT`$. All these edges are available. This would gain one triangle.

It follows that $`bhT`$ is an owner, and $`abR`$ has only the one ordinary contact $`aRS`$. But $`ahT`$ is itself an alternate at the same forbidden row owner $`acT`$. Interchanging $`b`$ and $`h`$ forces $`ahS`$ to have only this partner as well. Again we have an isolated contact with $`bh`$ present.

Both short exchanges now apply. The remaining cut, matching and cover arguments use independence of active heads but no further triangle restriction. This proves the claim.
