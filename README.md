> **Archived, superseded by earlier work.** Luke Ivers had already published a Lean proof of Conjecture 434d in [lukeivers/wowii-lean4-proofs-wave2](https://github.com/lukeivers/wowii-lean4-proofs-wave2) on 12 December 2026, before this repository was created. We missed it in our prior-work search, so the "Prior work" section below is wrong where it says no earlier Lean result was known. The proof here was produced independently and still checks, but it is not a first result. The Palomar submission of this repository was withdrawn on 13 December 2026.

# Written on the Wall II, Conjecture 434d: independent domination, Szekeres-Wilf number of the complement and the periphery

A Lean 4 proof of Conjecture 434d of DeLaViña's Written on the Wall II (Graffiti.pc, 8 December 2010, listed as open): for every connected graph G on n > 3 vertices, i(G) <= SW(G^c) - c(G[N[B]]) + 2, where i is the independent domination number, SW(H) the Szekeres-Wilf number (degeneracy) of H, G^c the complement, B the set of vertices of maximum eccentricity and c(G[N[B]]) the number of components of the subgraph induced by the closed neighbourhood of B. The proof shows the bound for the closed neighbourhood of any vertex set in a graph without isolated vertices, by building maximal independent sets from one edge per component and counting complement neighbours.

## Files

* `WOWII434d/Challenge.lean` states the result. It imports only Mathlib. The definitions it needs are copied verbatim from `FormalConjecturesForMathlib` in [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures), and the statement is copied from `FormalConjectures/WrittenOnTheWallII/GraphConjecture434d.lean`.
* `WOWII434d/Solution.lean` contains identical copies of those definitions and the proof.
* `comparator.json` compares `WrittenOnTheWallII.GraphConjecture434d.conjecture434d` and permits only `propext`, `Quot.sound` and `Classical.choice`.
* Lean and Mathlib v4.36.0.

## Relation to the source

The statement follows the wording of Written on the Wall II (WOWII) and of the Formal Conjectures file. $N(S)$ is the set of vertices with a neighbour in $S$ (WOWII definition 46); it may meet $S$. $B$ is the set of vertices of maximum eccentricity (the periphery), and $N[B]$ is its closed neighbourhood. We know of no mismatch with the source.

## Prior work

Zixuan He's preprint *Reverse deletion bounds for independent domination* ([10.5281/zenodo.24670206](https://doi.org/10.5281/zenodo.24670206), 30 November 2026) gives informal proofs of 434d and 434e. It has no Lean formalization, and Formal Conjectures still lists both as open. We found this preprint only after the proof here was produced; the proof here does not use it and we have not checked its argument. We know of no earlier Lean proof or Palomar entry.

## Proof outline

This outline was written by the agent that produced the proof and describes the Lean proof in `Solution.lean`.

Bound434d.bound proves the inequality for any subset B of a finite nonempty
graph without isolated vertices. The conjecture takes B to be the vertices
of maximum eccentricity. Connectivity and the order bound exclude isolates.

Let k count the components of G[N[B]]. In each component i choose an edge
pᵢqᵢ with pᵢ in B. Start with all qᵢ, and also consider each single switch
from qᵢ to pᵢ. Every such choice is independent because its vertices lie in
distinct components. Extend each choice to a maximal independent set.
Each extension dominates G. Let S be the union of the extensions.

For x in S, choose an extension D containing x. The k endpoints omitted
by its initial choice are in S and outside D. At most one is adjacent to x.
If x lies in N[B], it can only meet the endpoint in its own component.
Otherwise x has no neighbor in B, and at most one omitted endpoint is a qᵢ.
Thus x has at least |D| + k - 2 complement neighbors in S. Since |D| ≥ i(G),
the minimum complement degree on S gives the required bound.

## How this was produced

The proof was found and written entirely by OpenAI Codex (model GPT-6.3 Astra) running non-interactively on the Formal Conjectures statement, as part of an experiment that runs an AI agent on open conjectures from Formal Conjectures. An AI assistant (Hermes, using Claude Opus 5.5) orchestrated the run, rebuilt and checked the result, packaged it for Palomar and wrote this README and `formalization.yaml`. The maintainer, boeingchoco, set up the experiment and decided to submit; no human has reviewed the mathematics. See `formalization.yaml` for details.

## Licence

Apache-2.0 (see `LICENSE`). The copied definitions and statement come from Formal Conjectures, which is also Apache-2.0.
