module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

@[expose] public section

/-!
# Written on the Wall II, Conjecture 434d

For every connected simple graph $G$ on $n > 3$ vertices,
$$i(G) \le \mathrm{SW}(G^c) - c(G[N[B]]) + 2,$$
where

* $i(G)$ is the independent domination number: the minimum size of a set of vertices that is
  independent and dominating (every vertex is in the set or adjacent to a vertex of it);
* $G^c$ is the complement of $G$ and $\mathrm{SW}(H)$ is the Szekeres–Wilf number of $H$:
  the largest minimum degree of a nonempty induced subgraph of $H$ (the degeneracy);
* $B$ is the set of vertices of maximum eccentricity (the periphery) of $G$, $N[B]$ is its
  closed neighbourhood, and $c(G[N[B]])$ is the number of connected components of the subgraph
  induced by $N[B]$.

This is Conjecture 434d of E. DeLaViña's *Written on the Wall II* (conjectures of the program
Graffiti.pc, posed 8 December 2010, listed as open). The statement below is copied from
`WrittenOnTheWallII.GraphConjecture434d.conjecture434d` in `google-deepmind/formal-conjectures`.
The definitions `SimpleGraph.IsDominating`, `SimpleGraph.IsNIndepDominatingSet`,
`SimpleGraph.indepDominationNumber`, `SimpleGraph.szekeresWilfNumber` and
`SimpleGraph.maxEccentricityVertices` are copied verbatim from that repository's
`FormalConjecturesForMathlib` library so that this file imports only Mathlib.
-/

namespace SimpleGraph

variable {α : Type*} {G : SimpleGraph α} [Fintype α] [DecidableEq α]

/-- A set `D` is a dominating set for `G` if every vertex of `G` is either in
`D` or adjacent to a vertex of `D`. -/
def IsDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, v ∈ D ∨ ∃ w ∈ D, G.Adj v w

/-- `D` is an independent dominating set of `G` with exactly `n` vertices. -/
@[mk_iff]
structure IsNIndepDominatingSet (n : ℕ) (D : Finset α) : Prop where
  isIndep : G.IsIndepSet D
  isDominating : G.IsDominating D
  card_eq : D.card = n

/-- The independent domination number `i(G)`: the minimum size of an independent
dominating set. -/
noncomputable def indepDominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsNIndepDominatingSet n D}

/-- The Szekeres–Wilf number of `G`: the largest minimum degree of a nonempty induced
subgraph. It is `0` when `G` has no vertices. -/
def szekeresWilfNumber (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  Finset.univ.powerset.sup fun S =>
    if h : S.Nonempty then S.inf' h fun v => (S.filter (G.Adj v)).card else 0

/-- The set of vertices of maximum eccentricity (the periphery). -/
noncomputable def maxEccentricityVertices (G : SimpleGraph α) : Set α :=
  {v : α | G.eccent v = G.ediam}

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture434d

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/--
WOWII Conjecture 434d: for a connected graph `G` on more than three vertices,
`i(G) ≤ SW(Gᶜ) - c(G[N[B]]) + 2`, where `B` is the set of vertices of maximum eccentricity
and `N[B]` is its closed neighbourhood.
-/
theorem conjecture434d (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 3 < Fintype.card α) :
    let B := maxEccentricityVertices G
    let NB : Set α := B ∪ {v | ∃ u ∈ B, G.Adj u v}
    (G.indepDominationNumber : ℤ) ≤
      Gᶜ.szekeresWilfNumber - Nat.card (G.induce NB).ConnectedComponent + 2 := by
  sorry

end WrittenOnTheWallII.GraphConjecture434d
