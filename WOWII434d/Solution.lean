module

public import Mathlib

@[expose] public section

/-! Proof of the statement in `Challenge.lean`. The definitions below are identical copies
of those in `Challenge.lean`. -/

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

/-- `D` is independent and dominating. -/
def IsIndepDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  G.IsIndepSet D ∧ G.IsDominating D

end SimpleGraph


/-!
# Written on the Wall II, Conjecture 434d

The bound holds for the closed neighborhood of any vertex set in a graph
without isolated vertices.
-/

open SimpleGraph Finset

namespace Bound434d

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- A maximal independent extension dominates the graph. -/
lemma extend (I : Finset V) (hi : G.IsIndepSet I) :
    ∃ D : Finset V, I ⊆ D ∧ G.IsIndepDominating D := by
  classical
  let F := univ.powerset.filter fun D : Finset V => G.IsIndepSet D
  have hm : I ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hi⟩
  obtain ⟨D, hID, hD, hmax⟩ := F.exists_le_maximal hm
  have hd := (mem_filter.mp hD).2
  refine ⟨D, hID, hd, fun x => ?_⟩
  by_cases hx : x ∈ D
  · exact Or.inl hx
  right
  by_contra! hmiss
  have hnew : insert x D ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), ?_⟩
    rw [coe_insert, isIndepSet_iff, Set.pairwise_insert]
    exact ⟨hd, fun y hy _ => ⟨hmiss y hy, fun h => hmiss y hy h.symm⟩⟩
  exact hx (hmax hnew (subset_insert x D) (mem_insert_self x D))

variable [DecidableRel G.Adj]

omit [Fintype V] in
/-- Count the complement neighbors of x in D and among a disjoint family
of extra vertices, at most one of which is adjacent to x. -/
lemma count {C : Type*} [Fintype C] {D S : Finset V} {x : V}
    (hd : G.IsIndepDominating D) (hx : x ∈ D) (hs : D ⊆ S)
    (f : C → V) (hinj : Function.Injective f) (hf : ∀ i, f i ∈ S)
    (hout : ∀ i, f i ∉ D)
    (hone : ∀ i j, G.Adj x (f i) → G.Adj x (f j) → i = j) :
    G.indepDominationNumber + Fintype.card C ≤ #(S.filter (Gᶜ.Adj x)) + 2 := by
  have hmin : G.indepDominationNumber ≤ D.card := Nat.sInf_le ⟨D, hd.1, hd.2, rfl⟩
  let T := D ∪ univ.image f
  have hdis : Disjoint D (univ.image f) := by
    refine disjoint_left.mpr fun y hy h => ?_
    obtain ⟨i, _, rfl⟩ := mem_image.mp h
    exact hout i hy
  have hT : T.card = D.card + Fintype.card C := by
    unfold T
    rw [card_union_of_disjoint hdis, card_image_of_injective _ hinj, card_univ]
  have hsmall : #(T.filter (G.Adj x)) ≤ 1 := by
    have aux (y) (hy : y ∈ T.filter (G.Adj x)) : ∃ i, f i = y ∧ G.Adj x (f i) := by
      obtain ⟨hy, ha⟩ := mem_filter.mp hy
      rcases mem_union.mp hy with h | h
      · exact (hd.1 hx h ha.ne ha).elim
      obtain ⟨i, _, rfl⟩ := mem_image.mp h
      exact ⟨i, rfl, ha⟩
    refine card_le_one.mpr fun y hy z hz => ?_
    obtain ⟨i, rfl, hi⟩ := aux y hy
    obtain ⟨j, rfl, hj⟩ := aux z hz
    exact congrArg f (hone i j hi hj)
  have hsub : T.filter (fun y => ¬ G.Adj x y) ⊆ insert x (S.filter (Gᶜ.Adj x)) := by
    intro y hy
    obtain ⟨hy, ha⟩ := mem_filter.mp hy
    by_cases he : x = y
    · exact mem_insert.mpr (Or.inl he.symm)
    refine mem_insert_of_mem (mem_filter.mpr ⟨?_, (G.compl_adj x y).mpr ⟨he, ha⟩⟩)
    rcases mem_union.mp hy with h | h
    · exact hs h
    obtain ⟨i, _, rfl⟩ := mem_image.mp h
    exact hf i
  have hlarge := (card_le_card hsub).trans (card_insert_le _ _)
  have hsum := card_filter_add_card_filter_not (s := T) (G.Adj x)
  omega

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- Every component of the closed neighborhood contains an edge starting in B. -/
lemma component_edge (B : Set V) (h : ∀ x, ∃ y, G.Adj x y) :
    let N := B ∪ {v | ∃ u ∈ B, G.Adj u v}
    let H := G.induce N
    ∀ c : H.ConnectedComponent, ∃ p q : N, (p : V) ∈ B ∧ G.Adj p q ∧
      H.connectedComponentMk p = c ∧ H.connectedComponentMk q = c := by
  intro N H c
  obtain ⟨v, hv⟩ := c.nonempty_supp
  change H.connectedComponentMk v = c at hv
  obtain ⟨p, hp, hpc⟩ : ∃ p : N, (p : V) ∈ B ∧ H.connectedComponentMk p = c := by
    rcases v.property with hb | ⟨u, hu, ha⟩
    · exact ⟨v, hb, hv⟩
    let p : N := ⟨u, Or.inl hu⟩
    have he : H.Adj p v := ha
    exact ⟨p, hu, (ConnectedComponent.connectedComponentMk_eq_of_adj he).trans hv⟩
  obtain ⟨y, hy⟩ := h p
  let q : N := ⟨y, Or.inr ⟨p, hp, hy⟩⟩
  have he : H.Adj q p := hy.symm
  exact ⟨p, q, hp, hy, hpc, (ConnectedComponent.connectedComponentMk_eq_of_adj he).trans hpc⟩

/-- Choose one endpoint of each edge, switching at most one choice to the designated endpoint in B.
The union of maximal independent extensions witnesses the lower bound on
the Szekeres–Wilf number of the complement. -/
lemma bound [Nonempty V] (B : Set V) (h : ∀ x, ∃ y, G.Adj x y) :
    let N := B ∪ {v | ∃ u ∈ B, G.Adj u v}
    G.indepDominationNumber + Nat.card (G.induce N).ConnectedComponent ≤
      Gᶜ.szekeresWilfNumber + 2 := by
  classical
  intro N
  let H := G.induce N
  let C := H.ConnectedComponent
  let : Fintype C := Fintype.ofFinite C
  choose p q hp he hpc hqc using component_edge B h
  let a (j : Option C) (i : C) := if j = some i then p i else q i
  let b (j : Option C) (i : C) := if j = some i then q i else p i
  have ha (j i) : H.connectedComponentMk (a j i) = i := by
    unfold a
    split
    exacts [hpc i, hqc i]
  have hb (j i) : H.connectedComponentMk (b j i) = i := by
    unfold b
    split
    exacts [hqc i, hpc i]
  have hab (j i) : G.Adj (a j i) (b j i) := by
    unfold a b
    split
    exacts [he i, (he i).symm]
  have extensions (j : Option C) :
      ∃ D : Finset V, (∀ i, (a j i : V) ∈ D) ∧ G.IsIndepDominating D := by
    let I := univ.image fun i => (a j i : V)
    have hi : G.IsIndepSet I := by
      intro x hx y hy hne hadj
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      obtain ⟨k, _, rfl⟩ := mem_image.mp hy
      have hlink : H.Adj (a j i) (a j k) := hadj
      have hik := ConnectedComponent.connectedComponentMk_eq_of_adj hlink
      rw [ha, ha] at hik
      exact hne (congrArg (fun t => (a j t : V)) hik)
    obtain ⟨D, hID, hd⟩ := extend I hi
    exact ⟨D, fun i => hID (mem_image_of_mem _ (mem_univ i)), hd⟩
  choose D hD hd using extensions
  let S := univ.biUnion D
  have hsub (j) : D j ⊆ S := fun _ hx => mem_biUnion.mpr ⟨j, mem_univ _, hx⟩
  have hS : S.Nonempty := by
    obtain ⟨x⟩ := ‹Nonempty V›
    rcases (hd none).2 x with hx | ⟨y, hy, _⟩
    · exact ⟨x, hsub none hx⟩
    · exact ⟨y, hsub none hy⟩
  have hsw : S.inf' hS (fun x => #(S.filter (Gᶜ.Adj x))) ≤ Gᶜ.szekeresWilfNumber := by
    unfold szekeresWilfNumber
    apply le_trans _ (Finset.le_sup (b := S) (mem_powerset.mpr (subset_univ _)))
    rw [dif_pos hS]
  obtain ⟨x, hx, hmin⟩ := exists_mem_eq_inf' hS (fun x => #(S.filter (Gᶜ.Adj x)))
  rw [hmin] at hsw
  obtain ⟨j, _, hx⟩ := mem_biUnion.mp hx
  change G.indepDominationNumber + Nat.card C ≤ _
  rw [Nat.card_eq_fintype_card]
  refine le_trans ?_ (Nat.add_le_add_right hsw 2)
  apply count (hd j) hx (hsub j) (fun i => (b j i : V))
  · intro i k hik
    have heq : b j i = b j k := Subtype.ext hik
    exact (hb j i).symm.trans ((congrArg H.connectedComponentMk heq).trans (hb j k))
  · intro i
    by_cases hij : j = some i
    · simpa [a, b, hij] using hsub none (hD none i)
    · simpa [a, b, hij] using hsub (some i) (hD (some i) i)
  · intro i hi
    exact (hd j).1 (hD j i) hi (hab j i).ne (hab j i)
  · intro i k hi hk
    -- Inside N all neighbors in N belong to the same component.
    -- Outside N only the single switched edge can contribute a neighbor.
    by_cases hxn : x ∈ N
    · let y : N := ⟨x, hxn⟩
      have link (l) (hl : G.Adj x (b j l)) : H.connectedComponentMk y = l :=
        (ConnectedComponent.connectedComponentMk_eq_of_adj
          (show H.Adj y (b j l) from hl)).trans (hb j l)
      exact (link i hi).symm.trans (link k hk)
    · have only (l) (hl : G.Adj x (b j l)) : j = some l := by
        by_contra hne
        rw [show b j l = p l from if_neg hne] at hl
        exact hxn (Or.inr ⟨p l, hp l, hl.symm⟩)
      exact Option.some.inj ((only i hi).symm.trans (only k hk))

end Bound434d

namespace WrittenOnTheWallII.GraphConjecture434d

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem conjecture434d (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 3 < Fintype.card α) :
    let B := maxEccentricityVertices G
    let NB : Set α := B ∪ {v | ∃ u ∈ B, G.Adj u v}
    (G.indepDominationNumber : ℤ) ≤
      Gᶜ.szekeresWilfNumber - Nat.card (G.induce NB).ConnectedComponent + 2 := by
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hb := Bound434d.bound G.maxEccentricityVertices h.preconnected.exists_adj_of_nontrivial
  dsimp only at hb ⊢
  omega

end WrittenOnTheWallII.GraphConjecture434d
