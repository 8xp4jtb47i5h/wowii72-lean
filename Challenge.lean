module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

/-!
# Written on the Wall II, Conjecture 72, is false

Written on the Wall II, Conjecture 72 (E. DeLaViña, 4 April 2004) asserts that every finite simple
connected graph `G` satisfies `tree(G) ≥ ⌈ecc_avg(G) + max_v λ(v) / 3⌉`. Here `tree(G)` is the
number of vertices of a largest induced tree, `ecc_avg(G)` is the average eccentricity, and
`λ(v)` is the independence number of the neighbourhood of `v`.

The statement below is its negation. Inside `¬ ∀ …` it reproduces the Formal Conjectures statement
`FormalConjectures/WrittenOnTheWallII/GraphConjecture72.lean` at commit
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`, whose section variables `{α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]`
become explicit binders, with `α : Type`. The definitions are copied verbatim from its
`FormalConjecturesForMathlib` library at the same commit (Copyright 2025–2026 The Formal
Conjectures Authors, Apache License 2.0). `SimpleGraph.eccent`, `SimpleGraph.indepNum` and
`SimpleGraph.IsTree` are Mathlib's.
-/

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `largestInducedTreeSize G` is the number of vertices in a largest induced subtree of `G`.
A tree is a connected acyclic graph; an induced tree is an induced subgraph that is a tree. -/
noncomputable def largestInducedTreeSize (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, s.card = n ∧ (G.induce (s : Set α)).IsTree }

/-- Independence number of the neighbourhood of `v`. -/
noncomputable def indepNeighborsCard (G : SimpleGraph α) (v : α) : ℕ :=
  (G.induce (G.neighborSet v)).indepNum

/-- The average eccentricity of a graph `G`: the mean of `G.eccent v` over all vertices,
converted to a real number. Returns 0 if the graph has no vertices. -/
noncomputable def averageEccentricity (G : SimpleGraph α) : ℝ :=
  (∑ v : α, (G.eccent v).toNat) / (Fintype.card α : ℝ)

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture72

open SimpleGraph

/--
WOWII Conjecture 72 is false: some finite simple connected graph `G` has
$\operatorname{tree}(G) < ⌈\operatorname{ecc}_{\mathrm{avg}}(G) + \max_v \lambda(v)/3⌉$.
-/
theorem conjecture72 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α) (_h : G.Connected),
      let maxL := (Finset.univ.image (fun v => indepNeighborsCard G v)).max' (by simp)
      ⌈averageEccentricity G + (maxL : ℝ) / 3⌉ ≤ (largestInducedTreeSize G : ℝ) := by
  sorry

end WrittenOnTheWallII.GraphConjecture72
