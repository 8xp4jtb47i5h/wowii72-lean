# Written on the Wall II, Conjecture 72, is false: a Lean 4 proof

Graffiti.pc conjecture 72 from E. DeLaViña's *Written on the Wall II* asserts that every finite
simple connected graph `G` satisfies

`tree(G) ≥ ⌈ecc_avg(G) + max_v λ(v) / 3⌉`,

where `tree(G)` is the number of vertices of a largest induced tree, `ecc_avg(G)` the average
eccentricity and `λ(v)` the independence number of the neighbourhood of `v`. This repository
proves in Lean 4 that the statement of the
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures) repository
(`FormalConjectures/WrittenOnTheWallII/GraphConjecture72.lean`) is false.

## The counterexample

A graph on 19 vertices. Take two 4-cycles `c–a₁–x–a₂–c` and `c–b₁–y–b₂–c` through a common vertex
`c`, and replace `x` by a clique `Q` of 13 vertices, each adjacent to `a₁` and `a₂`.

| Quantity | Value |
|---|---|
| eccentricities | 4 on `Q` and `y`, 3 on `a₁, a₂, b₁, b₂`, 2 on `c`; sum 70 |
| `max_v λ(v)` | 4, attained at `c` by `{a₁, a₂, b₁, b₂}` |
| `tree(G)` | 5 |

So `⌈70/19 + 4/3⌉ = ⌈286/57⌉ = 6 > 5`.

J. J. Gebendorfer's manuscript
([issue #7662](https://github.com/google-deepmind/formal-conjectures/issues/7662), 28 October
2026) gives a 31-vertex counterexample. The witness here uses its idea of replacing a vertex of
maximal eccentricity by a clique of twins, which changes neither the eccentricities, nor the local
independence numbers, nor the largest induced tree. The 7-vertex core with two 4-cycles was found
by an exhaustive computer search.

An earlier Lean 4 disproof with the 31-vertex graph, by J. J. Gebendorfer, is in
[Formal Conjectures pull request #7666](https://github.com/google-deepmind/formal-conjectures/pull/7666).
This repository was written independently of it.

## The proof

1. `G` is connected: every vertex is within distance two of `c`.
2. `max_v λ(v) ≥ 4`: `{a₁, a₂, b₁, b₂}` is independent in the neighbourhood of `c`.
3. The eccentricities sum to at least 70: a distance table that changes by at most one along every
   edge bounds every distance from below, checked by `decide`.
4. `tree(G) ≤ 5`: an induced tree on at least three vertices contains at most one vertex of `Q`,
   since two of them and a third vertex span a triangle. So an induced tree on six vertices would
   contain five of the six vertices outside `Q`. Such a set contains a 4-cycle, or it misses `c`
   and is disconnected.

Only lower bounds on the eccentricities and on `max_v λ(v)` are needed.

## Searches (not formalized)

Exhaustive searches with nauty's `geng` found no counterexample on at most 11 vertices, and no
core on at most 11 vertices whose twin blow-up gives a counterexample on fewer than 19 vertices.
These searches are not part of the Lean proof.

## Repository map

- `Challenge.lean`: the statement and the definitions it uses. This is the file to audit.
  The definitions are copied verbatim from Formal Conjectures (Apache License 2.0).
- `Solution.lean`: the same declaration, proved.
- `WOWII72/Defs.lean`: the same definitions, for the proof development.
- `WOWII72/Proof.lean`: the counterexample and the proof.
- `comparator.json`: the declarations that `lake comparator` checks against `Challenge.lean`.
- `formalization.yaml`: provenance, authorship, automation and review information.

## Build and check

```bash
lake exe cache get
lake build
scripts/verify-comparator.sh
```

## Provenance

The Lean code was written by an AI agent (Claude Opus 5.5, in Claude Code) under the direction of
the maintainer. It has been checked by the Lean kernel and Comparator, not reviewed line by line
by a human. See `formalization.yaml`.

This project is prepared for the [Palomar registry](https://palomar-registry.org/); submissions go
through https://submit.palomar-registry.org/.

## Licence

Apache License 2.0. See `LICENSE`.
