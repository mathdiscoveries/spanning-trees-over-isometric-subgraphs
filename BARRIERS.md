# Formalization Status (`SpanningTreesIsometricSubgraphsNetwork`)

**Remaining barriers: 0. No compared theorem has an external hypothesis.**

All 24 compared theorems are proved in Lean 4 without `sorry` and without `native_decide`. They use only
the axioms `propext`, `Classical.choice` and `Quot.sound`.

| # | Compared theorem | Status | Module |
|---|---|---|---|
| 1 | `extension_substitution_recovery` | proved | `Main` |
| 2 | `isometric_extension` | proved | `PartOne` |
| 3 | `shortest_path_extension` | proved | `PartOne` |
| 4 | `classes_subgraphs_and_minors` | proved | `MinorLevel` |
| 5 | `classes_not_contraction_closed` | proved | `Contraction` |
| 6 | `smallest_contraction_failures` | proved | `SmallExamples` |
| 7 | `class_stretch_bounds` | proved | `ClassStretch` |
| 8 | `stretch_minor_monotone` | proved | `StretchMinor` |
| 9 | `minor_stretch_bounds` | proved | `StretchMinor` |
| 10 | `bounded_adhesion` | proved | `Adhesion` |
| 11 | `bounded_pathwidth` | proved | `Adhesion` |
| 12 | `apex_subset_classV` | proved | `Adhesion` |
| 13 | `decorated_ladders` | proved | `Ladders` |
| 14 | `diamond_projection_stretch` | proved | `DiamondLower` |
| 15 | `routing_duality` | proved | `GraphProjections` |
| 16 | `subdivision_price_bounds` | proved | `SubdivisionPrice` |
| 17 | `four_bounded_quantities` | proved | `SubdivisionPrice` |
| 18 | `crossing_price_bounds` | proved | `Prices` |
| 19 | `class_price_bounds` | proved | `Prices` |
| 20 | `crossing_price_attained` | proved | `Prices` |
| 21 | `class_price_attained` | proved | `Prices` |
| 22 | `least_stretch_attained` | proved | `StretchFacts` |
| 23 | `diamond_height_attained` | proved | `DiamondHeight` |
| 24 | `recovery_errors_finite` | proved | `Recovery` |

## Outside the compared statements

- The constants 8001, 24003, 16002, 10^5 and 1/18 are not claimed to be optimal.
- Whether the level 2k for minors of graphs in 𝒰_k and 𝒱_k can be lowered for k ≥ 2 is not determined.
- Whether τ* is bounded by a polynomial in the pathwidth is not determined.
- The written proof bounds the price of every recovery instance by 231 + 72 log(1 + ν), where ν is the
  matching number of its crossing graph. Lean proves a logarithmic bound only for instances whose graph
  H^s is in some 𝒱_k, with a constant that depends on k. The compared theorems need no more.
- For the nested instances of Part (V) at height h the companion paper has the price bound h/5, from a
  cited projection constant. Lean proves (h - 1)/6 (`nested_price`). The compared theorems need no more.

## Antecedents

No result below is a hypothesis of a compared theorem. `README.md` lists all related works.

- **Random partitions.** The proof of “Few vertices” (Lemma 36 in the companion paper,
  Lemma 9.2 in `sources/proof.md`) uses the random order and radius of Calinescu,
  Karloff and Rabani (2005, doi:10.1137/S0097539701395978). See also Fakcharoenphol, Rao and Talwar
  (2004). Lean obtains the class-restricted crossing bound through `height_matching` and `height_log`.
- **Bounded pathwidth.** Borradaile, Chambers, Eppstein, Maxwell and Nayyeri (SWAT 2020,
  arXiv:2004.08375) conjectured that unweighted graphs of bounded pathwidth have distributions on their
  spanning trees with constant expected stretch. Let G be a finite connected loopless graph with an edge
  and with pathwidth at most p, where p ≥ 1 is an integer. By `bounded_pathwidth` and
  `least_stretch_attained`, G has for all positive edge lengths a distribution on its spanning trees
  with expected stretch at most 24003^(p-1) on each edge. Lee and Sidiropoulos (arXiv:0910.1409,
  Theorem 3.6) have random trees of bounded distortion that need not be spanning subgraphs.
- **Random cut of a tree.** Theorem 4.1 of Englert, Gupta, Krauthgamer, Räcke, Talgam-Cohen and Talwar
  (arXiv:1006.4586) yields the random cut in the proof of the extension theorem with an unspecified
  constant. Lean proves the cut that it needs by an argument of its own.
- **Disjoint paths.** The companion paper cites Menger (1927). Lean proves the case of two paths that it
  needs in `two_fans`.
- **Series-parallel expressions.** The companion paper cites Duffin (1965) for the expression of a
  nonseparable graph without K_4 minor. Lean proves the form it needs in `exists_expr`.
- **Level zero of 𝒱_k.** Theorem 5.4 of Gupta, Newman, Rabinovich and Sinclair (2004) has the constant 8
  for graphs without a K_{2,3} minor. The companion paper has a direct proof of this constant for
  expressions in which every parallel node has a leaf child, and cites the theorem beside it. Lean treats
  these expressions by an argument of its own and does not prove the constant 8.
- **Projections for diamonds.** Theorem 24 of Dilworth, Kutzarova and Ostrovskii (arXiv:2007.07949)
  has the projection constants of diamonds with two and three branches. The companion paper credits it
  and proves the lower bounds directly.
  Lean proves the smaller lower bound (h - 1)/2 for D_h (`diamond_proj_lower`), which suffices.
- **Lower bound for projections.** Lemma 6.4 of Dilworth, Kutzarova and Ostrovskii (arXiv:1807.03814)
  bounds projections onto the cycle space of the unit diamond D_n below by (2n + 1)/3. For a
  finite connected loopless graph G with an edge, this together with complementary projections,
  monotonicity under minors and λ*(G) ≥ 1 yields (1 + d(G))/4 ≤ λ*(G). Lean derives this inequality from
  `diamond_proj_lower`, monotonicity under minors and λ*(G) ≥ 1.
- **Random trees and diamonds.** The Main Theorem of Schlumprecht and Tresch (arXiv:2306.06222) and
  Corollary 10.2 of Hajiaghayi (arXiv:2611.05189) bound random tree embeddings of diamonds from below.
  With monotonicity under minors each yields one direction of `four_bounded_quantities`: bounded τ* forces
  bounded diamond height. Lean obtains it from `diamond_projection_stretch`, for spanning trees only.
- **L_1 distortion for diamonds.** Theorem 1.2 and Corollary 4.21 of Gartland and Ostrovskii
  (arXiv:2602.14852) bound the L_1 distortion of transportation cost spaces on diamond and Laakso graphs
  from below. Through the correspondence between projections and routings they give lower bounds of the
  same order for λ. Lean proves nothing about L_1 distortion.
- **Projections from random trees.** The proof of Theorem 4.9 of Schlumprecht (arXiv:2309.09313) averages
  path integrals over random trees. For spanning trees this argument gives λ*(G) ≤ τ*(G). Lean carries it
  out in `proj_of_str`.
- **Routing duality.** Theorem 3.1 of Ostrovska and Ostrovskii (arXiv:1910.03625) identifies the
  transportation cost space of a finite metric space with the quotient of the weighted sum-norm space
  on the edges of the complete graph of all pairs by its cycle space. For a weighted graph, moving the
  flow on each pair to a shortest path shows that the edges of the graph suffice. With the correspondence between projections and routings this gives the identity in
  `routing_duality`. Lean proves that identity directly.
- **Recovery model.** Hughes, *Exact integrality gap of conserved minimax rounding disaggregation on
  interval-flow accounting graphs* (doi:10.5281/zenodo.25362529), treats reports on interval sums with
  (0, n) as the only protected report. It compares integral with fractional linear estimators. For the
  cycle with unit atomic reports its Theorem 8 also shows that no nonlinear conserved estimator is
  better than the linear optimum. The theorems here compare linear with nonlinear conserved
  estimators for connected simple graphs of reports on {0, …, n} with n ≥ 2, positive half-widths and
  any protected forest of reports that contains (0, n).
