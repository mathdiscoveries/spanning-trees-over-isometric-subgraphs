# How the Lean proof follows the written proof

`sources/proof.md` is the written proof. This file names, for each of its steps, the Lean theorem that proves it, or the one that takes its place. All theorems are in the namespace `SpanningTreesIsometricSubgraphsNetwork`, and the modules are in the folder of the same name.

- "Proved" means that the named theorems state the written step.
- "Replaced" means that Lean proves something else that is enough for the results. The row says what.

No theorem has a cited result as a hypothesis. The compared theorems have the constants of the statement. Several steps on the way have other constants in Lean, usually smaller ones, and the rows give them.

## Notation

| Written | Lean |
|---|---|
| "Z is a minor of G" | `IsMinor Z G`, and `Mnr 2 Z G` in the proofs |
| "Z is isomorphic to a subgraph of G" | `Mnr 1 Z G`, a minor whose branch sets have one vertex each |
| 𝒰_k, 𝒱_k | `cls false k`, `cls true k`, which unfold to `classU k`, `classV k` |
| a distribution with finitely many values | `Law`, with expectation `Law.E`; `μ.All` says that every outcome has a property |
| "(G, ℓ) has a distribution of stretch at most M" | `Str G ℓ M`: a random spanning tree with `E d_T(x, y) ≤ M ℓ_e` for every edge `e = xy`. For a finite loopless graph with positive lengths and `M ≥ 1` this is equivalent to the written phrase, by `str_of_treeLaw` and `treeLaw_of_str` |
| "there is a projection of norm at most c onto W" | `Proj W ℓ c` |
| the space S of Section 8, and H^s | `atomGrad I`, and `hs I` |
| F ≤ B, U ≤ B, "the error of z is at most B" | `FProp I B`, `UProp I B`, `Err I z B` |
| a series-parallel expression and its network | `Expr`, and `Real X G s t`: G with the terminals s, t is the network of X |

## Section 0. General facts

| Written step | Lean | Module | Status |
|---|---|---|---|
| 𝒰_k ⊆ 𝒰_{k+1}, 𝒱_k ⊆ 𝒱_{k+1}, 𝒰_k ⊆ 𝒱_k; G is in a class if and only if its blocks are | `cls_mono`, `cls_kind`, `cls_block`, `classU_zero_block`, `cls_sub`, `cls_of_blocks'` | `Levels`, `MinorLevel`, `Adhesion` | Proved. A block is a subgraph, so `cls_sub` gives one direction at every level. |
| (0.1) | `le_mul_pathDist`; for the given distribution on X, `core_dist` | `Walks`, `Extension` | Proved. `le_mul_pathDist` extends an edge bound `f(x, y) ≤ c ℓ_e` with `c ≥ 0` to `f(x, y) ≤ c d_G(x, y)` for all reachable pairs, for any function f that is at most 0 on the diagonal and satisfies the triangle inequality. This applies to the expected distance. |
| Lemma 0.1 | `str_of_blocks`, with `Str.of_split` | `Blocks` | Replaced. Lean proves the inequality that is used: for a finite loopless connected graph with positive lengths and `M ≥ 1`, stretch at most M on every block gives stretch at most M. The opposite inequality is not stated. |
| Lemma 0.2 | `str_bundle`, with `two_vertices` | `ClassStretch` | Replaced. Parallel edges need no reduction in the other steps. Only level zero of 𝒰 uses them: a graph with two vertices and at least one edge has stretch at most 1. |
| Lemma 0.3 | `exists_block_minor`, with `Split.model_side` | `Minors` | Proved. |
| Lemma 0.4 | `two_fans`, `K4_of_uncut` | `SeriesParallel` | Replaced. The lemma is used only for Theorem 4.1. Lean decomposes nonseparable graphs without K_4 minor from the top instead, applying `exists_real` to parts with the two terminal conditions `Two` and `Out`. `Two` says that after the deletion of any one vertex every other vertex of the part still reaches a terminal, and `Out` that the terminals are also connected in the host graph by an edge or through vertices outside the part. Let s and v be distinct vertices of a finite loopless graph, v reachable from s, and let every remaining vertex reach s after the deletion of any one vertex other than s. Then `two_fans` gives an edge between s and v or two disjoint connected sets of other vertices, each adjacent to both s and v. For a part of a finite loopless host graph that satisfies `Two` and `Out`, with distinct terminals that are connected in the part, `K4_of_uncut` gives a K_4 minor of the host graph if no edge joins the terminals, no other vertex of the part separates them and the vertices of the part other than the terminals are connected without the terminals. |

## Section 1. The wired-tree lemma

Lean proves the lemma by another random choice, made from the root downwards, with a conditional coin at a vertex whose pointer is not forced by the earlier choices. For a vertex at distance t from X along the pointers whose nearest descendant link to X is at distance r, the expectation of exp(t/(2r)) stays bounded. The lemma is stated inside the graph G: Y is the vertex set of a tree in G, and X is a set outside Y that is joined to Y by at least one edge. Wired distances through X appear as sums of two ways to X.

| Written step | Lean | Module | Status |
|---|---|---|---|
| Lemma 1.1 | `wired` | `Wired` | Replaced. For positive lengths the expected cost of every tree edge is at most 28 times its length, where the cost is the length of the edge if a pointer uses it, and otherwise the sum of the lengths of the ways from its two ends to X. In addition, the expected length of the way from v to X is at most 5 times the length of any edge from v to X. The written constant is 4000. |
| Lemmas 1.2, 1.3 and 1.4 | `keep_cost`, `keep_moment`, `Pointers.Good` | `Wired` | Replaced. `keep_moment` is the step that keeps the expected exponential at most `2√e`, and `keep_cost` bounds the expected cost of one tree edge by an exponential of the same kind. `Pointers.Good` says what holds for every outcome: the pointers lead to X with the stated lengths. |
| Remark 1.5 | `wired` | `Wired` | Explanation only. It is about the independence used in the written proof. The Lean proof uses conditional coins at the vertices whose pointer is not forced. |

## Section 2. Part (I)

| Written step | Lean | Module | Status |
|---|---|---|---|
| Lemma 2.1 | `extend` | `Extension` | Proved. For every outcome the tree on G is a spanning tree and its edges in E(X) are those of the tree on X. |
| Lemma 2.2 | `component_law`, with `two_ways` | `Extension` | Replaced. For one component K with a spanning-tree distribution of stretch at most M, the expected distance is at most `(28(1 + A) + A) M ℓ_e` for the edges of K and at most `(5(1 + A) + A) ℓ_e` for the edges from K to X. |
| Proof of (I) | `extend`, `Str.extend`, `isometric_extension` | `Extension`, `PartOne` | Proved. `extend` has the constant `57 A M` and a joint law whose first tree has the given distribution. `isometric_extension` states the result with 8001 A M. |
| Proof of (I), the case of a shortest path | `trail_isometric`, `Str.of_tree`, `shortest_path_extension` | `PartOne` | Proved. |

## Section 3. Network substitution

| Written step | Lean | Module | Status |
|---|---|---|---|
| Lemma 3.1 | `Paths.isometric`, `Paths.component` | `Substitution` | Replaced. Both statements are proved for a connected core Q, except that `Paths.component` gives an edge e of Q and does not say that it is the only one. This is not used. |
| Lemma 3.2 | `Paths.str_core`, with `Paths.tree` | `Substitution` | Proved. For the distances between vertices of Q `Paths.tree` states "at most" and not the equality. |
| Proposition 3.3, the estimate | `Str.substitute` | `Substitution` | Replaced. The constant is `171 A M` for A, M ≥ 1. The hypothesis on Q is stretch at most A for all positive lengths, and the hypothesis on the networks is stretch at most M for the components left by every terminal path. This is what the induction over the levels supplies. |
| Proposition 3.3, minors | `IsExpansion.core_minor` | `ClassStretch` | Replaced. Lean proves that Q is a minor of G. The graphs R_e - V(P_e) are subgraphs of G, which `str_cls` uses directly. The inequalities for d are not stated; the hypothesis "no D_{h+1} minor" is passed on instead. |
| Remark after Proposition 3.3 | `exists_unique_shortest`, with `path_unique` | `Remarks` | Proved. Every simple path is the only shortest path between its ends for suitable positive lengths. |

## Section 4. Graphs without K_4 minor

Lean replaces the pair of ranks (a_X, b_X) by one natural number, the index `idx X`. It is 0 for a leaf. At a series node it is the larger index of the two children, plus one if both have the same even index, and at a parallel node the same with odd indices. A region is the part of an expression where the index is constant.

| Written step | Lean | Module | Status |
|---|---|---|---|
| Theorem 4.1 (Duffin) | `exists_expr`, from `exists_real` | `SeriesParallel` | Proved, for a finite loopless nonseparable graph without K_4 minor and the two ends of any of its edges. The proof is a decomposition from the top and does not use Lemma 0.4. |
| Ranks and types T1 to T3, Lemma 4.2 | `Real.ter`, `Real.diamond`, with `Ter.ser₁`, `Ter.ser₂`, `Ter.mono`, `Ter.double_ser`, `Ter.double_par` | `DiamondMinors` | Replaced. If `2n ≤ idx X`, then D_n is a minor of the network of X. `Ter` is the pattern in the network that grows by one step whenever the index grows. |
| Lemma 4.3 | `region_step` | `Expressions` | Replaced. The induction runs over the index itself, one region at a time, so no depth of a region is needed. |
| Lemma 4.4 | `swapSer`, `swapPar`, `Swap.tight` | `Expressions` | Replaced. Exchange of the two children of the top node, series or parallel, keeps the laws of the type `Tight`. |
| Lemma 4.5 | `Chain.ser`, `Chain.par`, `Chain.ordinary` | `Expressions` | Replaced. The laws of the parts of smaller index, with excess h, are carried along. A region in which every series node has a child of smaller index has an ordinary law, with stretch at most h + 28. |
| Lemma 4.6 | `Pref.ser`, `Pref.par`, `Pref.ordinary` | `Expressions` | Replaced, as Lemma 4.5, for a region in which every parallel node has a child of smaller index. The bound is again h + 28. |
| Lemmas 4.7 and 4.8 | `Tight`, `Tight.ser`, `Tight.par`, `Tight.leaf` | `Expressions` | Replaced. `Tight` with excess h asks for the two states of these lemmas: a connected state with terminal distance exactly l_X and expected distances at most (h + 1) ℓ_f, and for every D > 0 a separated state with expected distances at most (h + D/l_X) ℓ_f. For positive lengths, `Tight.leaf` gives a leaf the excess 0, and `Tight.par` combines tight laws of both children with excess h into one with excess h. `Tight.ser` does the same at a series node if both children also have ordinary laws (`Ordinary`) with a common bound m such that m + 2 ≤ h. |
| Lemma 4.9 | `region_step`, `exists_laws` | `Expressions` | Replaced. One more value of the index adds 30 to the excess, so an expression with positive lengths and index at most n has tight laws with excess 30(n + 1). |
| Proposition 4.10 | `Real.tree`, `Real.cost`, `Real.str`, `str_zero`, `str_cls` | `Realization`, `ClassStretch` | Replaced. For positive lengths `Real.str` gives stretch at most `30(n + 1) + 1` if the index is at most n. `str_zero` gives `61(1 + h)` for a finite loopless nonseparable graph without K_4 minor and without D_{h+1} minor, and `str_cls` with k = 0 extends this to connected graphs. The written constant is 16002. |
| Lemma 4.12 | `Real.not_hasK4`, `Real.classV`, with `HasK4.two_sum` | `TwoSum` | Proved. `Real.not_hasK4` includes the additional edge between the terminals. |

## Section 5. Part (II)

| Written step | Lean | Module | Status |
|---|---|---|---|
| Proposition 5.1 | `str_cls`, `class_stretch_bounds` | `ClassStretch` | Proved. `str_cls` has the bounds `171^k` for 𝒰_k and `171^k · 61(1 + h)` for the graphs of 𝒱_k without D_{h+1} minor. `class_stretch_bounds` states them with 24003, 16002 and 10^5 for the supremum over all positive lengths. |
| Lemma 5.2, first sentence | `one_edge_core'`, `one_edge_core` | `Levels` | Proved. `one_edge_core` lets the paths avoid a set of edges between x and y, provided that the graph stays connected without them. |
| Lemma 5.2, second sentence | `apex_subset_classV` | `Adhesion` | Replaced. The step from B - z to B is made inside this proof, from `one_edge_core'` and `cls_sub`. |
| Proposition 5.3 | `cls_sub` | `MinorLevel` | Proved. It is the case w = 1 of `minor_level`, so subgraphs and minors have one common proof. |
| Lemma 5.4 | `IsModel.terminal₁`, `IsModel.terminal₂` | `Networks` | Proved. Lean turns a path between x and y in Z into a terminal path whose complement has Z - V(W) as a minor. |
| Proposition 5.5 | `minor_level`, with `terminals_split`, `subnet_model`, `expansion_of_two`, `net_minor`; `classes_subgraphs_and_minors` | `MinorLevel` | Proved. |
| Lemma 5.6 | `three_conn`; `one_edge_core` | `ThreeConnected`, `Levels` | Replaced. `three_conn` is the "only if" part, for a finite connected simple graph with an edge that stays connected after the deletion of any one or two vertices. Its paths avoid the edge xy, if there is one. The "if" part is not stated as an equivalence; `one_edge_core` does its work. |
| Lemma 5.7 | `classU_layered`, `box_not_mem` | `ThreeConnected`, `Contraction` | Replaced, for graphs with complete layers. A finite loopless graph with at most n + 1 vertices in each layer and edges only inside a layer or between consecutive layers is in 𝒰_n. A box with m ≥ 2 · 3^c layers of c + 2 vertices is not in 𝒱_c. |
| Lemma 5.8 | `loop_mem`, `lad_conn`, `box_conn` | `Contraction` | Replaced, for the box with n ≥ 1 layers of k + 1 vertices between two adjacent single vertices, which is in 𝒰_k for k ≥ 1. `lad_conn` and `box_conn` are the connectedness after the deletion of vertices. |
| Proposition 5.9 | `ring_escape`, `ring_not_mem`, `ring_minor`, `classes_not_contraction_closed` | `Contraction` | Replaced by other graphs, with the same conclusion for every k ≥ 1. One graph, with 8 · 3^{k-1} layers of k + 1 vertices, is in 𝒰_k and hence in 𝒱_k, and the contraction of the edge between its two single vertices is in neither class. |
| Remark 5.10 | `ring_escape` | `Contraction` | Explanation only. `ring_escape` is the corresponding step for the graphs used in Lean. |
| Lemma 5.11 | `exists_spanning_model`, `detour_far`, `detour_near`, `str_minor`, `stretch_minor_monotone` | `StretchMinor` | Proved. All contractions and deletions are treated at once: the edges inside branch sets get a small length and the edges that represent nothing a large one. |
| Corollary 5.12 | `minor_stretch_bounds`, with `Mnr.component` | `StretchMinor` | Replaced. Lean states the bounds with the constant 10^5. Those with c_1 and C_0 would follow from `stretch_minor_monotone`, `class_stretch_bounds` and `minor_level` and are not stated for minors. |
| Proposition 5.13 (i), (ii) | `small_mem_one`, `smallMinor_not_mem`, `smallMinor_minor`, `cls_mnr_one`, `small_least` | `SmallExamples`, `ThreeConnected` | Replaced. `small_mem_one` is the membership of G_7 in 𝒰_1 and of G_8 in 𝒱_1. `smallMinor_not_mem` says that the graph with two adjacent edges deleted from K_6 (from K_7) is not in 𝒰_1 (not in 𝒱_1). By `smallMinor_minor` the contraction G_7/st (G_8/st) contains this graph as a subgraph up to isomorphism, so by `cls_mnr_one` it is outside the class as well; this step is made in the proof of `small_least`. That the contraction is equal to the described graph is not stated. |
| Proposition 5.13 (iii) | `small_class_mem`, `minor_card`, `mnr_one_of_card`, `small_least`, `smallest_contraction_failures` | `SmallExamples` | Proved. |

## Section 6. Part (III)

| Written step | Lean | Module | Status |
|---|---|---|---|
| Proposition 6.1 | `Dec.sep`, `Dec.single_bag`, `Dec.terminals`, `cls_adhesion`, `bounded_adhesion` | `Adhesion` | Proved. |
| Corollary 6.2 | `classU_of_bags`, `bounded_pathwidth`; `pathwidth_real` | `Adhesion`, `Remarks` | Proved. `pathwidth_real` is the remark on real bounds p ≥ 1. |
| Proposition 6.3 | `apex_subset_classV` | `Adhesion` | Proved. |
| A vertex is a path, so 𝒢_r ⊆ 𝒫_r (before Proposition 6.4) | `apex_subset_pathDeletion` | `Remarks` | Proved. |
| The example before Proposition 6.4: Z_3 with a new vertex of degree one at each vertex | `ladder_isBlock`, `leafLadder_not_mem`, `leafLadder_round` | `Rounds` | Proved. Z_3 is a block of this graph, the graph is not in 𝒫_1, and one simultaneous round deletes all of its vertices. |
| Proposition 6.4 (i) | `ladder_expansion`, `decorated_ladders` | `Ladders` | Proved. |
| Proposition 6.4 (ii) | `ladder_real`, `decorated_ladders` | `Ladders` | Proved. The core of the expansion is a series-parallel network of index at most 2. This gives a smaller bound than the stated one, and `decorated_ladders` has the stated constants. |
| Proposition 6.4 (iii) | `over_nonsep`, `over_K4`, `path_misses`, `not_pathDeletion`, `decorated_ladders`, `ladder_not_apex` | `Ladders`, `Remarks` | Proved. `ladder_not_apex` is the statement for the classes 𝒢_r. |
| Proposition 6.4 (iv) | `rounds_contain_K4`, from `rounds_over` with `block_eq_of_link` and `link_over` | `Rounds` | Proved. `IsRound` is one simultaneous round and `IsRounds` a sequence of them. `block_eq_of_link` says that different blocks of a finite loopless graph have no common edge. |

## Section 7. Gradient projections

| Written step | Lean | Module | Status |
|---|---|---|---|
| The convention before Lemma 7.1 on graphs whose edges are all loops | `projection_loops` | `Remarks` | Proved. The zero map is the only projection onto the gradient space, and λ(G, ℓ) = 0. Graphs without edges are included. |
| Lemma 7.1 | `proj_of_str`, `projectionNorm_le_treeStretch`, `projectionNormSup_le_treeStretchSup` | `GraphProjections` | Replaced. The written lemma allows loops. For a finite connected loopless graph G with an edge and positive lengths Lean proves λ(G, ℓ) ≤ τ(G, ℓ), and hence λ*(G) ≤ τ*(G). This is the case that Proposition 7.6 needs. |
| Lemma 7.2 | `Dual`, `exists_projection`, `exists_routing`, `Dual.cost`, `Dual.ratio_le`, `Dual.bound`, `routing_duality`; `routing_one_vertex`, `projection_loops` | `GraphProjections`, `Remarks` | Replaced. `Dual` is the relation between P and Q. Every projection has a dual routing, every routing has a dual projection, and a bound for the one is a bound for the other. That the map is a bijection is not stated. For a finite loopless connected graph with at least one edge, positive lengths and any fixed orientation, `routing_duality` gives the equality of the two least values and says that both are attained. If G has only one vertex, `routing_one_vertex` says that the zero map is the only routing and that its ratio is 0, and `projection_loops` that λ(G, ℓ) = 0. |
| Lemma 7.3 (i) | `Proj.of_functionals`, `proj_simple` | `ProjectionMinors`, `Instances` | Replaced. `Proj.of_functionals` carries a projection from one system of edges to another on the same vertices. `proj_simple` is the case used in Section 8: H and H^s with unit lengths. |
| Lemma 7.3 (ii) | `proj_minor_abs`, `proj_minor`, `projectionNormSup_minor` | `ProjectionMinors` | Replaced. Lean treats a minor in one step, for finite connected graphs G and Z, where Z has no loops. The inequality λ*(Z) ≤ λ*(G) is stated for loopless G and for Z with an edge. |
| Lemma 7.4 | `pair_lower`, `proj_lower`, `diamond_potential`, `diamond_proj_lower` | `LowerBound`, `DiamondLower` | Proved. `pair_lower` and `proj_lower` are stated for any number of parallel branches, so they also serve Lemma 9.7. |
| Proposition 7.6 | `diamond_bound`, `one_le_projectionNorm`, `diamond_projection_stretch`; `projection_loops`, `height_loops` | `DiamondLower`, `GraphProjections`, `Remarks` | Proved. The last two are the remark on graphs whose edges are all loops: λ(G, ℓ) = 0 for all ℓ, and d(G) = 0. |

## Section 8. Recovery instances

| Written step | Lean | Module | Status |
|---|---|---|---|
| Lemma 8.1 (i) | `guardL_surjective`, using `forest_solve` and `intervalSum_ofPot` | `Recovery` | Proved. |
| Lemma 8.1 (ii) | `mem_atomGrad`, `proj_simple` | `Recovery`, `Instances` | Proved. |
| Lemma 8.1 (iii) | `exists_functionals` | `Recovery` | Replaced. The distance formula is not stated. Its use is that each unknown is a linear functional of the noiseless reports whose value on every admissible noise vector is at most F in absolute value. |
| Lemma 8.2 | `lower_props`, `exists_conserved` | `Recovery` | Replaced. A conserved estimator with error at most B gives F ≤ B and U ≤ B, and bounds for F and U give a conserved estimator with error at most 2F + U. The maxima themselves are not defined. |
| The remark before Lemma 8.3 on estimators with GA ≠ I | `worstError_not_exact` | `Remarks` | Proved. The worst-case error of a linear estimator that is not exact on noiseless observations is infinite. |
| Lemma 8.3 | `linear_estimator`, `price_le` | `Recovery` | Replaced. If F ≤ B, U ≤ B and there is a projection of norm at most c, then a conserved linear estimator that is exact without noise has error at most (1 + 2c)B. This gives the price bound 1 + 2c. |
| Lemma 8.4 | `proj_of_estimator`, `price_ge` | `Recovery` | Replaced. Both theorems assume that all half-widths are 1 and that every report is an atom or protected. `proj_of_estimator` turns a conserved linear estimator that is exact without noise and has error at most B into a projection onto `atomGrad I`, the gradient space of H, of norm at most B. If in addition all atoms are reports, U ≤ u, and every such projection has norm at least m, where m ≥ 0, then `price_ge` says that the price is at least m/(2 + u). F ≤ 1 is used inside its proof, and the equality F = 1 is not stated. |
| Lemma 8.5, inequalities | `SubData.proj_down`, `SubData.proj_up`, with `isSubdivision_iff` | `Subdivisions` | Replaced. Let c ≥ 0. `SubData.proj_down` turns a projection of norm at most c for G′ with unit lengths into one of norm at most c for G with the lengths m, and `SubData.proj_up` turns one of norm at most c for G with the lengths m into one of norm at most 2 + c for G′ with unit lengths. Both use `SubData`, which lists the paths of a subdivision with their lengths and allows loops in G. For loopless G, `isSubdivision_iff` says that such data exist if and only if `IsSubdivision G' G` holds. This is enough for Proposition 8.7. |
| Lemma 8.5, continuity and the supremum over integers | `exists_integer_lengths` | `SubdivisionPrice` | Replaced. Let G be a finite loopless graph with an edge and a fixed orientation, and let r ≥ 1 be such that for every r′ < r some positive lengths ℓ have λ(G, ℓ) > r′. Then there are integer lengths, all at least 2, for which every projection onto the gradient space has norm at least 7r/8. This is the loss that Lemma 8.6 allows. |
| Lemma 8.6, simple graphs | `walk_instance_simple`, with `covering_walk`, `word_uprop_two` | `Remarks` | Proved. Lean uses a closed walk through all edges in place of an Euler tour of the doubled graph. That H^s is the given graph is stated by a subdivision in which every path has one edge. |
| Lemma 8.6, subdivided graphs | `exists_word`, `word_uprop`, `exists_walk_instance`, `price_ge` | `ClosedWalks`, `WalkInstance`, `Recovery` | Proved. The instance has U ≤ 3/2, and `price_ge` then gives the factor 2/7. |
| Proposition 8.7 | `subdivision_price_bounds` | `SubdivisionPrice` | Proved. |
| Corollary 8.8 | `four_bounded_quantities` | `SubdivisionPrice` | Proved. |

## Section 9. Part (V)

For the upper bound with the matching number Lean does not bound λ(H, 1) by a logarithm for all instances. It bounds the diamond height of H^s by a logarithm, and uses that H^s is in 𝒱_k, as (V) assumes.

| Written step | Lean | Module | Status |
|---|---|---|---|
| Lemma 9.1 | `noncrossing_iff`, `noncrossing_proj` | `Noncrossing` | Replaced. The atoms are divided into classes by the smallest protected interval around them. The space S consists of the vectors whose sum over every class is 0, and for all positive lengths of the atoms there is a projection onto it with norm at most 2. The random tree is not constructed. |
| Lemmas 9.2 and 9.3 | `noncrossing_diamond`, `exists_maximal_matching`, `copies_meet`, `unguard_noncrossing`, `unmarked_minor` | `Noncrossing`, `CrossingBound` | Replaced. Without crossings H^s has no D_6 minor. If the at most 2ν intervals covered by a maximal matching are no longer protected, no crossing is left, and the old graph H^s without the vertices of these intervals is a minor of the new one. A D_{m+8} minor of H^s contains 4^m disjoint copies of D_6, each of which meets such a vertex. |
| Proposition 9.4, the logarithmic bound | `height_matching`, `height_log`, `price_upper` | `CrossingBound`, `Prices` | Replaced. If every matching of the crossing graph has at most ν edges and D_{m+8} is a minor of H^s, then 4^m ≤ 2ν. So the diamond height of H^s is at most 9 + log(1 + ν(J)) if the crossing graph is contained in J. The price bound is stated for H^s in 𝒱_k only. The written bound 231 + 72 log(1 + ν), which holds for all instances, is not proved in Lean, and (V) does not need it. |
| Proposition 9.4, last sentence | `price_height` | `CrossingBound` | Replaced, with the bound `1 + 122 · 171^k (1 + d(H^s))` for H^s in 𝒱_k. |
| Lemma 9.5 (i) | `nested`, `nested_no_atom`, `nested_matching`, `nested_adj`, `node_card`, `nested_contained` | `NestedWords`, `NestedCrossing`, `Remarks` | Proved. The definition `nested` contains the proof that B is a forest. By `nested_adj` the edges of the crossing graph correspond to the nodes, and `node_card` counts them: 5 m_h + 1 = 6^h. `nested_contained` is the use of it: a graph J with 6^h ≤ 5 ν(J) + 1 contains the crossing graph. |
| Lemma 9.5 (ii) | `nested_uprop`, `total_bound`, `price_ge` | `NestedWords`, `Recovery` | Replaced. U ≤ 2 is `nested_uprop`, and `price_ge` with u = 2 gives the bound for the price. The bound N ≤ 4 is not stated. |
| Lemma 9.6 | `nested_minor` | `NestedMinor` | Replaced. Lean writes down the branch sets of H^s in D_{2h+1} at once. The network Θ_t is not defined. |
| Lemma 9.7 | `cn_iff`, `potential_iff`, `proj_lower`, `nested_proj_lower` | `NestedProjection`, `LowerBound` | Proved. |
| Section 9.3, proof of (V) | `bare_minor`, `small_minor`, `nested_price`, `price_witness`, `crossing_price_bounds`, `class_price_bounds`, `crossing_price_attained`, `class_price_attained` | `Prices` | Proved. `bareInstance` and `smallInstance` are the two instances with two unknowns that are used when the nested words are not needed. |
| Remark 9.8 | `excluded_case`, `excluded_price` | `Remarks` | Proved. No instance is admitted, and R(𝒞, J) = 0. |

## Section 10. Facts about the definitions

| Written step | Lean | Module | Status |
|---|---|---|---|
| (F1) | `least_stretch_attained`, with `exists_str` | `StretchFacts` | Proved. That τ* is a real number follows in Lean from the bound 57^n for n vertices, not from \|V(G)\| - 1. The bound \|V(G)\| - 1 is not stated. |
| (F2) | `diamond_height_attained`, with `diamond_succ`, `diamond_card` | `DiamondHeight` | Proved. Lean bounds h by the number of vertices of G in place of the number of edges. |
| (F3) | `recovery_errors_finite`, with `exists_props`, `exists_lower` | `Recovery` | Proved. |

## Section 11. Quoted results

| Written step | Lean | Module | Status |
|---|---|---|---|
| Duffin's theorem | `exists_expr` | `SeriesParallel` | Proved in the form of Theorem 4.1. |
| Menger's theorem | `two_fans`, `minor_level` | `SeriesParallel`, `MinorLevel` | Replaced. The general theorem is neither stated nor assumed. `two_fans` is the case of two paths that Theorem 4.1 needs. `minor_level` proves Proposition 5.3 without it. |
| Finite maximality | `exists_block` | `Blocks` | Replaced. By induction on the number of vertices, `exists_block` proves that a nonseparable subgraph of a finite loopless graph lies in a block. |
| Euler's theorem | `covering_walk`, `exists_word` | `Remarks`, `ClosedWalks` | Replaced. The instances are built from closed walks that Lean constructs by induction. |
| Duality of norms | `Dual.cost`, `Dual.bound` | `GraphProjections` | Replaced by the two inequalities for a projection and its dual routing. |

## The compared theorems

`extension_substitution_recovery` in `Main` is the conjunction of the theorems of Parts (I) to (V). `Solution.lean` publicly imports the library, whose modules state and prove the 24 compared theorems with the statements of `Challenge.lean`.
