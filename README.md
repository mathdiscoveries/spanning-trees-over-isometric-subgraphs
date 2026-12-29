# Spanning trees over isometric subgraphs (Lean 4)

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the
> proof.

Let the components of a connected graph outside a connected isometric subgraph have random spanning
trees of bounded expected stretch. Then every random spanning tree of the subgraph extends to one of
the whole graph. Its law on the subgraph is kept exactly, and the factor lost in the stretch depends
only on the bound for the components. This package proves that theorem, together with bounds for the
expected stretch in classes of graphs, for projections onto gradient spaces, and for the price of
linearity in the recovery problem for interval sums that is defined below.

## The Setting

Graphs are finite and loopless, and parallel edges are allowed. Lengths of edges are positive real
numbers.

- **Stretch.** τ*(G) is the supremum, over all positive edge lengths, of the least stretch of a
  distribution on the spanning trees of the connected graph G. The stretch is the largest ratio,
  over the edges, of the expected tree distance of the two ends to the length of the edge, and 1 if
  there is no edge. A distribution has stretch at most `A` if this ratio is at most `A`.
- **Classes `𝒰_k` and `𝒱_k`.** 𝒰_0 is the class of graphs whose underlying simple graph is a forest,
  and 𝒱_0 the class of graphs without K_4 minor. For k ≥ 1 a graph is in 𝒰_k if each of its blocks
  is in 𝒰_(k-1) or arises from a connected graph in 𝒰_i when its edges are replaced by two-terminal
  networks that leave a graph in 𝒰_j after the vertices of any path between the terminals are
  deleted, for some i, j ≥ 0 with i + j + 1 ≤ k. The class 𝒱_k is defined in the same way from
  𝒱_(k-1), with one of the two levels i and j referring to 𝒱 and the other to 𝒰.
- **Classes `𝒢_k` and `𝒫_r`.** 𝒢_0 is the class of graphs without K_4 minor, and a graph is in 𝒢_k,
  k ≥ 1, if each of its blocks has a vertex whose deletion leaves a graph in 𝒢_(k-1). 𝒫_0 is the
  class of graphs without K_4 minor, and a graph is in 𝒫_r, r ≥ 1, if each of its blocks is in
  𝒫_(r-1) or has a simple path whose vertices can be deleted to leave a graph in 𝒫_(r-1).
- **Decorated ladders.** The decorated binary ladder Z_h has for each node u of the complete rooted
  binary tree of height h four pairwise adjacent vertices, two of which are the rail vertices of u,
  and the first (second) rail vertices of adjacent nodes are adjacent; there are no other edges.
- **Diamonds.** D_0 is an edge, D_(h+1) consists of two parallel branches of two copies of D_h in
  series, and d(G) is the largest h ≥ 1 such that D_h is a minor of the underlying simple graph of
  G, or 0 if there is none.
- **Projections.** λ(G, ℓ) is the least operator norm, for the norm max |x_e|/ℓ_e, of a linear
  projection onto the gradient space of the graph G with edge lengths ℓ, and λ*(G) is its supremum
  over all positive lengths. Both norms are 0 if G has no edge. The ratio of a linear oblivious
  routing is 0 if b = 0 is the only zero-sum demand.
- **Recovery.** A recovery instance has n ≥ 2 real unknowns, reports on interval sums that form a
  connected simple graph on {0, …, n}, a positive error half-width for each report, and a protected
  forest of reports that contains (0, n). An estimator is conserved if its interval sums over the protected
  intervals are the reported ones for every feasible observation. The price is L/N. N is the infimum
  of the worst-case error over conserved estimators, and L is the infimum over conserved linear
  estimators that are exact without noise. H^s is the underlying simple graph of the path 0, …, n of
  the atoms (r - 1, r) after the vertices of each component of the protected forest are identified.
  R_sub(G) is the supremum of the price over the instances with all half-widths 1 for which H^s is a
  subdivision of G. This supremum and those in the next entry, R(𝒞) and R(𝒞, J), are taken in
  [0, ∞], and each is 0 if there is no such instance.
- **Prices of classes.** For a class 𝒞 of graphs, d(𝒞) is the supremum of d(G) over 𝒞, and R(𝒞) is
  the supremum of the price over the instances with H^s in 𝒞. The crossing graph of an instance has
  the protected intervals other than (0, n) as vertices, and two are adjacent if their end points
  strictly alternate. For a finite simple graph J, R(𝒞, J) is the supremum of the price over the
  instances with H^s in 𝒞 whose crossing graph is isomorphic to a subgraph of J, ν(J) is the
  matching number of J, and log is the natural logarithm.

## Scope and Verified Claims

The package proves **24 of 24** compared theorems. They are stated in `Challenge.lean`, exported by
`Solution.lean` and listed in `comparator.json`. No theorem has an external hypothesis. There is no
`sorry` outside `Challenge.lean` and no `native_decide`. The only axioms are `propext`,
`Classical.choice` and `Quot.sound`. `Verify.lean` prints the axioms of 1118 declarations, and
`Sanity.lean` has 178 theorems.

1. `extension_substitution_recovery`. The whole theorem: the conjunction of the statements 2 to 21 of this list, which are Parts (I) to (V), each with its own hypotheses.
2. `isometric_extension`. Let G be a connected graph with positive edge lengths, X a connected isometric subgraph with at least one vertex, and A, M ≥ 1. Let μ_X be a distribution on the spanning trees of X of stretch at most A, and let every component of G - V(X) have a distribution on its spanning trees of stretch at most M. Then G has a distribution on its spanning trees of stretch at most 8001 A M ≤ 10^5 A M whose restriction to X has the distribution μ_X.
3. `shortest_path_extension`. Let G be a connected graph with positive edge lengths, P a shortest path in G, and M ≥ 1 such that every component of G - V(P) has a distribution on its spanning trees of stretch at most M. Then G has a distribution on its spanning trees of stretch at most 8001 M all of whose trees contain P.
4. `classes_subgraphs_and_minors`. For every k ≥ 0 the classes 𝒰_k and 𝒱_k contain every subgraph of each of their members. Every minor of a graph in 𝒰_k is in 𝒰_(2k), and every minor of a graph in 𝒱_k is in 𝒱_(2k).
5. `classes_not_contraction_closed`. For every k ≥ 1 there are a graph in 𝒰_k and an edge whose contraction gives a graph outside 𝒰_k, and the same holds for 𝒱_k. So neither class is minor-closed.
6. `smallest_contraction_failures`. The least number of vertices of a graph in 𝒰_1 that has an edge whose contraction leads out of 𝒰_1 is 7, and so is the least number of vertices of a graph in 𝒰_1 with some minor outside 𝒰_1. For 𝒱_1 both numbers are 8.
7. `class_stretch_bounds`. Let k ≥ 0 and let G be a connected graph with at least one edge. If G is in 𝒰_k, then τ*(G) ≤ 24003^k ≤ (10^5)^k. If G is in 𝒱_k, then τ*(G) ≤ 24003^k · 16002 (1 + d(G)) ≤ (10^5)^(k+1) (1 + d(G)).
8. `stretch_minor_monotone`. If a connected graph Z with at least one edge is a minor of a connected graph G, then τ*(Z) ≤ τ*(G).
9. `minor_stretch_bounds`. Let k ≥ 0 and let the connected graph Z with at least one edge be a minor of a graph G, which need not be connected. If G is in 𝒰_k, then τ*(Z) ≤ (10^5)^k. If G is in 𝒱_k, then τ*(Z) is at most the smaller of (10^5)^(k+1) (1 + d(G)) and (10^5)^(2k+1) (1 + d(Z)).
10. `bounded_adhesion`. Let i ≥ 0 and a ≥ 1 be integers, and let G have a path decomposition of adhesion at most a. The adhesion is the largest number of common elements of two consecutive bags, and 0 if there is at most one bag. If all graphs induced by the bags are in 𝒰_i, then G is in 𝒰_(i+a-1). If all of them are in 𝒱_i, then G is in 𝒱_(i+a-1).
11. `bounded_pathwidth`. A graph of pathwidth 0 is in 𝒰_0. For every integer p ≥ 1, every graph in 𝒰_(p-1) is in 𝒰_p, and every graph G of pathwidth at most p is in 𝒰_(p-1). If such a G is also connected and has at least one edge, then τ*(G) ≤ 24003^(p-1) ≤ (10^5)^p.
12. `apex_subset_classV`. 𝒢_k ⊆ 𝒱_k for every k ≥ 0.
13. `decorated_ladders`. For every h ≥ 0, Z_h is in 𝒱_1, τ*(Z_h) ≤ 8001 · 4002, d(Z_h) ≤ 4 · 8001 · 4002, and Z_h is not in 𝒫_r for any r ≥ 0 with 3r ≤ h.
14. `diamond_projection_stretch`. For every connected graph G with at least one edge, (1 + d(G))/4 ≤ λ*(G) ≤ τ*(G).
15. `routing_duality`. Let G be a connected graph with at least one edge and positive edge lengths ℓ, with any orientation. Then λ(G, ℓ) is the least operator norm of a projection onto the gradient space for this orientation, and it is the least ratio of a linear oblivious routing. Both least values are attained.
16. `subdivision_price_bounds`. For every connected graph G with at least one edge, λ*(G)/4 ≤ R_sub(G) ≤ 5 + 2λ*(G). Moreover one instance with all half-widths 1, all of whose reports are atoms (r - 1, r) or protected and for which H^s is a subdivision of G, has price at least λ*(G)/4 and at least (1 + d(G))/16.
17. `four_bounded_quantities`. Let k ≥ 0 and let 𝒦 be a nonempty collection of connected graphs in 𝒱_k, each with at least one edge. Then the suprema over 𝒦 of d, of τ*, of λ* and of R_sub are all finite or all infinite.
18. `crossing_price_bounds`. Let k ≥ 0 and let 𝒞 be a minor-closed class of graphs that is contained in 𝒱_k and contains the graph with one vertex. Let J be a finite simple graph, and let J have a vertex or 𝒞 contain a graph with at least one edge. With m = min{d(𝒞), log(1 + ν(J))}, (1 + m)/18 ≤ R(𝒞, J) ≤ (10^5)^(k+1) (1 + m).
19. `class_price_bounds`. Let k ≥ 0 and let 𝒞 be a minor-closed class of graphs that is contained in 𝒱_k and contains the graph with one vertex. Then (1 + d(𝒞))/18 ≤ R(𝒞) ≤ (10^5)^(k+1) (1 + d(𝒞)), and R(𝒞) is infinite if and only if d(𝒞) is.
20. `crossing_price_attained`. Let k ≥ 0 and let 𝒞 be a minor-closed class of graphs that is contained in 𝒱_k and contains the graph with one vertex. Let J be a finite simple graph, and let J have a vertex or 𝒞 contain a graph with at least one edge. Then one instance with all half-widths 1, all of whose reports are atoms (r - 1, r) or protected, with H^s in 𝒞 and with crossing graph isomorphic to a subgraph of J, has price at least (1 + min{d(𝒞), log(1 + ν(J))})/18. Its crossing graph is a perfect matching or has at most one vertex.
21. `class_price_attained`. Let k ≥ 0 and let 𝒞 be a minor-closed class of graphs that is contained in 𝒱_k and contains the graph with one vertex. Consider the instances with all half-widths 1, all of whose reports are atoms (r - 1, r) or protected, with H^s in 𝒞 and with a crossing graph that is a perfect matching or has at most one vertex. If d(𝒞) is finite, one of them has price at least (1 + d(𝒞))/18. If d(𝒞) is infinite, their prices are arbitrarily large.
22. `least_stretch_attained`. For a connected graph G and any positive edge lengths, some distribution on the spanning trees of G has the least stretch, and τ*(G) is a real number.
23. `diamond_height_attained`. For every graph G, d(G) is a natural number, and for h ≥ 1 the diamond D_h is a minor of the underlying simple graph of G if and only if h ≤ d(G).
24. `recovery_errors_finite`. For every recovery instance 0 < N ≤ L < ∞, so its price L/N is a real number and at least 1.

The constants 8001, 24003, 16002, 10^5 and 1/18 are not claimed to be optimal, and several proofs in
Lean pass through smaller ones.

## How the Proof Goes

- *Extension.* Each component of the graph left after deleting the isometric subgraph `X` has a
  random spanning tree. Its vertices get random pointers along tree edges or along edges to `X`,
  chosen from the root downwards. Every vertex then has a way to `X`, and an exponential moment
  controls the expected length of these ways. This gives the extension theorem with the constant 57
  in place of 8001.
- *Substitution.* Choose one shortest terminal path per network. These paths together with the
  vertices of the original graph form an isometric subgraph.
  The extension theorem gives the stretch bounds for `𝒰_k` and
  `𝒱_k` by induction over the level. At level zero each block of a graph without `K_4` minor is
  described by a series-parallel expression.
- *Projections.* Averaging path integrals over random spanning trees gives a projection onto the
  gradient space. For the diamond `D_h` with unit lengths a counting argument over addresses shows
  that every projection has norm at least `(h - 1)/2`.
- *Recovery.* The price of an instance is compared with the least norm of a projection for the graph
  `H^s`. Instances with a prescribed `H^s` come from closed walks. The large lower bounds for
  classes use nested blocks of atoms. Each block with more than one atom has two protected intervals
  that cross, and these pairs form a perfect matching in the crossing graph. For small bounds the
  proof uses two instances with two unknowns, whose crossing graphs have at most one vertex.

`sources/lean-proof.md` compares the Lean proof with the written proof step by step.

## Layout

- `Challenge.lean`, `Solution.lean`, `comparator.json`: statements, proofs and configuration for the
  comparator.
- `SpanningTreesIsometricSubgraphsNetwork/Defs.lean`: the definitions, the same as in
  `Challenge.lean`.
- `Walks.lean`, `Law.lean`, `Trees.lean`, `Wired.lean`, `Extension.lean`, `PartOne.lean`: walks,
  random spanning trees and Part (I).
- `Blocks.lean`, `Minors.lean`, `Levels.lean`, `Networks.lean`, `MinorLevel.lean`,
  `Substitution.lean`, `ClassStretch.lean`, `StretchFacts.lean`, `StretchMinor.lean`: blocks,
  minors, the classes and their stretch bounds.
- `Expressions.lean`, `Realization.lean`, `SeriesParallel.lean`, `TwoSum.lean`,
  `DiamondMinors.lean`, `DiamondHeight.lean`: graphs without `K_4` minor and diamonds.
- `ThreeConnected.lean`, `Contraction.lean`, `SmallExamples.lean`: graphs that leave the classes
  under contraction.
- `Adhesion.lean`, `Ladders.lean`: Part (III).
- `Projections.lean`, `GraphProjections.lean`, `ProjectionMinors.lean`, `LowerBound.lean`,
  `AddressWords.lean`, `DiamondLower.lean`: the projection half of Part (IV).
- `Recovery.lean`, `Instances.lean`, `Subdivisions.lean`, `ClosedWalks.lean`, `WalkInstance.lean`,
  `SubdivisionPrice.lean`: the recovery half of Part (IV).
- `Noncrossing.lean`, `CrossingBound.lean`, `NestedWords.lean`, `NestedProjection.lean`,
  `NestedCrossing.lean`, `NestedMinor.lean`, `Prices.lean`: Part (V).
- `Main.lean`, `Remarks.lean`, `Rounds.lean`: the whole theorem, and side statements of the written
  proof.
- `ExampleGraphs.lean`, `ExampleDiamond.lean`, `ExampleRecovery.lean`, `Sanity.lean`, `Verify.lean`:
  examples, tests of the hypotheses and definitions, and printed axioms.

## Prior Work and Antecedents

No statement of the works below is a hypothesis here. Those marked *adapted* contain a tool of the
written proof, or a result that yields a part of a compared theorem or a special case of one; the
entry says which part, and what Lean does and does not prove. The others give context. The search
recorded in `sources/litsearch.md` found no earlier statement of the extension theorem with the law
on the subgraph kept.

- **Richard J. Duffin** (1965), *"Topology of series-parallel networks"* (`https://doi.org/10.1016/0022-247X(65)90125-3`) — *adapted.* The paper characterizes series-parallel networks by an excluded configuration. The written proof uses it in this form: a nonseparable graph without K_4 minor is the network of a series-parallel expression between the two ends of any of its edges. The Lean theorem exists_expr proves this form for finite loopless graphs by an argument of its own and does not assume Duffin's theorem.
- **Karl Menger** (1927), *"Zur allgemeinen Kurventheorie"* (`https://doi.org/10.4064/fm-10-1-96-115`) — *adapted.* The written proof uses Menger's theorem on disjoint paths. Lean neither states nor assumes the general theorem. It proves the case of two paths that it needs, in the theorem two_fans, by an argument of its own.
- **Matthias Englert, Anupam Gupta, Robert Krauthgamer, Harald Räcke, Inbal Talgam-Cohen and Kunal Talwar** (2014), *"Vertex Sparsifiers: New Results from Old Techniques"* (`https://doi.org/10.1137/130908440`) — *adapted.* Theorem 4.1 gives random connected 0-extensions with stretch O(β log β) for β-decomposable graphs. For a tree with marked leaves as terminals this yields the random cut in the proof of isometric_extension, with an unspecified constant. It prescribes no distribution on a subgraph. Lean proves the cut that it needs by an argument of its own. The other identifier is arXiv:1006.4586.
- **Rina Dechter, Itay Meiri and Judea Pearl** (1991), *"Temporal constraint networks"* (`https://doi.org/10.1016/0004-3702(91)90006-6`) — The paper decides the consistency of difference constraints by the absence of negative cycles. It has no protected sums and no comparison of linear with nonlinear estimators.
- **Tyler B. Hughes** (2026), *"Exact Integrality Gap of Conserved Minimax Rounding Disaggregation on Interval-Flow Accounting Graphs"* (`https://doi.org/10.5281/zenodo.25362529`) — The paper treats reports on interval sums in which (0, n) is the only protected report, and half-widths may be 0. It compares the least errors of integral and fractional linear estimators. For the cycle with unit atomic reports its Theorem 8 also shows that no nonlinear conserved estimator is better than the linear optimum. The theorems here allow a protected forest and compare linear with nonlinear conserved estimators on all instances. No statement of that paper is used.
- **N. S. Bakhvalov** (1971), *"On the optimality of linear methods for operator approximation in convex classes of functions"* (`https://doi.org/10.1016/0041-5553(71)90017-6`) — A lemma, whose proof the paper takes from Smolyak's dissertation, shows that for fixed information a linear method attains the least worst-case error of one linear functional. Theorem 1 applies it to each output separately. The outputs are not tied by joint conservation equations. Read in the Russian original.
- **James R. Lee and Anastasios Sidiropoulos** (2009), *"Pathwidth, trees, and random embeddings"* (`https://arxiv.org/abs/0910.1409`) — Theorem 3.6 bounds the distortion of random tree embeddings of graphs of pathwidth k by (4k)^(k^3). The trees need not be spanning subgraphs.
- **Glencora Borradaile, Erin Wolf Chambers, David Eppstein, William Maxwell and Amir Nayyeri** (2020), *"Low-stretch spanning trees of graphs with bounded width"* (`https://arxiv.org/abs/2004.08375`) — Published in SWAT 2020, doi:10.4230/LIPIcs.SWAT.2020.15. Theorem 4.2 gives a random spanning tree with constant expected stretch on every edge for bounded bandwidth. Theorem 5.1 gives one spanning tree of constant average stretch for bounded cutwidth. The paper states the case of bounded pathwidth as a conjecture. The compared theorem bounded_pathwidth gives a bound of that kind. The conjecture is about simple unweighted graphs, which the theorem includes.
- **Qingyun Chen, Bundit Laekhanukit, Chao Liao and Yuhao Zhang** (2022), *"Survivable Network Design Revisited: Group-Connectivity"* (`https://arxiv.org/abs/2204.13648`) — Published in FOCS 2022, doi:10.1109/FOCS54457.2022.00033. Theorem 3 has an approximation ratio for network design on graphs of bounded pathwidth, bandwidth or cutwidth, and refers to Borradaile et al. for these classes. It gives no proof of a stretch bound for bounded pathwidth, which Borradaile et al. state as a conjecture.
- **Stephen J. Dilworth, Denka Kutzarova and Mikhail I. Ostrovskii** (2018), *"Lipschitz free spaces on finite metric spaces"* (`https://arxiv.org/abs/1807.03814`) — *adapted.* Lemma 6.4 and Theorem 6.5 bound every projection onto the cycle space of the unit diamond D_n below by (2n+1)/3. For a finite connected loopless graph G with an edge, this together with complementary projections, monotonicity under minors and λ*(G) ≥ 1 yields the first inequality of diamond_projection_stretch, (1 + d(G))/4 ≤ λ*(G). Lean proves that inequality by an argument of its own, from the weaker bound (h - 1)/2 for D_h, and does not prove the bound (2n+1)/3.
- **Thomas Schlumprecht** (2023), *"Transportation cost spaces and their embeddings into L_1, a Survey"* (`https://arxiv.org/abs/2309.09313`) — *adapted.* Theorem 4.9 turns a stochastic embedding into geodesic trees of distortion D into a linear extension operator of norm at most 8D. The factor 8 comes from Theorem 4.3 there, which removes extra vertices from the trees. The averaging of path integrals after it has factor 1. Spanning trees have no extra vertices, and for them this averaging, as in the Lean theorem proj_of_str, gives the second inequality of diamond_projection_stretch, λ*(G) ≤ τ*(G).
- **Ittai Abraham, Arnold Filtser, Anupam Gupta and Ofer Neiman** (2017), *"Metric Embedding via Shortest Path Decompositions"* (`https://arxiv.org/abs/1708.04073`) — The paper embeds graphs of bounded pathwidth in l_p. It does not choose spanning trees. Only the abstract was read.
- **Stephen J. Dilworth, Denka Kutzarova and Mikhail I. Ostrovskii** (2023), *"Cycle spaces: invariant projections and applications to transportation cost"* (`https://arxiv.org/abs/2305.12582`) — The paper computes the norm of the orthogonal cut projection on the Hamming cube with unit lengths. It is one projection on one family of graphs.
- **Anupam Gupta, Ilan Newman, Yuri Rabinovich and Alistair Sinclair** (2004), *"Cuts, Trees and ℓ1-Embeddings of Graphs"* (`https://doi.org/10.1007/s00493-004-0015-x`) — *adapted.* Theorem 5.4 gives random subtrees of distortion at most 8 for connected graphs without a K_{2,3} minor. Theorem 5.6 gives an infinite series-parallel family on which every random embedding into dominating tree metrics incurs distortion Ω(log n), where n is the number of vertices. The case k = 0 of class_stretch_bounds treats all connected graphs without K_4 minor that have an edge, with the bound 16002 (1 + d(G)). The companion paper has its own proof of the constant 8 for the graphs that it needs there and cites Theorem 5.4 beside it. Lean argues in another way and proves neither the constant 8 nor Theorem 5.6.
- **Yuval Emek and David Peleg** (2009), *"A Tight Upper Bound on the Probabilistic Embedding of Series-Parallel Graphs"* (`https://doi.org/10.1137/090745441`) — Random spanning trees with logarithmic distortion for unweighted series-parallel graphs. The bound is in terms of the size of the graph. Only the abstract was read.
- **Amit Chakrabarti, Alexander Jaffe, James R. Lee and Justin Vincent** (2008), *"Embeddings of Topological Graphs: Lossy Invariants, Linearization, and 2-Sums"* (`https://doi.org/10.1109/focs.2008.79`) — The paper turns lower bounds for the distortion of subdivisions into lower bounds for random tree embeddings of families built by 2-sums.
- **Thomas Schlumprecht and Garrett Tresch** (2023), *"Stochastic Embeddings of Graphs into Trees"* (`https://arxiv.org/abs/2306.06222`) — *adapted.* The Main Theorem includes that the distortion of random embeddings of the uniform diamond D_h into trees has order h. With monotonicity under minors this yields one direction of four_bounded_quantities: bounded τ* forces bounded diamond height. Lean obtains that direction from diamond_projection_stretch, for spanning trees only, and proves no bound for other tree embeddings.
- **Rubén Medina and Garrett Tresch** (2025), *"Transportation cost spaces and stochastic trees"* (`https://arxiv.org/abs/2501.08656`) — Theorem 4.2 bounds the Banach-Mazur distance and stochastic l_1^N-distortion of the transportation cost space of the k-th Laakso graph by 8k (d_1(L_k) <= sd_1(L_k) <= 8k), not its stochastic tree distortion.
- **Chandra Chekuri, Anupam Gupta, Ilan Newman, Yuri Rabinovich and Alistair Sinclair** (2006), *"Embedding k-Outerplanar Graphs into l1"* (`https://doi.org/10.1137/S0895480102417379`) — Approximates k-outerplanar graphs, for each fixed k, by random tree metrics with constant distortion. Only the abstract was read.
- **Yuval Emek** (2011), *"k-Outerplanar Graphs, Planar Duality, and Low Stretch Spanning Trees"* (`https://doi.org/10.1007/s00453-010-9423-z`) — Treats random spanning trees of planar graphs of fixed outerplanarity through planar layers. No tree distribution on a subgraph is prescribed.
- **Hsien-Chih Chang, Jonathan Conroy, William Eliot, Hung Le and Vinayak** (2026), *"Peeling Half the Onion: Embedding k-Outerplanar Graphs into ℓ1 and Trees with a Polynomial Distortion (in k)"* (`https://arxiv.org/abs/2610.10888`) — Theorem 1.1 embeds the metrics of k-outerplanar graphs into random trees with expected distortion polynomial in k.
- **Mohammad Hajiaghayi** (2026), *"Logarithmic Embeddings into Probabilistic Spanning Trees for Distances and Capacities"* (`https://arxiv.org/abs/2611.05189`) — *adapted.* Theorem 1.1(i) gives spanning-tree stretch logarithmic in the number of vertices for all positive lengths, and Corollary 10.2 a lower bound of the same order on diamonds. With monotonicity under minors the lower bound yields one direction of four_bounded_quantities: bounded τ* forces bounded diamond height. Lean obtains that direction from diamond_projection_stretch and does not prove Theorem 1.1(i).
- **Sofiya Ostrovska and Mikhail I. Ostrovskii** (2020), *"On relations between transportation cost spaces and ℓ1"* (`https://arxiv.org/abs/1910.03625`) — *adapted.* Theorem 3.1 is for a finite metric space. It identifies the transportation cost space with the quotient of the weighted sum-norm space on the edges of the complete graph of all pairs by the cycle space of that graph. For a weighted graph with its shortest-path distance the edges of the graph suffice: a flow on a pair can be moved to a shortest path between its ends at the same cost, and an edge costs at least the distance of its ends. Together with the correspondence between projections and routings this gives the identity in routing_duality. Lean proves that identity directly and does not state the quotient. The other identifier is doi:10.1016/j.jmaa.2020.124338.
- **Goran Zuzic, Gramoz Goranci, Mingquan Ye, Bernhard Haeupler and Xiaorui Sun** (2021), *"Universally-Optimal Distributed Shortest Paths and Transshipment via Graph-Based L1-Oblivious Routing"* (`https://arxiv.org/abs/2110.15944`) — The paper constructs an approximate l_1 oblivious routing whose guarantee depends on the size of the graph.
- **N. S. Narayanaswamy and G. Ramakrishna** (2014), *"On Minimum Average Stretch Spanning Trees in Polygonal 2-trees"* (`https://arxiv.org/abs/1401.0432`) — Theorem 2 is an algorithm for a spanning tree of minimum average stretch on unweighted polygonal 2-trees.
- **Tomasz Kobos** (2015), *"Hyperplanes of finite-dimensional normed spaces with the maximal relative projection constant"* (`https://doi.org/10.1017/S0004972715000088`) — An example on p. 448 gives the projection constant 2 - 2/n of the sum-zero hyperplane in dimension n with the maximum norm. This is the value of λ for a cycle with n ≥ 3 unit edges. Lean does not prove this value.
- **Erich Novak and Henryk Woźniakowski** (2008), *"Tractability of Multivariate Problems, Volume I: Linear Information"* (`https://doi.org/10.4171/026`) — The book compares adaptive with nonadaptive linear information for linear functionals and reports Bakhvalov's result. It has no protected output equations.
- **Stephen J. Dilworth, Denka Kutzarova and Mikhail I. Ostrovskii** (2021), *"Analysis on Laakso graphs with application to the structure of transportation cost spaces"* (`https://arxiv.org/abs/2007.07949`) — *adapted.* Theorem 24 gives the exact projection constant 2n/3 + 7/9 + (2/9)4^(-n) for the unit diamond D_n, n ≥ 1. It implies (1 + n)/4 ≤ λ*(D_n), a case of the first inequality of diamond_projection_stretch. The companion paper credits the theorem and proves the lower bounds for two and for three branches directly. Lean proves the inequality for all connected graphs with an edge from smaller lower bounds of its own and does not prove the exact value. The other identifier is doi:10.1007/s11117-021-00821-w.
- **Chris Gartland and Mikhail Ostrovskii** (2026), *"Lower Estimates for L_1-Distortion of Transportation Cost Spaces"* (`https://arxiv.org/abs/2602.14852`) — *adapted.* Theorem 1.2 and Corollary 4.21 give logarithmic lower bounds for the L_1 distortion of transportation cost spaces on diamond and Laakso graphs. Through the correspondence between projections and routings they yield lower bounds of the same order for λ on these graphs. For diamonds Lean proves such a lower bound for λ by an argument of its own (diamond_proj_lower), and it proves nothing about L_1 distortion.
- **Sofiya Ostrovska and Mikhail I. Ostrovskii** (2021), *"Isometric structure of transportation cost spaces on finite metric spaces"* (`https://arxiv.org/abs/2112.02689`) — The paper characterizes optimal transport plans for a single demand by directed cycles. The quantity λ asks for one linear map that serves all demands.
- **Noga Alon, Richard M. Karp, David Peleg and Douglas West** (1995), *"A graph-theoretic game and its application to the k-server problem"* (`https://doi.org/10.1137/S0097539792224474`) — Low-stretch spanning trees of general graphs with n vertices, with bounds that grow with n. Read through the accounts of Borradaile et al. and of Hajiaghayi.
- **Gruia Calinescu, Howard Karloff and Yuval Rabani** (2005), *"Approximation algorithms for the 0-extension problem"* (`https://doi.org/10.1137/S0097539701395978`) — *adapted.* A random order and a random radius define clusters. The written proof uses this clustering to bound λ(K, ℓ) by 18 H_s for every connected graph K with s vertices and positive edge lengths ℓ, where H_s = 1 + 1/2 + … + 1/s. Its proof of the upper bound in Part (V) uses this bound. Lean does not formalize it. It proves the upper bound in crossing_price_bounds by another route: height_matching and height_log bound the diamond height, and price_upper turns this into a bound for the price. Read through the accounts of Hajiaghayi and of Mendel and Naor, Ramsey partitions and proximity data structures, arXiv:cs/0511084.
- **Jittat Fakcharoenphol, Satish Rao and Kunal Talwar** (2004), *"A tight bound on approximating arbitrary metrics by tree metrics"* (`https://doi.org/10.1016/j.jcss.2004.04.011`) — *adapted.* A random order and a random radius give random trees with logarithmic distortion for all finite metrics. The trees need not be subgraphs. The lemma on few vertices in sources/proof.md adapts the clustering across dyadic scales and the harmonic sum argument. It uses one random order and radii β 2^j with a single β uniform on [1, 2] to prove λ(K, ℓ) ≤ 18 H_s for every connected graph K with s vertices and positive edge lengths ℓ. The written proof uses this estimate for the upper bound in Part (V). The Lean proof bypasses this lemma. In crossing_price_bounds, height_log uses height_matching to bound the diamond height in terms of the matching number, and price_upper converts the height bound into a price bound. Read through the account of Schlumprecht.
- **Ioannis Dorkofikis, Bernhard Haeupler, Maximilian Probst Gutenberg, Antti Roeyskoe, Aurelio Sulser and Gernot Zöcklein** (2026), *"Low-Stretch Spanning Trees via Smoothed Analysis of Dijkstra's Algorithm"* (`https://arxiv.org/abs/2609.35136`) — Small random changes of the lengths turn shortest path trees into low-stretch spanning trees of general graphs. Only the abstract was read.
- **Kamesh Munagala, Govind S. Sankar and Erin Taylor** (2023), *"Probabilistic Metric Embedding via Metric Labeling"* (`https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2023.2`) — On random embeddings of metrics into trees. Only the bibliographic record was read.

## Verification

```sh
lake exe cache get
lake build SpanningTreesIsometricSubgraphsNetwork Solution
lake env lean SpanningTreesIsometricSubgraphsNetwork/Verify.lean
```

Companion page: https://mathdiscoveries.org/results/spanning-trees-over-isometric-subgraphs

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
