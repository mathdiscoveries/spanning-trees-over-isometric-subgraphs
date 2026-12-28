# Spanning trees over isometric subgraphs, network substitution, and diamond obstructions

This document states and proves the theorem of Section 0.2 in full.

*How to read it.* Section 1 proves one probabilistic lemma about trees
(the wired-tree lemma). Section 2 deduces part (I) from it. Sections 3 and
4 turn part (I) into stretch bounds for substitutions and for graphs
without K_4 minor. Section 5 proves part (II), Section 6 part (III),
Sections 7 and 8 part (IV), Section 9 part (V). Section 10 proves
three facts about the definitions that the statement uses. Section 11 lists
the standard results that are quoted.

## 0. Conventions and statement

### 0.1 Conventions

*Graphs.* Graphs are finite, undirected and loopless; parallel edges are
allowed and are kept under deletion and contraction (loops created by a
contraction are discarded). The only graphs with loops are the contracted
atomic graphs H defined below and their relatives in Section 9; this is
said each time. The empty graph belongs to every class of graphs defined
below. The underlying simple graph G^s arises from G by deleting loops and
replacing every class of parallel edges by one edge. A graph is
*nonseparable* if it is connected, has an edge, and has no cut vertex; so a
nonseparable graph is either 2-connected with at least three vertices or
consists of two vertices joined by one or more parallel edges (a
*bundle*). A *block* of a graph is a maximal nonseparable subgraph.
Isolated vertices impose no block condition. Classes of graphs are closed
under isomorphism.

*Networks and expansions.* A *two-terminal network* (R; s, t) is a
connected graph R with two distinct vertices s, t; a *terminal path* is a
simple path of R from s to t, its ends included. The *interior* of R is
V(R) ∖ {s, t}. An *expansion* of a connected loopless multigraph Q
replaces every edge e = st of Q by a two-terminal network R_e with
terminals s, t; the interiors of different replacements are disjoint and
contain no vertex of Q. For a class 𝒜 of graphs, (R; s, t) is *admissible
over 𝒜* if R − V(P) ∈ 𝒜 for every terminal path P of R.

*The classes 𝒰_k and 𝒱_k.* 𝒰_0 is the class of graphs whose underlying
simple graph is a forest and 𝒱_0 the class of graphs without K_4 minor.
For k ≥ 1 a graph belongs to 𝒰_k (resp. 𝒱_k) if and only if each of its
blocks does, where

* a block belongs to 𝒰_k if it belongs to 𝒰_{k−1}, or is an expansion of a
  connected Q ∈ 𝒰_i by networks admissible over 𝒰_j for some i, j ≥ 0 with
  i + j + 1 ≤ k;
* a block belongs to 𝒱_k if it belongs to 𝒱_{k−1}, or is an expansion of a
  connected Q ∈ 𝒱_i by networks admissible over 𝒰_j, or of a connected
  Q ∈ 𝒰_i by networks admissible over 𝒱_j, for some i, j ≥ 0 with
  i + j + 1 ≤ k.

Both base classes are also determined by their blocks (for 𝒱_0 see Lemma
0.3), so "G belongs to the class iff every block of G does" holds for every
k ≥ 0. Clearly 𝒰_k ⊆ 𝒰_{k+1}, 𝒱_k ⊆ 𝒱_{k+1} and 𝒰_k ⊆ 𝒱_k.

*The classes 𝒢_k and 𝒫_r.* 𝒢_0 = 𝒱_0, and for k ≥ 1, G ∈ 𝒢_k iff every
block B of G has a vertex v with B − v ∈ 𝒢_{k−1}. 𝒫_0 = 𝒱_0, and for
r ≥ 1, G ∈ 𝒫_r iff every block B of G lies in 𝒫_{r−1} or has a simple path
P with B − V(P) ∈ 𝒫_{r−1}.

*Ladders.* T_h is the complete rooted binary tree of height h (a single
vertex for h = 0). The *binary ladder* L_h has the vertices (u, 0), (u, 1)
for u ∈ V(T_h), the *rungs* (u, 0)(u, 1), and the *rails* (u, i)(u′, i) for
every edge uu′ of T_h and i ∈ {0, 1}. The *decorated binary ladder* Z_h
arises from L_h by replacing every rung (u, 0)(u, 1) by a copy of K_4 with
terminals (u, 0), (u, 1); that is, for every u two adjacent new vertices
x_u, y_u are added, both adjacent to (u, 0) and to (u, 1).

*Path decompositions.* A *path decomposition* of G is a finite sequence of
vertex sets (*bags*) X_1, …, X_m covering all vertices and both ends of
every edge, such that for every vertex the indices of the bags containing
it form a nonempty interval. Bags may be empty. Its *adhesion* is
max_{1 ≤ j < m} |X_j ∩ X_{j+1}|, and it is 0 if m ≤ 1, where m = 0 (no bag at
all) is possible only for the graph without vertices; its *induced bag
graphs* are the G[X_j]. The pathwidth of a nonempty graph is the least possible value of
max_j |X_j| − 1.

*Lengths and stretch.* A length function ℓ assigns a positive real to every
edge; d_G is the shortest-path metric. A subgraph X ⊆ G is *isometric* if
d_X(x, y) = d_G(x, y) for all x, y ∈ V(X), where d_X uses the lengths
inherited from G. For a probability distribution μ on spanning trees of a
connected graph G its *stretch* is max_{e = uv} E_μ[d_T(u, v)]/ℓ_e, and
τ(G, ℓ) is the least stretch of a distribution (there are finitely many
trees, so the minimum exists); a one-vertex graph has stretch 1 by
convention. Summing along a shortest path gives

  E_μ[d_T(x, y)] ≤ stretch(μ) · d_G(x, y) for all vertices x, y.   (0.1)

τ*(G) = sup_ℓ τ(G, ℓ).

*Gradients.* Orient the edges and let ∂ : ℝ^E → ℝ^V be the vertex–edge
incidence matrix. The *gradient space* is im ∂ᵀ ⊆ ℝ^E, the space of vectors
x_e = φ(head e) − φ(tail e); φ is a *potential* of x. λ(G, ℓ) is the least
operator norm of a linear projection of ℝ^E onto im ∂ᵀ, for the norm
‖x‖_ℓ = max_e |x_e|/ℓ_e, and λ*(G) = sup_ℓ λ(G, ℓ). (For these definitions
loops may be present; gradients vanish on them.) A *linear oblivious
routing* on a connected (G, ℓ) is a linear map Q from zero-sum vertex
demands to ℝ^E with ∂Qb = b; its ratio is
sup_{b ≠ 0} ‖Qb‖_{1,ℓ} / min{‖f‖_{1,ℓ} : ∂f = b}, with
‖f‖_{1,ℓ} = Σ_e ℓ_e |f_e|. Norms on the zero space and operator norms of maps
from or to the zero space are 0; so ‖·‖_ℓ and λ(G, ℓ) are 0 if G has no edge.
The ratio of a routing is 0 if b = 0 is the only zero-sum demand, that is, if G
has only one vertex.

*Diamonds.* D_0 is one edge joining two terminals; D_{h+1} consists of two
parallel branches, each made of two copies of D_h in series. d(G) is the
largest h ≥ 1 such that D_h is a minor of G^s, and 0 if there is none. As
D_h is simple for h ≥ 1, it is a minor of G^s iff it is a minor of G. For a
class, d(𝒞) = sup_{G ∈ 𝒞} d(G).

*Recovery.* An instance consists of n ≥ 2 unknown reals q_1, …, q_n, a
connected simple graph of *reports* on {0, …, n} with edge set E, a width
ε_e > 0 for every report, and a forest B ⊆ E (the *protected* reports)
containing (0, n). A report (i, j), i < j, observes
y_ij = Σ_{i<r≤j} q_r + η_ij with |η_ij| ≤ ε_ij; A denotes the
interval-incidence matrix (rows: reports), so y = Aq + η, and A_B is its
submatrix on the rows B. The pairs (r − 1, r) are the *atoms*; they need
not be reports. An estimator z, defined on the feasible observations, is
*conserved* if A_B z(y) = y_B for every feasible y. L and N are the infima
of the worst-case error sup ‖z(Aq + η) − q‖_∞ over, respectively, the
conserved linear estimators z(y) = Gy with GA = I and all conserved
estimators. The *price* is L/N. The *contracted atomic graph* H is the
path 0, 1, …, n whose n edges are the atoms, with the vertices of every
component of the forest ({0, …, n}, B) identified (edges keep their
identity; H may have loops and parallel edges); H^s is its simplification.
The *crossing graph* has vertex set B ∖ {(0, n)}, two intervals being
adjacent when their end points strictly alternate. R_sub(G) is the supremum
of L/N over the instances with all widths 1 for which H^s is a subdivision
of G (every edge replaced by a path with at least one edge); R(𝒞, J) is the
supremum of L/N over the instances with H^s ∈ 𝒞 whose crossing graph is
isomorphic to a (not necessarily induced) subgraph of J; R(𝒞) is the same
supremum without the condition on the crossing graph. The suprema R_sub(G),
R(𝒞, J) and R(𝒞) are taken in [0, ∞], and such a supremum over an empty family
of instances is 0. ν is the matching
number and log is the natural logarithm.

### 0.2 The theorem

Put K = 4000, C = 10^5, c = 1/18, c_1 = 3(2K + 1) = 24003 and
C_0 = 2(2K + 1) = 16002.

**Theorem.**

**(I)** Let G be a connected graph with lengths ℓ, let X be a nonempty
connected isometric subgraph of G, let μ_X be a distribution on the
spanning trees of X of stretch at most A ≥ 1, and suppose every component
of G − V(X) has a distribution on its spanning trees of stretch at most
M ≥ 1. Then G has a distribution on its spanning trees of stretch at most
(2K + 1)·A·M = 8001·A·M ≤ C·A·M whose restriction to X has distribution
exactly μ_X. In particular, for every shortest path P of G (with M defined
by the components of G − V(P)) there is a distribution of stretch at most
(2K + 1)·M all of whose trees contain P.

**(II)** For every k ≥ 0:
(a) 𝒰_k and 𝒱_k are closed under taking subgraphs; every minor of a graph
in 𝒰_k lies in 𝒰_{2k}, and every minor of a graph in 𝒱_k lies in 𝒱_{2k}.
For every k ≥ 1 neither 𝒰_k nor 𝒱_k is closed under contracting an edge,
so neither is minor-closed; for k = 1 this failure is witnessed by a graph
with seven vertices in 𝒰_1 and one with eight vertices in 𝒱_1, and by no
graphs with fewer vertices.
(b) Every connected graph G with an edge satisfies τ*(G) ≤ c_1^k ≤ C^k if
G ∈ 𝒰_k, and τ*(G) ≤ c_1^k C_0 (1 + d(G)) ≤ C^{k+1}(1 + d(G)) if G ∈ 𝒱_k.
(c) τ*(Z) ≤ τ*(G) whenever Z is a connected minor with an edge of a
connected graph G. Consequently every connected minor Z with an edge of a
graph G ∈ 𝒰_k has τ*(Z) ≤ C^k, and if G ∈ 𝒱_k then
τ*(Z) ≤ min{C^{k+1}(1 + d(G)), C^{2k+1}(1 + d(Z))}.

**(III)** Here a, i and p are integers. If G has a path decomposition of
adhesion at most a ≥ 1 all of
whose induced bag graphs belong to 𝒰_i (resp. 𝒱_i) for some i ≥ 0, then
G ∈ 𝒰_{i+a−1} (resp. 𝒱_{i+a−1}). Every graph of pathwidth at most p ≥ 1
belongs to 𝒰_{p−1} ⊆ 𝒰_p, and graphs of pathwidth 0 belong to 𝒰_0; in
particular τ*(G) ≤ c_1^{p−1} ≤ C^p for every connected graph G with an edge
of pathwidth at most p ≥ 1. Moreover 𝒢_k ⊆ 𝒱_k for every k ≥ 0, and for all
h ≥ 0 the decorated binary ladders satisfy Z_h ∈ 𝒱_1,
τ*(Z_h) ≤ (2K + 1)(K + 2), d(Z_h) ≤ 4(2K + 1)(K + 2), and Z_h ∉ 𝒫_r whenever
h ≥ 3r.

**(IV)** For every connected graph G with an edge (parallel edges allowed),

  (1 + d(G))/4 ≤ λ*(G) ≤ τ*(G),   λ*(G)/4 ≤ R_sub(G) ≤ 5 + 2λ*(G),

and for every ℓ, λ(G, ℓ) is the least ratio of a linear oblivious routing on
(G, ℓ). Consequently, for every k ≥ 0 and every nonempty collection
𝒦 ⊆ 𝒱_k of connected graphs with an edge the following are equivalent:
sup_𝒦 d < ∞; sup_𝒦 τ* < ∞; sup_𝒦 λ* < ∞; sup_𝒦 R_sub < ∞.

**(V)** Let k ≥ 0, let 𝒞 ⊆ 𝒱_k be a minor-closed class containing the
one-vertex graph K_1, and let J be a finite simple graph such that J has a
vertex or 𝒞 contains a graph with an edge. Then

  c[1 + min{d(𝒞), log(1 + ν(J))}] ≤ R(𝒞, J) ≤ C^{k+1}[1 + min{d(𝒞), log(1 + ν(J))}],

and, without any assumption on J,

  c[1 + d(𝒞)] ≤ R(𝒞) ≤ C^{k+1}[1 + d(𝒞)],

both sides being infinite together when d(𝒞) = ∞.

*Attainment.* The lower bounds in (IV) and (V) are attained on instances all
of whose widths are 1 and all of whose reports are atoms or protected:
(IV′) for every G as in (IV) one such instance with H^s a subdivision of G
has price at least λ*(G)/4 ≥ (1 + d(G))/16;
(V′) in (V) one such instance, admitted in the definition of R(𝒞, J), has
price at least c[1 + min{d(𝒞), log(1 + ν(J))}]; and if d(𝒞) < ∞ one
such instance with H^s ∈ 𝒞 has price at least c[1 + d(𝒞)], while if
d(𝒞) = ∞ there are such instances of arbitrarily large price. The
instances used for (V′) have crossing graphs of maximum degree at most one:
perfect matchings, a single vertex, or no vertex.

### 0.3 Four general facts

**Lemma 0.1 (one-vertex sums).** If G is connected with an edge, then
τ(G, ℓ) is the maximum of τ(B, ℓ|_B) over the blocks B of G.

*Proof.* A spanning tree of G is exactly a union of spanning trees of its
blocks, and the tree path between the ends of an edge stays in the block of
that edge. Sampling the trees of the blocks independently from optimal
distributions gives "≤"; restricting an optimal distribution of G to a
block gives "≥". ∎

**Lemma 0.2 (parallel edges).** Let G be connected, and let G^s be the
underlying simple graph of G with each edge given the least length in its parallel class. Then
τ(G, ℓ) = τ(G^s, ℓ^s).

*Proof.* G^s is connected because G is, so both numbers are defined. A
spanning tree of G^s is a spanning tree of G, and a parallel
copy e′ of an edge e with ℓ_{e′} ≥ ℓ_e has stretch at most that of e; so
τ(G) ≤ τ(G^s). Conversely, replacing in every tree of G each edge by the
shortest edge of its class does not increase any tree distance. ∎

**Lemma 0.3 (nonseparable minors).** If a nonseparable graph Z is a minor
of G, then Z is a minor of a single block of G.

*Proof.* A minor model consists of disjoint connected sets B_z ⊆ V(G) (z ∈
V(Z)) and an injection of E(Z) into E(G) sending zz′ to an edge between B_z
and B_{z′}. Since Z is connected, all branch sets lie in one component of G.
Suppose G = G_1 ∪ G_2 with V(G_1) ∩ V(G_2) = {c} and no edge between G_1 − c
and G_2 − c. If c lies in no branch set, all branch sets lie on one side
because Z is connected. If c ∈ B_{z_0}, the other branch sets lie on one
side, say in G_1 − c, because Z − z_0 is connected and nonempty; replace
B_{z_0} by B_{z_0} ∩ V(G_1), which is connected since a path inside B_{z_0}
from a vertex of G_1 to c stays in G_1 until it first meets c. Every edge of
the model at B_{z_0} has its other end in G_1 − c and hence lies in G_1. In
both cases Z is a minor of G_1 or of G_2. Induction on the number of blocks
finishes the proof. ∎

A graph is *3-connected* if it has at least four vertices and remains
connected after the deletion of any set of at most two vertices.

**Lemma 0.4 (vertices of small degree).** (i) Every 3-connected graph has
a K_4 minor.
(ii) Every simple graph with at least four vertices and no K_4 minor has
two non-adjacent vertices of degree at most 2.

*Proof.* (i) Let x be a vertex of a 3-connected graph G. Then G − x has at
least three vertices and no cut vertex, so it contains a cycle O with at
least three vertices, and x has at least three neighbours. If G − x did not
contain three pairwise disjoint paths from the set N(x) of neighbours of x
to V(O), then by Menger's theorem some set S of at most two vertices of G −
x would meet all paths from N(x) to V(O), and G − S would contain no path
from x to the nonempty set V(O) ∖ S. So there are three such paths; end each
of them at its first vertex on O. Together with x and O they form a
subdivision of K_4.

(ii) Induction on the number of vertices. If G has four vertices, it is
not K_4, so two vertices are non-adjacent, and each of them has at most
two neighbours. Let G have at least five vertices. By the induction
hypothesis, and trivially for graphs with at most three vertices, the
following holds.

  (0.2) Let H be a simple graph without K_4 minor that has fewer vertices
  than G, and let X ≠ V(H) be a set of at most two vertices of H, adjacent
  if |X| = 2. Then some vertex of H outside X has degree at most 2 in H.

If G is disconnected, apply (0.2) with X = ∅ to two components. If G is
connected with a cut vertex c, write G = G_1 ∪ G_2 with V(G_1) ∩ V(G_2) =
{c}, no edge between G_1 − c and G_2 − c, and both G_i − c nonempty; (0.2)
with X = {c} gives vertices w_i of G_i − c of degree at most 2 in G_i, hence
in G, and w_1, w_2 are not adjacent. If G is 3-connected, (i) gives a
contradiction. In the remaining case G has no cut vertex and there are
vertices u, v such that G − {u, v} is disconnected. Let F be a component of
G − {u, v}, G_1 the subgraph induced on V(F) ∪ {u, v} and G_2 = G − V(F).
Each of u, v has a neighbour in every component of G − {u, v}, since
otherwise the other one would be a cut vertex. So for i = 1, 2 there is a
u–v path whose interior vertices lie outside G_i; contracting it shows that
the graph G_i^+ obtained from G_i by adding the edge uv, if it is not
present, is a minor of G. It has fewer vertices than G. By (0.2) with X =
{u, v}, G_i^+ has a vertex w_i ∉ {u, v} of degree at most 2. Its degree in G
is the same, and w_1 ∈ V(F), w_2 ∉ V(F) are not adjacent. ∎

## 1. The wired-tree lemma

Let S be a tree with lengths and let A be a nonempty set of leaves of S
(the *marks*). A spanning forest Φ ⊆ S is *wired* if every component of Φ
contains exactly one mark. Identifying all marks of a wired forest to one
point turns it into a tree; the distance of two vertices in that tree is
their *wired distance* d_Φ^A. For an edge xy of S the wired distance of x, y
is ℓ_xy if xy ∈ Φ and otherwise it is the sum of the distances, inside Φ,
from x and from y to the marks of their components.

**Lemma 1.1 (wired-tree lemma).** There is a distribution on wired forests
of S such that E[d_Φ^A(x, y)] ≤ K ℓ_xy for every edge xy of S, where
K = 4000. (The proof gives 2737.)

If every vertex of S is a marked leaf, then S is a single edge with both
ends marked (or a single marked vertex) and the empty forest has wired
distance 0. Otherwise root S at an unmarked vertex ρ; then no mark has a
child.

**Notation.** D(u, v) is the distance in S. For a vertex v, r(v) ∈ [0, ∞]
is the distance from v to the nearest mark among its descendants (v
included), and, when r(v) < ∞, a(v) is a fixed nearest descendant mark.
If w lies on the path from v to a(v), then a(v) is also a nearest
descendant mark of w, so

  D(w, a(v)) = r(w) for every w on the path from v to a(v).   (1.1)

Also r(x) ≤ ℓ_xy + r(y) when y is a child of x, and r(z) ≥ r(u) − D(u, z)
when z is a descendant of u.

**Random thresholds.** For every vertex v let (U_{v,j})_{j ∈ ℤ} be
independent uniform variables on [2, 3], independent for different v, and
let T_v : (0, ∞) → [2, 3] be the function with T_v(2^j) = U_{v,j} that is
linear on each [2^j, 2^{j+1}]. Only finitely many of the variables are used
below.

**Lemma 1.2 (thresholds).** (i) For fixed t > 0 the variable T_v(t) has a
density bounded by 2. (ii) For 0 < u < t, |T_v(t) − T_v(u)| ≤ 2(t − u)/u.
(iii) For every R > 0, the values T_v(u) with u < R/2 depend only on the
U_{v,j} with 2^j < R, and the values T_v(t) with t > 2R only on those with
2^j > R; hence the two families are independent.

*Proof.* (i) T_v(t) = (1 − θ)U + θU′ with U, U′ independent uniform on
[2, 3] and θ ∈ [0, 1); one of the two coefficients is at least 1/2, and the
density of a sum of independent variables is at most the supremum of the
density of either summand. (ii) On [2^j, 2^{j+1}] the slope is at most
2^{−j} ≤ 2/w in absolute value for every w in that interval; integrate
from u to t. (iii) If 2^j ≤ u < 2^{j+1} and u < R/2 then 2^{j+1} ≤ 2u < R;
if 2^j ≤ t < 2^{j+1} and t > 2R then 2^j > t/2 > R. ∎

**Construction.** Components are created one at a time, starting with a
component rooted at ρ (r(ρ) < ∞ since all marks are descendants of ρ).
When a component starts at a vertex v with r(v) < ∞, put a = a(v), include
the whole path from v to a (the *selected path*), and then grow downwards:
for an included vertex x and a child y of x not on the selected path,

* if r(y) = ∞, include y;
* otherwise put t = D(y, a) and include y if t ≤ T_v(t)·r(y);
* if y is not included (y is *rejected*), a new component starts at y.

The edge xy belongs to Φ exactly when y is included in the component of x;
otherwise xy is *cut*.

**Lemma 1.3.** Φ is a wired forest. Whether a vertex v starts a component
is determined by the functions T_u for proper ancestors u of v.

*Proof.* Every vertex is included in exactly one component, each component
is a subtree of S, and each new root y has r(y) < ∞, so the construction is
well defined. The component rooted at v contains the mark a(v). It contains
no other mark: a mark m ≠ a(v) is a leaf, is not on the selected path, and
has r(m) = 0 < D(m, a(v)), so it is rejected. The second statement holds by
induction on the depth, since the component of the parent of v is rooted at
a proper ancestor u of v and the test of v uses T_u. ∎

**Lemma 1.4 (deterministic estimates).** Let y be a child of x, δ = ℓ_xy and
R = r(y) < ∞ (R = 0 if y is a mark). Suppose xy is cut, x lying in the
component rooted at v, and put a = a(v), t = D(y, a). Then:

(i) the wired distance of x, y is D(x, a) + R ≤ 4R + 3δ;
(ii) if δ < R/4, then x is not on the selected path of v, 2R < t < 4R, and
T_v(t) ∈ (t/R − 6δ/R, t/R).

*Proof.* The component of x contains the path from x to a, and the
component rooted at y contains the path from y to a(y), of length R. This
gives the first formula in (i). If x is on the selected path then
D(x, a) = r(x) by (1.1); otherwise x ≠ v, r(x) ≤ R + δ < ∞ and x passed its
test, so
D(x, a) ≤ T_v(D(x, a))·r(x) ≤ 3r(x). With r(x) ≤ R + δ this gives
D(x, a) ≤ 3(R + δ) and (i). Since y is not on the selected path, a is not
a descendant of y (v is a proper ancestor of y or v = x, so otherwise the
path from v to a would pass through y); hence t = D(x, a) + δ.

(ii) Rejection of y means t > T_v(t)·R ≥ 2R. If x were on the selected
path, t = r(x) + δ ≤ R + 2δ < 2R, a contradiction. So x passed its test at
the argument t − δ: t − δ ≤ T_v(t − δ)(R + δ), and t ≤ 3(R + δ) + δ < 4R.
Now t − δ > 7R/4, so by Lemma 1.2(ii) T_v(t − δ) ≤ T_v(t) + 8δ/(7R), and

  t ≤ (T_v(t) + 8δ/(7R))(R + δ) + δ ≤ T_v(t)R + 3δ + (10/7)δ + δ < T_v(t)R + 6δ.

Together with t > T_v(t)R this is (ii). ∎

**Proof of Lemma 1.1.** Fix an edge xy, y a child of x, δ = ℓ_xy, R = r(y).
If R = ∞ the edge is never cut and its wired distance is δ. If δ ≥ R/4,
Lemma 1.4(i) bounds the wired distance by 4R + 3δ ≤ 19δ. Assume from now on
δ < R/4 < ∞; in particular R > 0.

*Candidate roots.* Let 𝒱 be the set of proper ancestors v of x such that
a(v) is not a descendant of y and t_v := D(y, a(v)) satisfies
2R < t_v < 4R. By Lemma 1.4(ii) the edge can only be cut from a component
rooted in 𝒱. For v ∈ 𝒱 let p_v be the last vertex of the path from v to
a(v) that is an ancestor of y, and let p_v = z_0, z_1, …, z_m = y be the
path from p_v to y. By (1.1), D(z_i, a(v)) = r(p_v) + D(p_v, z_i), which
increases with i, and D(z_m, a(v)) = t_v > 2R. Let i(v) be the least index
i ≥ 1 with D(z_i, a(v)) ≥ R/2.

*Activation.* Say v ∈ 𝒱 is *activated* if v starts a component and that
component contains z_{i(v)−1}. This event E_v is determined by the
functions T_u of proper ancestors u of v (Lemma 1.3) and by the tests of
z_1, …, z_{i(v)−1}, which evaluate T_v at arguments
D(z_i, a(v)) < R/2. (The vertex p_v and its ancestors up to v are on the
selected path and are included without a test; tests in other branches do
not influence which vertices of the path z_0, …, z_m are included.) By
Lemma 1.2(iii), E_v is independent of T_v(t_v), because t_v > 2R.

If the component rooted at v cuts xy, then it contains x = z_{m−1}, hence
z_{i(v)−1}, so E_v occurs; and T_v(t_v) lies in the fixed interval
I_v = (t_v/R − 6δ/R, t_v/R) by Lemma 1.4(ii). Therefore, by Lemma 1.2(i),

  P(v cuts xy) ≤ P(E_v)·P(T_v(t_v) ∈ I_v) ≤ (12δ/R)·P(E_v).   (1.2)

*Counting activated roots.* We claim that in every realization at most 48
roots are activated. Let v be activated and suppose its component does not
contain x. Then some z_i with i ≤ m − 1 is rejected; let v′ = z_i be the
first one. We show

  D(p_v, v′) > R/12.   (1.3)

If r(p_v) ≥ R/4: every z on the path with D(p_v, z) ≤ r(p_v)/3 is
included, by induction along the path, because r(z) ≥ r(p_v) − D(p_v, z)
and so D(z, a(v)) = r(p_v) + D(p_v, z) ≤ 2(r(p_v) − D(p_v, z)) ≤ T_v·r(z).
Hence D(p_v, v′) > r(p_v)/3 ≥ R/12. If r(p_v) < R/4: activation says
z_1, …, z_{i(v)−1} are included, so v′ = z_i with i ≥ i(v) and
D(p_v, v′) ≥ D(p_v, z_{i(v)}) ≥ R/2 − r(p_v) > R/4. This proves (1.3).

The roots of the components that meet the path from ρ to x are linearly
ordered by depth, and each is the first rejected vertex below the previous
one. Let v be activated, let its component not contain x, and let w be a
deeper root that is activated too. Only activated roots are compared here: a
root on this path that does not belong to 𝒱 is not activated, no vertex p_w is
defined for it, and it is not counted. The component of v contains
every vertex of the path from v to v′ except v′, and w, a proper ancestor of x
below v, starts another component; so w is v′ or a descendant of v′. Since
w ∈ 𝒱, the vertex p_w is defined; it is w or a descendant of w, because it lies
on the path from w to a(w). Hence p_w is v′ or a descendant of v′, and by (1.3)
depth(p_w) ≥ depth(v′) = depth(p_v) + D(p_v, v′) > depth(p_v) + R/12,
depth being the distance from ρ. Every
v ∈ 𝒱 has 0 < D(p_v, y) ≤ t_v < 4R. Let v^1, …, v^n be the activated
roots in order of depth. Only the deepest root on the path to x has x in
its component, so v^1, …, v^{n−1} do not, and the numbers depth(p_{v^i})
lie in an interval of length less than 4R and increase by more than R/12
at each step. Hence (n − 1)·R/12 < 4R and n ≤ 48.

*Conclusion.* Summing (1.2) over v ∈ 𝒱 gives
P(xy is cut) ≤ (12δ/R)·E[number of activated roots] ≤ 576 δ/R. A cut costs
at most 4R + 3δ < 19R/4 by Lemma 1.4(i), and an uncut edge costs δ. So

  E[d_Φ^A(x, y)] ≤ δ + (576 δ/R)(19R/4) = 2737 δ.

With the case δ ≥ R/4 this proves the lemma with any K ≥ 2737. ∎

**Remark 1.5.** The independence used in (1.2) is between the event E_v
and the single variable T_v(t_v). Nothing is conditioned on the root of the
component that finally reaches x, nor on tests in branches of S that do not
lie on the path from v to y.

## 2. Extension over an isometric subgraph: proof of (I)

Let G, ℓ, X, μ_X, A, M be as in (I). Let F range over the components of
G − V(X). Since G is connected and X is nonempty, each F is joined to
V(X) by at least one edge.

**Construction.** Sample T_X from μ_X. Independently, for every F sample
a spanning tree S_F of F from a distribution of stretch at most M. Form
the tree S_F^+ by attaching to S_F, for every edge g = fx of G with
f ∈ V(F), x ∈ V(X), a new leaf λ_g adjacent to f through an edge of length
ℓ_g; λ_g is marked and *labelled* x. The vertices of F are unmarked, so
Lemma 1.1 applies to S_F^+: sample, independently for every F, a wired
forest Φ_F of S_F^+ from the distribution of Lemma 1.1. Let T consist of
T_X, the edges of S_F lying in Φ_F, and every edge g for which the leaf
edge fλ_g lies in Φ_F.

**Lemma 2.1.** T is a spanning tree of G, and T ∩ E(X) = T_X; indeed the
edges of T with both ends in V(X) are exactly those of T_X.

*Proof.* A component of Φ_F that contains a vertex of F is a subtree of
S_F^+ containing exactly one marked leaf, hence exactly one leaf edge; in
T it becomes a subtree of F joined to V(X) by exactly one edge. Every
vertex of F lies in such a component. So T is T_X with pairwise disjoint
trees attached, each by one edge. No edge of T outside T_X has both ends
in V(X). ∎

**Lemma 2.2.** Let g be an edge of S_F^+ (an edge of S_F, or a leaf edge
standing for an edge of G between F and X), with ends p, q in G. Then

  E[d_T(p, q) | S_F] ≤ ((1 + A)K + A)·ℓ_g ≤ (2K + 1)·A·ℓ_g.

*Proof.* Condition on S_F and Φ_F. If g ∈ Φ_F then g ∈ T and
d_T(p, q) = ℓ_g. Otherwise g is cut. Let u, v ≥ 0 be the distances in Φ_F
from the two ends of g (in S_F^+) to the marks of their components, and
let x, y ∈ V(X) be the labels of these marks; u + v is the wired distance
of the ends of g. (If g is a leaf edge fλ_g, then q = y is the label of
λ_g, and v = 0.) In T, p is joined to x by a path of length u and q to y
by a path of length v, so

  d_T(p, q) ≤ u + v + d_{T_X}(x, y).

The same two paths are walks in G, so d_G(x, y) ≤ u + ℓ_g + v. Now T_X is
independent of (S_F, Φ_F), and X is isometric, so by (0.1)

  E[d_{T_X}(x, y) | S_F, Φ_F] ≤ A·d_X(x, y) = A·d_G(x, y) ≤ A(u + ℓ_g + v).

Hence, writing w_g for the wired distance of the ends of g (equal to ℓ_g
if g is uncut and to u + v if it is cut),

  E[d_T(p, q) | S_F, Φ_F] ≤ (1 + A)·w_g + A·ℓ_g

in both cases. Taking the expectation over Φ_F and using Lemma 1.1
(E[w_g | S_F] ≤ Kℓ_g) gives the claim; the last inequality uses A ≥ 1. ∎

**Proof of (I).** By Lemma 2.1 the restriction of T to X is T_X, which
has distribution μ_X. Stretch of an edge g = pq of G:

* p, q ∈ V(X) (whether or not g ∈ E(X)): d_T(p, q) = d_{T_X}(p, q), and
  E[d_{T_X}(p, q)] ≤ A·d_X(p, q) = A·d_G(p, q) ≤ Aℓ_g.
* g joins F to X: Lemma 2.2 gives (2K + 1)Aℓ_g.
* p, q ∈ V(F): d_T(p, q) is at most the sum of d_T over the edges of the
  path from p to q in S_F, so by Lemma 2.2
  E[d_T(p, q) | S_F] ≤ (2K + 1)A·d_{S_F}(p, q), and
  E[d_T(p, q)] ≤ (2K + 1)A·E[d_{S_F}(p, q)] ≤ (2K + 1)AM·ℓ_g.

There are no edges between different components F. So the stretch is at
most (2K + 1)AM. A shortest path P is an isometric subgraph (each of its
subpaths is shortest), and the point mass on P has stretch 1 on P; this
gives the last sentence of (I). ∎

## 3. Network substitution

Let G be an expansion of a connected loopless multigraph Q with at least one
edge by networks (R_e; s_e, t_e), e ∈ E(Q), and let ℓ be a length function
on G. For each e let l_e be the distance of the terminals inside R_e and fix
a shortest terminal path P_e of R_e (of length l_e). Let X be the union of
the P_e; it is a subdivision of Q, it is connected, and V(Q) ⊆ V(X).

**Lemma 3.1.** X is an isometric subgraph of G. Every component of
G − V(X) is a component of R_e − V(P_e) for exactly one e.

*Proof.* Let x, y ∈ V(X) and let W be a shortest x–y path in G. Cut W
into its maximal subwalks each of whose edges lies in one R_e. Two
replacements share only vertices of Q, so each end of such a subwalk
inside R_e is s_e, t_e, x or y, and in every case it is a vertex of P_e
(X ∩ R_e = P_e). A subpath of the shortest path P_e is a shortest path of
R_e, so the subwalk is at least as long as the subpath of P_e between its
ends. Replacing every subwalk by that subpath gives a walk in X from x to
y of length at most that of W. Hence d_X(x, y) ≤ d_G(x, y). The second
statement holds because V(Q) ⊆ V(X) and the interiors of the replacements
are pairwise disjoint and joined only through V(Q). ∎

**Lemma 3.2.** If (Q, l) has a distribution of stretch at most A, then X
has a distribution of stretch at most A + 2.

*Proof.* Sample T_Q. Keep P_e for e ∈ T_Q; for e ∉ T_Q delete from P_e
one edge f, chosen with probability ℓ_f/l_e, independently. The result
T_X is a spanning tree of X, and d_{T_X}(s, t) = d_{T_Q}(s, t) for
vertices s, t of Q. For an edge f of P_e, e = st: if f is kept its
distance is ℓ_f; if f is deleted it is at most (l_e − ℓ_f) + d_{T_Q}(s, t).
So

  E[d_{T_X}(f)] ≤ ℓ_f + (ℓ_f/l_e)(l_e + E[d_{T_Q}(s, t)]) ≤ ℓ_f + (ℓ_f/l_e)(l_e + A·l_e) = (A + 2)ℓ_f. ∎

**Proposition 3.3 (substitution estimate).** If τ(Q, l) ≤ A and every
component of every R_e − V(P_e) has τ ≤ M (for the inherited lengths),
with A, M ≥ 1, then

  τ(G, ℓ) ≤ (2K + 1)(A + 2)M ≤ 3(2K + 1)·A·M.

Moreover Q and all graphs R_e − V(P_e) are minors of G; hence
d(Q) ≤ d(G) and d(R_e − V(P_e)) ≤ d(G).

*Proof.* Apply (I) to the isometric subgraph X of Lemma 3.1 with the
distribution of Lemma 3.2. For the last statement, contract in each R_e
all but one edge of P_e and delete the other edges and the interior
vertices off P_e; this yields Q. The graphs R_e − V(P_e) are subgraphs.
D_h is simple for h ≥ 1, so it is a minor of a multigraph iff it is a
minor of its underlying simple graph. ∎

The hypothesis concerns only R_e − V(P_e) for one (shortest) terminal
path; no bound on τ(R_e) is needed. Since every terminal path of R_e is
the unique shortest one for suitable lengths, a hypothesis independent of
the lengths must quantify over all terminal paths, which is what
admissibility does.

## 4. Graphs without K_4 minor

The aim of this section is

**Proposition 4.10.** For every connected graph G without K_4 minor and
every length function, τ(G, ℓ) ≤ 2(2K + 1)(1 + d(G)).

### 4.1 Expressions

Two-terminal series-parallel expressions are built from *leaves* (single
edges joining the two terminals) by *series composition* X_1·X_2 (the
second terminal of X_1 is identified with the first of X_2) and *parallel
composition* X_1 ∥ X_2 (first terminals identified, second terminals
identified). An expression is a binary tree whose leaves are the edges of
the network N(X) it describes; every node X is itself an expression, with
terminals s_X, t_X. With lengths on the leaves, l_X denotes the distance
of s_X, t_X in N(X): l = ℓ for a leaf, l_X = l_{X_1} + l_{X_2} in series
and l_X = min(l_{X_1}, l_{X_2}) in parallel.

**Theorem 4.1 (Duffin).** Let B be a nonseparable graph with at least two
edges and no K_4 minor, and let s, t be the ends of an edge of B. Then
(B; s, t) is the network of a series-parallel expression.

This is the theorem of Duffin [Du]. For completeness we derive it from
Lemma 0.4.

*Proof.* Induction on |E(B)|. If B has two vertices it is a parallel
composition of leaves. Let |V(B)| ≥ 3. If B has two parallel edges f, f′,
then B − f′ is nonseparable, has no K_4 minor and still has an edge
joining s and t; by induction it is the network of an expression, in which
we replace the leaf f by f ∥ f′. So let B be simple.

*Claim: some vertex v ∉ {s, t} has degree 2.* If B has three vertices it
is a triangle. Otherwise Lemma 0.4(ii) gives two non-adjacent vertices of
degree at most 2. They are not both in {s, t}, because s and t are
adjacent, and every vertex of the 2-connected graph B has degree at
least 2.

Let v ∉ {s, t} have degree 2 with neighbours u, w, and let B′ be obtained
by deleting v and adding a new edge g = uw. B′ = B/uv is a minor of B, is
nonseparable, and still contains the edge st. By induction it is the
network of an expression; replace the leaf g by the series composition of
the edges uv and vw, in the order given by the orientation of g. ∎

### 4.2 Ranks and regions

Write S_r for two copies of D_r in series. A network N′ is a *terminal
minor* of a network N if it has a minor model in N in which the branch
sets of the terminals of N′ contain the corresponding terminals of N.
Three obvious facts: (T1) a terminal minor of X_1 is a terminal minor of
X_1·X_2 and of X_2·X_1 (contract a terminal path of X_2, delete the rest
of X_2); (T2) a terminal minor of X_1 is a terminal minor of X_1 ∥ X_2;
(T3) D_r is a terminal minor of D_{r′} and S_r of S_{r′} for r ≤ r′.

Define the *rank pair* (a_X, b_X) of every node: (0, −1) for a leaf,

  series:   a = max(a_1, a_2),  b = max(b_1, b_2, min(a_1, a_2));
  parallel: b = max(b_1, b_2),  a = max(a_1, a_2, 1 + min(b_1, b_2)).

**Lemma 4.2.** (i) b_X ∈ {a_X − 1, a_X} and the ranks of a child are at
most those of its parent, coordinatewise. (ii) D_{a_X} is a terminal minor
of N(X), and if b_X ≥ 0 then S_{b_X} is a terminal minor of N(X). In
particular a_X ≤ d(N(X)). (iii) If X is a series node
with b_X = a_X − 1, at most one child of X has the same rank pair as X; if
X is a parallel node with b_X = a_X, at most one child of X has the same
rank pair as X. A series node has b_X ≥ 0.

*Proof.* (i) By induction: in series b ≤ max(a_1, a_2) = a and
b ≥ max(b_1, b_2) ≥ a − 1; in parallel a ≥ max(a_1, a_2) ≥ b and
a ≤ max(b_1, b_2) + 1 = b + 1. Monotonicity is clear from the formulas.
(ii) By induction using (T1)–(T3): a rank inherited from a child is
certified by (T1) or (T2); in series, b = min(a_1, a_2) = r is certified
by a copy of D_r in each child, giving S_r; in parallel,
a = 1 + min(b_1, b_2) = r + 1 with r ≥ 0 is certified by a copy of S_r in
each child, giving S_r ∥ S_r = D_{r+1}; and a ≥ 0 is certified by
contracting a terminal path to one edge. (iii) If both children of a
series node have the pair (a, a − 1), the formula gives b = a. If both
children of a parallel node have the pair (a, a), the formula gives
a_X = a + 1. For a series node b ≥ min(a_1, a_2) ≥ 0. ∎

A *region* is a maximal set of nodes that is connected in the expression
tree and on which the rank pair is constant. For a region ρ with top node
X_ρ let E_ρ be the expression obtained from the subtree at X_ρ by
replacing every node Y ∉ ρ whose parent lies in ρ by one leaf v_Y of
length l_Y (a *virtual edge*). For nodes X ∈ ρ the value l_X computed in
E_ρ is the true one. The *depth* of a region is the number of regions met
strictly before it on the path from the root.

**Lemma 4.3 (regions).** Let a be the rank of the root and d = d(N(root)).
(i) Every region has depth at most 2a + 1 ≤ 2d + 1.
(ii) If b = a − 1 on ρ, every series node of E_ρ has a leaf child
(*type S*); if b = a on ρ, every parallel node of E_ρ has a leaf child
(*type P*). Both properties pass to subexpressions.

*Proof.* (i) By Lemma 4.2(i) the possible pairs form the chain
(a, a) > (a, a − 1) > (a − 1, a − 1) > … > (0, −1) of length 2a + 2, and
the pair does not increase along a path from the root to a leaf; so such a
path meets at most 2a + 2 regions, and a ≤ d by Lemma 4.2(ii) (if a = 0
there is nothing to prove). (ii) By Lemma 4.2(iii) a series (resp.
parallel) node of ρ has at most one child in ρ, and the other child is
replaced by a virtual edge. ∎

### 4.3 Ordinary distributions on the two types

For an expression E, a distribution on the spanning trees of N(E) is
called *ordinary*; its stretch refers to the leaves of E.

**Lemma 4.4 (series commutation).** Let E′ be obtained from E by
exchanging the two children of some series nodes. Then N(E) and N(E′)
have the same edge sets of cycles and the same edge sets of terminal
paths. Consequently they have the same spanning trees (as edge sets), and
for every spanning tree T and every leaf f the distance d_T(f) is the same
in both networks.

*Proof.* Let 𝒞(X) and 𝒫(X) be the families of edge sets of cycles and of
terminal paths of N(X). Then 𝒞(X_1·X_2) = 𝒞(X_1) ∪ 𝒞(X_2),
𝒫(X_1·X_2) = {p_1 ∪ p_2 : p_i ∈ 𝒫(X_i)},
𝒞(X_1 ∥ X_2) = 𝒞(X_1) ∪ 𝒞(X_2) ∪ {p_1 ∪ p_2 : p_i ∈ 𝒫(X_i)} and
𝒫(X_1 ∥ X_2) = 𝒫(X_1) ∪ 𝒫(X_2). These formulas are symmetric in the two
children, so both families are unchanged, by induction. A spanning tree is
a maximal edge set containing no cycle; for f ∉ T, d_T(f) is the length of
the unique cycle in T + f minus ℓ_f, and for f ∈ T it is ℓ_f. ∎

**Lemma 4.5 (type S).** If every series node of E has a leaf child, then
for all lengths N(E) has an ordinary distribution of stretch at most K.

*Proof.* By Lemma 4.4 we may assume that in every series node the first
child is a leaf. Define a rooted tree Θ(X) for every node: an edge from
the root to a leaf of Θ, if X is a leaf; Θ(X_1) and Θ(X_2) with their
roots identified, if X = X_1 ∥ X_2; a new root joined by the edge f to the
root of Θ(Y), if X = f·Y. By induction N(X) is Θ(X) with all its leaves
(the non-root vertices of degree one) identified to the vertex t_X, the
root being s_X. An edge set F is a spanning tree of N(E) iff, in Θ(E),
every component of the forest F contains exactly one leaf; that is, iff F
is a wired forest of Θ(E) with all leaves marked, and then the tree
distance in N(E) is the wired distance. Lemma 1.1 gives the
distribution. ∎

**Lemma 4.6 (type P).** If every parallel node of E has a leaf child,
then for all lengths N(E) has an ordinary distribution of stretch at
most 8.

*Proof.* *Preferred lengths.* Define w_X ∈ [l_X, 2l_X] and, for parallel
nodes, a *preferred child*: w = ℓ for a leaf; w_X = w_{X_1} + w_{X_2} in
series; for a parallel node X with a leaf child f and other child Y: if Y
is a leaf, prefer a shorter one; otherwise prefer Y if w_Y ≤ 2l_X and f if
w_Y > 2l_X; w_X is the w of the preferred child. In the last case
l_X = ℓ_f (if l_X = l_Y then w_Y ≤ 2l_Y = 2l_X), so in all cases
l_X ≤ w_X ≤ 2l_X, and

  an unpreferred non-leaf child Y has w_Y > 2w_X; an unpreferred leaf f has w_f ≥ w_X/2.   (4.2)

*Two states.* For every node define two random spanning subgraphs: C(X),
a spanning tree of N(X), and B(X), a spanning forest of N(X) with two
components separating s_X from t_X:
leaf: C = the edge, B = no edge;
series: C(X) = C(X_1) ∪ C(X_2); B(X) = B(X_i) ∪ C(X_{3−i}) where i is
chosen with probability w_{X_i}/w_X;
parallel: C(X) = C(preferred child) ∪ B(other child);
B(X) = B(X_1) ∪ B(X_2);
all choices independent. In C(X) the terminals are at distance exactly
w_X. The ordinary distribution is that of T = C(E).

*Bookkeeping.* For a node X, say X is *separated* if the part of T inside
N(X) is in state B. Then the path of T between s_X and t_X runs outside
N(X); let D_X be its length. Put q_X = P(X separated) and
a_X = E[D_X·1(X separated)]/w_X. For the root q = a = 0. From the
definitions:

* series X, child X_i: X_i is separated iff X is separated and i is
  chosen, and then D_{X_i} = D_X + w_X − w_{X_i}. The choice of i is
  independent of (D_X, X separated). So
  q_{X_i} = q_X w_{X_i}/w_X and a_{X_i} = a_X + q_X(1 − w_{X_i}/w_X);
  in particular a_{X_i} + q_{X_i} = a_X + q_X.
* parallel X, preferred child Y: Y is separated iff X is, D_Y = D_X and
  w_Y = w_X; so q_Y = q_X, a_Y = a_X.
* parallel X, unpreferred child Y: Y is always separated; D_Y = w_X if X
  is not separated and D_Y = D_X if it is. So q_Y = 1 and
  a_Y = (a_X + 1 − q_X)·w_X/w_Y.

*Induction.* a_X + q_X ≤ 3 for every non-leaf node X and for every leaf
that is not an unpreferred child. This is preserved by the first two
rules, and for an unpreferred non-leaf child (4.2) gives
a_Y + q_Y < (a_X + 1 − q_X)/2 + 1 ≤ (3 + 1)/2 + 1 = 3. For an unpreferred
leaf f, (4.2) gives a_f ≤ 2(a_X + 1 − q_X) ≤ 8.

*Stretch.* A leaf f is present with probability 1 − q_f and has distance
ℓ_f = w_f; otherwise its distance is D_f. So E[d_T(f)]/ℓ_f = 1 − q_f + a_f,
which is at most 1 + 3 for a leaf that is not an unpreferred child and
exactly a_f ≤ 8 for an unpreferred leaf. ∎

By Lemmas 4.5 and 4.6, with

  M_0 := K (≥ 8),

every node of every region expression E_ρ has an ordinary distribution of
stretch at most M_0.

### 4.4 Separated states with coefficient one

In this subsection E is any expression with lengths such that every node
Y of E has a fixed ordinary distribution μ_Y of stretch at most M ≥ 1.
By (0.1), E_{μ_Y}[d(s_Y, t_Y)] ≤ M·l_Y.

Define a random spanning forest σ(X) of N(X) with two components
separating s_X from t_X: for a leaf, no edge; for a series node, choose a
child X_i with probability l_{X_i}/l_X and take σ(X_i) together with an
independent sample of μ_{X_{3−i}}; for a parallel node, σ(X_1) ∪ σ(X_2);
all choices independent.

**Lemma 4.7 (separated state).** Let D ≥ 0 and let σ(X) be completed to a
tree by an exterior path of length D joining s_X and t_X. Then for every
leaf f of X the expected distance between the ends of f is at most
(2M + D/l_X)·ℓ_f.

*Proof.* Let X = Y_0, Y_1, …, Y_m = f be the path from X to f in the
expression. Going down, Y_{j+1} is in the separated state with probability
l_{Y_{j+1}}/l_{Y_j} if Y_j is a separated series node, with probability 1
if Y_j is a separated parallel node; once some Y_{j+1} is not separated it
carries a sample of μ_{Y_{j+1}}, which is a spanning tree of N(Y_{j+1}).
Let π_j = P(Y_0, …, Y_j separated), so π_0 = 1, π_{j+1} = π_j at parallel
steps and π_{j+1} = π_j·l_{Y_{j+1}}/l_{Y_j} at series steps. Since
l_{Y_{j+1}} ≥ l_{Y_j} at a parallel step, by induction from the leaf
upwards

  P(Y_j, …, Y_m separated | Y_0, …, Y_j separated) ≤ ℓ_f/l_{Y_j}.   (4.3)

Split according to the first index j + 1 at which Y_{j+1} is not
separated, if any.

*f ends in an ordinary sample.* Conditionally on this event (for a given
j), the ends of f are joined inside the sample of μ_{Y_{j+1}}, at expected
distance at most Mℓ_f. These events are disjoint, so their total
contribution is at most Mℓ_f.

*f stays separated down to the leaf.* Then f is absent, and the path
joining its ends consists of the exterior path and, for every series step
j, the terminal path of the ordinary sample of the sibling Z_j of Y_{j+1}.
The exterior path contributes D·π_m ≤ D·ℓ_f/l_X by (4.3) with j = 0. For a
series step j, the sample of μ_{Z_j} is independent of the choices made
below Y_{j+1}, so by (4.3) its contribution is at most

  π_j·(l_{Y_{j+1}}/l_{Y_j})·(ℓ_f/l_{Y_{j+1}})·M·l_{Z_j} = Mℓ_f·π_j·l_{Z_j}/l_{Y_j} = Mℓ_f(π_j − π_{j+1}).

Parallel steps have π_j − π_{j+1} = 0, so the sum over all series steps
telescopes to at most Mℓ_f(π_0 − π_m) ≤ Mℓ_f.

Adding the three contributions gives (2M + D/l_X)ℓ_f. ∎

Define the *shortest-path state* κ(X), a random spanning tree of N(X):
for a leaf, the edge; for a series node, κ(X_1) ∪ κ(X_2); for a parallel
node, κ(X_i) ∪ σ(X_{3−i}) where i is a fixed child with l_{X_i} = l_X.

**Lemma 4.8 (shortest-path state).** In κ(X) the terminals are at distance
exactly l_X, and every leaf has expected distance at most (2M + 1)ℓ_f.

*Proof.* The first statement is clear by induction. Every leaf f is
either reached from X through κ-states only, and then f is an edge of the
tree and has distance ℓ_f, or lies in exactly one maximal node Y at which
the state σ was used. Such a Y is the
discarded child of a parallel node X′ carrying κ(X′), and the path of the
tree joining the terminals of Y is the terminal path of κ(X′), of length
l_{X′} ≤ l_Y. Lemma 4.7 with D = l_{X′} gives (2M + l_{X′}/l_Y)ℓ_f. ∎

### 4.5 Gluing the regions

Let B be a nonseparable graph with at least two edges and no K_4 minor,
with lengths ℓ, written as the network of an expression (Theorem 4.1),
with its regions and the expressions E_ρ of Section 4.2. Each E_ρ, with
its virtual edges, satisfies the hypothesis of Section 4.4 with M = M_0.

**Construction.** Process the regions from the root downwards. For the
root region sample κ(E_ρ). When a region ρ has been sampled, every virtual
edge v_Y of E_ρ is present or absent in the sample; let ρ_Y be the region
with top node Y. If v_Y is present, replace it by an independent sample of
κ(E_{ρ_Y}); if it is absent, replace it by an independent sample of
σ(E_{ρ_Y}). Continue until no virtual edges remain; call the result T.

**Lemma 4.9.** T is a spanning tree of B. If f is a leaf of E_ρ (an edge
of B or a virtual edge) and ρ has depth j, then, d_T(f) denoting the
distance between the ends of f in T,

  E[d_T(f)] ≤ (2M_0(j + 1) + 1)·ℓ_f.

*Proof.* At every stage we have a spanning tree T′ of the network in
which the unprocessed subexpressions are virtual edges. Replacing a
present virtual edge v_Y by a sample of κ(E_{ρ_Y}) keeps a spanning tree
and changes no distance between old vertices, because the terminals of Y
are at distance l_Y = ℓ(v_Y) in κ (Lemma 4.8). Replacing an absent v_Y by
a sample of σ(E_{ρ_Y}) attaches the two components of σ to the two ends of
v_Y; again we get a spanning tree and old distances are unchanged. So T is
a spanning tree and d_T(f), for a leaf f of E_ρ, is already determined
when ρ has been sampled.

For the root region the bound is Lemma 4.8. Let ρ_Y have depth j ≥ 1 and
hang at the virtual edge v_Y of a region of depth j − 1, and let f be a
leaf of E_{ρ_Y}. Conditionally on the tree T′ sampled before ρ_Y: if v_Y
is present, d_{T′}(v_Y) = ℓ(v_Y) and Lemma 4.8 gives
E[d_T(f) | T′] ≤ (2M_0 + 1)ℓ_f; if v_Y is absent, the ends of v_Y are
joined in T′ by a path of length d_{T′}(v_Y) and Lemma 4.7 gives
E[d_T(f) | T′] ≤ (2M_0 + d_{T′}(v_Y)/ℓ(v_Y))ℓ_f. In both cases

  E[d_T(f) | T′] ≤ (2M_0 + d_{T′}(v_Y)/ℓ(v_Y))·ℓ_f.

Taking expectations and using the induction hypothesis for v_Y,
E[d_T(f)] ≤ (2M_0 + 2M_0 j + 1)ℓ_f. ∎

**Proof of Proposition 4.10.** By Lemma 0.1 it suffices to treat a block
B of G; a bridge has stretch 1. For a block with at least two edges, every
edge of B is a leaf of some E_ρ of depth j ≤ 2d(B) + 1 by Lemma 4.3(i), so
Lemma 4.9 gives stretch at most
2M_0(2d(B) + 2) + 1 ≤ (2M_0 + 1)(2d(B) + 2) = 2(2K + 1)(1 + d(B)), and
d(B) ≤ d(G). ∎

### 4.6 The converse direction

**Lemma 4.12.** Let N be the network of a series-parallel expression, with
terminals s, t. Then N together with one additional edge st has no K_4
minor. In particular N ∈ 𝒱_0.

*Proof.* We use the following fact. *Let G = G_1 ∪ G_2 where G_1, G_2 are
edge-disjoint and V(G_1) ∩ V(G_2) = {u, v}. If G has a K_4 minor, then
G_1 + uv or G_2 + uv has one* (+uv adds a new edge). Indeed, take branch
sets B_1, …, B_4. At most two of them meet {u, v}; the others are
connected and avoid {u, v}, so each lies in V(G_1) ∖ {u, v} or in
V(G_2) ∖ {u, v}, and since there are at least two of them and any two are
joined by an edge, all lie on the same side, say in G_1. Put
B′_i = B_i ∩ V(G_1). In G_1 + uv each B′_i is connected: a path inside
B_i between two vertices of G_1 leaves G_1 only along subpaths from u to v
or from v to u, which the new edge replaces. An edge joining B_i and B_j
either lies in G_1, or lies in G_2 and joins two branch sets meeting
{u, v}, one containing u and the other v; then the new edge joins B′_i
and B′_j. So K_4 is a minor of G_1 + uv.

Write N⁺(X) for N(X) with an additional edge s_X t_X; we prove by
induction on the number of leaves that N⁺(X) has no K_4 minor. For a leaf
N⁺ consists of two parallel edges. If X = X_1 ∥ X_2, apply the fact to
G_1 = N(X_1) and G_2 = N(X_2) + st with {u, v} = {s, t}: a K_4 minor of
N⁺(X) would give one in N⁺(X_1) or in N⁺(X_2) with a doubled edge. If
X = X_1·X_2 with middle vertex m, apply it to G_1 = N(X_1) and
G_2 = N(X_2) + st with {u, v} = {s, m}: G_1 + sm = N⁺(X_1), and in
G_2 + sm the vertex s has exactly two neighbours t and m. A branch set
equal to {s} would have at most two neighbouring branch sets, so in a K_4
minor of G_2 + sm either s lies in no branch set, or its branch set
contains t or m; deleting s, resp. contracting st or sm, gives a K_4 minor
of N(X_2) + mt = N⁺(X_2). In all cases induction gives a
contradiction. ∎

## 5. The classes 𝒰_k and 𝒱_k: proof of (II)

Throughout, c_1 = 3(2K + 1) = 24003 and C_0 = 2(2K + 1) = 16002; both are
at most C = 10^5, and C_0·c_1^k ≤ C^{k+1}. The graph without vertices belongs to every class. A
*bundle* is a graph with two vertices and at least one edge, all edges
joining the two vertices; bundles lie in 𝒰_0. A nonseparable graph that is
not a bundle is 2-connected with at least three vertices.

### 5.1 The stretch bounds

**Proposition 5.1 ((II)(b)).** Let G be connected with an edge and let ℓ
be any length function. If G ∈ 𝒰_k then τ(G, ℓ) ≤ c_1^k. If G ∈ 𝒱_k then
τ(G, ℓ) ≤ c_1^k·C_0·(1 + d(G)). In particular τ*(G) ≤ C^k, resp.
τ*(G) ≤ C^{k+1}(1 + d(G)).

*Proof.* Induction on k. For k = 0: the underlying simple graph of a
connected G ∈ 𝒰_0 is a tree, so τ = 1 by Lemma 0.2; for 𝒱_0 this is
Proposition 4.10. Let k ≥ 1. By Lemma 0.1 it suffices to bound τ(B, ℓ) for
every block B of G, and d(B) ≤ d(G). If B lies in level k − 1 we are done
by induction. Otherwise B is an expansion of a connected Q by networks
R_e, with i + j + 1 ≤ k; Q has an edge. Define l_e and P_e as in Section
3. Each component of R_e − V(P_e) is connected and belongs to the class
over which R_e is admissible, because the classes are defined blockwise.

*B ∈ 𝒰_k.* Q ∈ 𝒰_i gives τ(Q, l) ≤ c_1^i, and the components of the
R_e − V(P_e) ∈ 𝒰_j have τ ≤ c_1^j (a single vertex has stretch 1).
Proposition 3.3 gives τ(B, ℓ) ≤ 3(2K + 1)·c_1^i·c_1^j = c_1^{i+j+1} ≤ c_1^k.

*B ∈ 𝒱_k, with Q ∈ 𝒱_i and remainders in 𝒰_j.* By induction and
Proposition 3.3 (d(Q) ≤ d(B)), τ(Q, l) ≤ c_1^i C_0(1 + d(B)), so
τ(B, ℓ) ≤ c_1·c_1^i C_0 (1 + d(B))·c_1^j ≤ c_1^k C_0 (1 + d(B)).

*B ∈ 𝒱_k, with Q ∈ 𝒰_i and remainders in 𝒱_j.* Now τ(Q, l) ≤ c_1^i, and
every component F of R_e − V(P_e) has d(F) ≤ d(B) by Proposition 3.3, so
τ(F) ≤ c_1^j C_0 (1 + d(B)); again τ(B, ℓ) ≤ c_1^k C_0(1 + d(B)). ∎

The diamond height enters each product only once: in every rule one of the
two factors comes from a class 𝒰, whose bound does not involve d.

### 5.2 Subgraphs

In this subsection and the next, 𝒜_k stands for 𝒰_k throughout or for 𝒱_k
throughout. The following step is used repeatedly.

**Lemma 5.2 (one-edge core).** Let Z be nonseparable, let x ≠ y be
vertices of Z, and suppose Z − V(W) ∈ 𝒜_j for every x–y path W of Z. Then
Z ∈ 𝒜_{j+1}. In particular, if Z is nonseparable with at least two
vertices and Z − z ∈ 𝒜_j for some vertex z, and 𝒜_j is closed under
subgraphs, then Z ∈ 𝒜_{j+1}.

*Proof.* Z is its own unique block, and it is the expansion of the graph
K_2 ∈ 𝒰_0 (one edge xy) by the network (Z; x, y), which is admissible over
𝒜_j. With i = 0 this is allowed in level j + 1, for 𝒰 (replacements
admissible over 𝒰_j) and for 𝒱 (core in 𝒰_0, replacements admissible over
𝒱_j). For the second statement take x = z and any y ≠ z: every x–y path
contains z. ∎

**Proposition 5.3 (subgraph closure).** For every k ≥ 0 the classes 𝒰_k
and 𝒱_k are closed under taking subgraphs.

*Proof.* Induction on k; forests and graphs without K_4 minor are closed
under subgraphs. Let k ≥ 1, G ∈ 𝒜_k and G′ ⊆ G. Every block Z of G′ is a
nonseparable subgraph of G and is therefore contained in a block B of G.
We show Z ∈ 𝒜_k. If B ∈ 𝒜_{k−1} this holds by induction. Otherwise B is
an expansion of a connected Q by networks (R_e; s_e, t_e), with Q in level
i, the networks admissible over level j, and i + j + 1 ≤ k. (For 𝒜 = 𝒱
the core and the replacements belong to classes of different kinds, 𝒱_i
with 𝒰_j or 𝒰_i with 𝒱_j; "level i" and "level j" refer to these two
classes, both closed under subgraphs by induction, and Lemma 5.2 is
applied with the kind of the replacements, using 𝒰_{j+1} ⊆ 𝒱_{j+1}.)
Bundles lie in 𝒰_0, so let Z be 2-connected.

*Case 1: Z ⊆ R_e for some e.* If R_e contains two disjoint paths from
{s_e, t_e} to V(Z), take them minimal, ending in x ≠ y ∈ V(Z) and meeting
V(Z) only there. For every x–y path W of Z the union of W with the two
paths is a terminal path P of R_e with V(P) ∩ V(Z) = V(W), so
Z − V(W) ⊆ R_e − V(P), and Z − V(W) lies in level j by induction. By
Lemma 5.2, Z lies in level j + 1 ≤ k. If there are no two such paths,
Menger's theorem gives a vertex c meeting every path from {s_e, t_e} to
V(Z). A terminal path P of R_e then meets V(Z) in at most the vertex c: a
vertex z ≠ c of P in V(Z) would force c to lie on both the part of P from
s_e to z and the part from z to t_e. Hence Z − c ⊆ R_e − V(P) (and Z
itself, if c ∉ V(Z)) lies in level j, and Lemma 5.2 gives Z in level
j + 1 ≤ k.

*Case 2: Z is contained in no single R_e.* Let E_e be the set of edges of
Z in R_e. Let E_e ≠ ∅. A vertex of Z in the interior of R_e is incident
only with edges of E_e. Since Z is nonseparable, any f ∈ E_e and any
f′ ∈ E(Z) ∖ E_e lie on a common cycle O of Z; O changes between E_e and
its complement only at s_e or t_e, so it passes through both, and O ∩ E_e
is a path from s_e to t_e through f. Thus the subgraph Z_e of Z formed by
E_e and its ends contains s_e and t_e, is connected, and is a two-terminal
network whose terminal paths are terminal paths of R_e. Consequently
Z_e − V(W) ⊆ R_e − V(W) lies in level j for every terminal path W of Z_e,
by induction: Z_e is admissible over the same class as R_e. Let Q* be the
subgraph of Q formed by the edges e with E_e ≠ ∅ and their ends. A vertex
of Z that belongs to V(Q) is incident with an edge of some E_e and is
then a terminal of R_e; so V(Z) ∩ V(Q) = V(Q*), and Z is the expansion of
Q* by the networks Z_e. Q* is connected because Z is, and Q* lies in
level i by induction. Hence Z ∈ 𝒜_k. ∎

### 5.3 Minors

A *model* of a graph Z in a graph R consists of pairwise disjoint sets
B_z ⊆ V(R) (z ∈ V(Z)), each inducing a connected subgraph, and an
injection φ of E(Z) into E(R) such that φ(zz′) joins B_z and B_{z′}. Z is
a minor of R iff it has a model in R. For a class 𝒜 let M(𝒜) be the class
of all minors of members of 𝒜; it is closed under subgraphs.

**Lemma 5.4 (terminal paths through a model).** Let (R; s, t) be
admissible over a class 𝒜, and let Z be a connected graph with at least
two vertices having a model (B_z, φ) in R.
(i) If s ∈ B_x and t ∈ B_y with x ≠ y, then Z − V(W) ∈ M(𝒜) for every
x–y path W of Z.
(ii) In general there are x ≠ y in V(Z) such that Z − V(W) ∈ M(𝒜) for
every x–y path W of Z.

*Proof.* For a terminal path P of R let τ(P) be the set of z with
B_z ∩ V(P) ≠ ∅. The sets B_z with z ∉ τ(P) and the edges between them form
a model of Z − τ(P) in R − V(P) ∈ 𝒜. So it suffices to find, for every
x–y path W, a terminal path P with τ(P) ⊆ V(W).

*Lifting.* Let W = (x = w_0, w_1, …, w_r = y) be a path of Z, p ∈ B_x and
p′ ∈ B_y. Going from p inside B_{w_0} to the end of φ(w_0w_1), across this
edge, inside B_{w_1} to the end of φ(w_1w_2), and so on, and finally inside
B_{w_r} to p′, we obtain a path of R from p to p′ inside
B_{w_0} ∪ … ∪ B_{w_r} (the branch sets are disjoint, so it is a path).

(i) Lift W with p = s and p′ = t; the result P is a terminal path with
τ(P) = V(W).

(ii) Fix a terminal path P_0. If τ(P_0) ⊆ {x} for some x, any y ≠ x will
do, because every x–y path contains x. Otherwise let p be the first and
p′ the last vertex of P_0 lying in a branch set, say p ∈ B_x, p′ ∈ B_y.
If x = y, replace the part of P_0 between p and p′ by a path inside B_x;
this gives a terminal path meeting only the branch set B_x, and we are in
the first case. If x ≠ y, lift an x–y path W from p to p′ and add the
initial part of P_0 up to p and its final part from p′; these two parts
meet no branch set except in p and p′, so the result is a terminal path P
with τ(P) = V(W). ∎

**Proposition 5.5 (minors of level k lie in level 2k).** For every k ≥ 0,
every minor of a graph in 𝒰_k belongs to 𝒰_{2k}, and every minor of a
graph in 𝒱_k belongs to 𝒱_{2k}.

*Proof.* Induction on k; 𝒰_0 and 𝒱_0 are minor-closed. Let k ≥ 1 and let
Z′ be a minor of G ∈ 𝒜_k. It suffices to show Z ∈ 𝒜_{2k} for every block
Z of Z′; bundles lie in 𝒰_0, so let Z be 2-connected. By Lemma 0.3, Z is a
minor of a block B of G. If B ∈ 𝒜_{k−1}, induction gives
Z ∈ 𝒜_{2k−2}. Otherwise B is an expansion of a connected Q by networks
(R_e; s_e, t_e), with Q in level i, the networks admissible over level j,
and i + j + 1 ≤ k. The induction hypothesis says that minors of graphs of
level i (resp. j) of either kind lie in level 2i (resp. 2j) of the same
kind. Fix a model (B_z, φ) of Z in B and let E_e be the set of edges f of
Z with φ(f) ∈ E(R_e). Call B_z *interior to e* if it lies in the interior
of R_e; a branch set not interior to any e contains a vertex of Q, and if
it meets R_e it contains s_e or t_e. Every vertex of Z is incident with an
edge, so every branch set meets some R_e with E_e ≠ ∅.

*Case 1: E(Z) = E_e for one e.* Then every branch set meets R_e.

(1a) No branch set contains both s_e and t_e. Then every set
B_z ∩ V(R_e) is connected (a path inside B_z between two vertices of R_e
can leave R_e only through s_e and return only through t_e, or
conversely), so Z has a model in R_e. By Lemma 5.4(ii) and the induction
hypothesis there are x ≠ y with Z − V(W) in level 2j for every x–y path
W, and Lemma 5.2 puts Z in level 2j + 1 ≤ 2k.

(1b) Some branch set B_{z*} contains s_e and t_e. Every other branch set
meets R_e and contains neither s_e nor t_e, so it is interior to e. Hence
Z − z* has a model in R_e. Let Y be a block of Z − z*. By Lemma 5.4(ii)
and Lemma 5.2, as in (1a), Y lies in level 2j + 1. Thus Z − z* lies in
level 2j + 1, which is closed under subgraphs, and Lemma 5.2 puts Z in
level 2j + 2 ≤ 2k, because j ≤ k − 1.

*Case 2: at least two of the sets E_e are nonempty.* Let E_e ≠ ∅. The
vertices of Z whose branch sets are interior to e are incident only with
edges of E_e. If some branch set B_{z*} contained both s_e and t_e, all
other branch sets meeting R_e would be interior to e, every edge of E_e
would have an end z ≠ z* with B_z interior to e, and z* would separate
these vertices from the ends of the edges outside E_e; this contradicts
the 2-connectedness of Z. Hence s_e ∈ B_{x_e} and t_e ∈ B_{y_e} with
x_e ≠ y_e, or one of s_e, t_e lies in no branch set. As in the proof of
Proposition 5.3, a cycle of Z through an edge of E_e and an edge outside
E_e changes between the two kinds of edges exactly twice, at vertices
whose branch sets are not interior to e; such a branch set meets R_e and
contains s_e or t_e. So both x_e and y_e exist, and the subgraph Z_e of Z
formed by E_e and its ends is a two-terminal network with terminals x_e,
y_e all of whose other vertices have branch sets interior to e. The sets
B_z ∩ V(R_e), z ∈ V(Z_e), are connected and form a model of Z_e in R_e in
which s_e and t_e lie in the branch sets of x_e and y_e. By Lemma 5.4(i)
and the induction hypothesis, Z_e is admissible over level 2j.

Let Q′ be the graph with vertex set {x_e, y_e : E_e ≠ ∅} and one edge
x_e y_e for every e with E_e ≠ ∅. Then Z is the expansion of Q′ by the
networks Z_e, and Q′ is connected. Moreover Q′ is a minor of Q: for a
vertex z of Q′ the set B_z ∩ V(Q) is nonempty, and it is connected in Q,
because a path inside B_z between two vertices of Q runs through
replacements R_{e′} both of whose terminals lie in B_z, and for these
E_{e′} = ∅; the edge x_e y_e of Q′ is represented by e itself. By the
induction hypothesis Q′ lies in level 2i. Therefore Z lies in level
2i + 2j + 1 ≤ 2k − 1. ∎

### 5.4 The classes are not closed under contraction

**Lemma 5.6 (3-connected members).** Let k ≥ 1 and let Z be a
3-connected simple graph. Then Z ∈ 𝒜_k if and only if Z ∈ 𝒜_{k−1} or
there are vertices x ≠ y such that Z − V(W) ∈ 𝒜_{k−1} for every x–y path
W of Z having an interior vertex.

*Proof.* "If": let x, y be as stated. If xy ∉ E(Z), Lemma 5.2 applies. If
xy ∈ E(Z), then Z is the expansion of the graph with vertices x, y and two
parallel edges (a member of 𝒰_0) by the single edge xy and by Z − xy,
which is connected; the terminal paths of Z − xy are the x–y paths of Z
with an interior vertex, so both networks are admissible over 𝒜_{k−1}.

"Only if": Z is its own block. Suppose Z ∉ 𝒜_{k−1}; then Z is an
expansion of a connected Q by networks R_e with Q in level i, the networks
admissible over level j, i + j + 1 ≤ k. If the interior of R_e is
nonempty, then {s_e, t_e} separates it from V(Z) ∖ V(R_e), so
V(Z) = V(R_e) by 3-connectedness. If no R_e has an interior vertex, every
R_e is a single edge because Z is simple, and Z ≅ Q lies in level
i ≤ k − 1, of the kind 𝒜 or of the smaller kind 𝒰; this was excluded. So
some R_e has V(R_e) = V(Z); then V(Q) = {s_e, t_e}, every other
replacement has no interior vertex, and since Z is simple, Z is R_e
together with at most one further edge s_e t_e not in R_e. Put x = s_e,
y = t_e. An x–y path W with an interior vertex does not use an edge
joining x and y, so it is a terminal path of R_e, and
Z − V(W) = R_e − V(W) lies in level j ≤ k − 1. ∎

**The graphs.** For m, w ≥ 1 let Γ(m, w) be the Cartesian product of a
path on m vertices and K_w: its vertices are (i, a), 1 ≤ i ≤ m,
1 ≤ a ≤ w; the *column* {(i, a) : a} is a clique, and (i, a) is adjacent
to (i + 1, a). Let R(n, w) be Γ(n, w) with two new vertices s, t, where s
is joined to all vertices of column 1 and t to all vertices of column n;
let G(n, w) be R(n, w) with the additional edge st, and let
Γ°(n, w) = G(n, w)/st, the graph Γ(n, w) with one new vertex z* joined to
all vertices of columns 1 and n.

**Lemma 5.7.** (i) Let w ≥ 2. If a set of vertices of Γ(m, w) meets every
column, the rest of Γ(m, w) is isomorphic to a subgraph of Γ(m, w − 1).
(ii) Γ(m, w) ∈ 𝒰_{w−1} for w ≥ 1 and Γ(m, w) ∈ 𝒱_{w−2} for w ≥ 2.
(iii) Γ(m, w) ∉ 𝒰_{w−2} for w ≥ 2 and m ≥ 2·3^{w−2}, and
Γ(m, w) ∉ 𝒱_{w−3} for w ≥ 3 and m ≥ 2·3^{w−3}.

*Proof.* (i) It suffices to delete exactly one vertex (i, a_i) from every
column. Relabel the remaining vertices of column i by a bijection π_i onto
{1, …, w − 1}, where π_1 is arbitrary and π_{i+1} agrees with π_i on the
rows a ∉ {a_i, a_{i+1}} and, if a_i ≠ a_{i+1}, gives row a_i the value
π_i(a_{i+1}). Remaining neighbours in consecutive columns get equal
labels, so (i, a) ↦ (i, π_i(a)) embeds the rest in Γ(m, w − 1).

(ii) Γ(m, 1) is a path. Γ(m, 2) is the network of the expression defined
by X_1 = (rung of column 1) and X_{i+1} = (rung of column i + 1) ∥
((rail)·X_i·(rail)), so it lies in 𝒱_0 by Lemma 4.12. Let w ≥ 2 for 𝒰
and w ≥ 3 for 𝒱, and let x = (1, 1), y = (m, 2). Γ(m, w) is nonseparable
(a bundle if m = 1, w = 2), and every x–y path meets every column, because
a column separates the columns before it from those after it. By (i),
induction on w and Proposition 5.3, Γ(m, w) − V(W) lies in 𝒰_{w−2}, resp.
𝒱_{w−3}, for every x–y path W, and Lemma 5.2 gives the claim.

(iii) Induction on w. Γ(m, 2) contains a cycle of length four for m ≥ 2,
so it is not in 𝒰_0; Γ(m, 3) with m ≥ 2 contains the triangular prism,
which has a K_4 minor (contract one triangle), so it is not in 𝒱_0. For
the step let w ≥ 3 for 𝒰 and w ≥ 4 for 𝒱, let m_0 = 2·3^{w−3}, resp.
2·3^{w−4}, be the bound for w − 1, and let m ≥ 3m_0. Write 𝒜′ for
𝒰_{w−3}, resp. 𝒱_{w−4}; by induction Γ(m_0, w − 1) ∉ 𝒜′. Γ = Γ(m, w) is
simple and 3-connected: after deleting two vertices every column still
has a vertex, and consecutive columns are still joined by a rail. Γ
contains Γ(m_0, w − 1), so Γ ∉ 𝒜′ by Proposition 5.3. By Lemma 5.6 it
remains to find, for all x ≠ y, an x–y path W with an interior vertex
such that Γ − V(W) contains a copy of Γ(m_0, w − 1). Let x, y lie in
columns i ≤ i′. The numbers of columns before i, strictly between i and
i′, and after i′ add up to at least m − 2 > 3(m_0 − 1), so one of them is
at least m_0. If there are m_0 columns before i or after i′, choose W
inside the columns i, …, i′ (through a third vertex of the column if
i = i′, and through another row if x and y are adjacent in consecutive
columns); m_0 complete columns remain. If there are m_0 columns strictly
between, let W go from x inside its column to row 1, along row 1 to
column i′, and inside that column to y; the columns in between keep
their rows 2, …, w. ∎

**Lemma 5.8.** Let n ≥ 2.
(i) Every terminal path of (R(n, w); s, t) meets every column. Hence
G(n, w) ∈ 𝒰_{w−1} for w ≥ 2 and G(n, w) ∈ 𝒱_{w−2} for w ≥ 3.
(ii) For w ≥ 2 the graph Γ°(n, w) is simple and 3-connected.

*Proof.* (i) Column i separates s and the earlier columns from t and the
later columns. By Lemma 5.7(i),(ii) and Proposition 5.3, R(n, w) − V(P)
lies in 𝒰_{w−2} (w ≥ 2), resp. 𝒱_{w−3} (w ≥ 3), for every terminal path
P. G(n, w) is 2-connected, and it is the expansion of the graph with
vertices s, t and two parallel edges, a member of 𝒰_0, by the network
R(n, w) and a single edge. So G(n, w) lies in level 0 + (w − 2) + 1 of 𝒰,
resp. level 0 + (w − 3) + 1 of 𝒱.

(ii) It is simple because n ≥ 2. Delete two vertices. If one of them is
z*, the rest is Γ(n, w) minus a vertex, which is connected. Otherwise
consider Γ(n, w) minus two vertices u, v. If no column is deleted
completely and all consecutive columns are still joined by a rail, it is
connected and z* is joined to it. In the remaining cases w = 2, and
either u, v form a column, or they lie in consecutive columns and
different rows; then Γ(n, 2) − {u, v} has at most two components, each
consisting of consecutive columns, one containing a vertex of column 1 and
the other a vertex of column n (or it is connected), and z* joins them. ∎

**Proposition 5.9 (failure of minor closure).** Let k ≥ 1 and
n ≥ 2·3^k + 2. Then

  G(n, k + 1) ∈ 𝒰_k but G(n, k + 1)/st ∉ 𝒰_k,
  G(n, k + 2) ∈ 𝒱_k but G(n, k + 2)/st ∉ 𝒱_k.

So for every k ≥ 1 neither 𝒰_k nor 𝒱_k is closed under contracting an
edge.

*Proof.* Membership is Lemma 5.8(i). Let w = k + 1 and 𝒜′ = 𝒰_{k−1}, or
w = k + 2 and 𝒜′ = 𝒱_{k−1}, and put m_0 = 2·3^{k−1}; by Lemma 5.7(iii),
Γ(m_0, w) ∉ 𝒜′. The graph Γ° = Γ°(n, w) contains Γ(n, w), so Γ° ∉ 𝒜′. By
Lemmas 5.8(ii) and 5.6 it remains to find, for all vertices x ≠ y of Γ°,
an x–y path W with an interior vertex such that Γ° − V(W) contains m_0
consecutive complete columns; then Γ° − V(W) ∉ 𝒜′ by Proposition 5.3.

*x, y ≠ z*, in columns i ≤ i′.* If i′ − i − 1 ≥ m_0, let W go from x
along its row to column 1, through z*, and from column n along the row of
y to y; W avoids the columns strictly between i and i′. Otherwise let W
be an x–y path with an interior vertex inside the columns i − 1, …, i′ + 1
(inside the columns i, …, i′ as in the proof of Lemma 5.7, except when
w = 2 and i = i′, where W passes through the two vertices of a
neighbouring column). The complete columns left of i − 1 and right of
i′ + 1 number at least n − (m_0 + 3) ≥ 2m_0 − 1, so m_0 of them are
consecutive on one side.

*x = z*, y in column i.* The path from z* into column 1 at the row of y
and along this row to y (through another vertex of column 1 if i = 1)
uses only columns 1, …, i; the symmetric path through column n uses only
columns i, …, n. One of n − i and i − 1 is at least (n − 1)/2 ≥ m_0. ∎

**Remark 5.10.** The contracted edge joins the two terminals of a
replacement. The network R(n, w) is admissible because every terminal
path crosses all columns, but after its terminals are merged a path
between two nearby vertices may close up through the merged vertex and
leave almost all of Γ(n, w) untouched. Case (1b) in the proof of
Proposition 5.5 is exactly this situation.

### 5.5 Stretch bounds for minors

Although the classes are not minor-closed, the quantity bounded in (II)
is monotone under minors.

**Lemma 5.11 (τ* and minors).** Let G be connected and let Z be a
connected graph with an edge that is a minor of G. Then τ*(Z) ≤ τ*(G).

*Proof.* τ*(G) ≤ |V(G)| − 1: if T is a spanning tree of least total
length and uv ∉ T, every edge of the path of T between u and v has length
at most ℓ_uv.

Take a model of Z in G. Since G is connected, the branch sets can be
enlarged, one vertex at a time, to connected sets partitioning V(G).
Contracting the edges of a spanning tree of every branch set, one at a
time and discarding the loops that arise, gives a graph on V(Z) containing
Z as a spanning subgraph; its other edges can then be deleted one at a
time, and all intermediate graphs are connected because Z is. So it
suffices to show τ*(G′) ≤ τ*(G) in two cases, G′ having an edge.

*G′ = G − e is connected.* Let ℓ be a length function on G − e, put
Λ = Σ_{f ≠ e} ℓ_f, and for L > 0 let μ_L be a distribution on the spanning
trees of G of stretch at most τ*(G) for the lengths (ℓ, ℓ_e = L). If a
tree T contains e, some edge f ≠ e joins the two components of T − e, and
d_T(f) ≥ L. Hence

  L·μ_L(e ∈ T) ≤ Σ_{f ≠ e} E_{μ_L} d_T(f) ≤ τ*(G)·Λ.

Let μ be a limit point of the μ_L for L → ∞ (there are finitely many
trees). It is carried by the trees not containing e, that is, by the
spanning trees of G − e; for these d_T(f) does not depend on L, so
E_μ d_T(f) ≤ lim sup E_{μ_L} d_T(f) ≤ τ*(G) ℓ_f for every f ≠ e.

*G′ = G/e.* Let ℓ be a length function on G/e, give the edges of G
parallel to e (which are discarded in G/e) the length 1, and let m_0 > 0
be the least length of an edge other than e. For δ > 0 let μ_δ have
stretch at most τ*(G) for the lengths (ℓ, ℓ_e = δ). In a tree not
containing e the ends of e are at distance at least m_0, so
m_0·μ_δ(e ∉ T) ≤ τ*(G) δ. Let μ be a limit point for δ → 0. It is carried
by the trees containing e, which T ↦ T/e maps bijectively onto the
spanning trees of G/e, and d_{T/e}(f) ≤ d_T(f) for every edge f of G/e
and every δ. Hence the image of μ has stretch at most τ*(G) on
(G/e, ℓ). ∎

**Corollary 5.12.** Let Z be a connected graph with an edge that is a
minor of a graph G. If G ∈ 𝒰_k, then τ*(Z) ≤ c_1^k ≤ C^k. If G ∈ 𝒱_k,
then τ*(Z) ≤ c_1^k C_0 (1 + d(G)) ≤ C^{k+1}(1 + d(G)) and
τ*(Z) ≤ c_1^{2k} C_0 (1 + d(Z)) ≤ C^{2k+1}(1 + d(Z)).

*Proof.* Z is a minor of a component G_1 of G; G_1 belongs to the same
class, has an edge, and d(G_1) ≤ d(G). The first two bounds follow from
Lemma 5.11 and Proposition 5.1 applied to G_1, the third from
Propositions 5.5 and 5.1 applied to Z. ∎

### 5.6 Two small examples

For m ≥ 2 let G^{(m)} be the simple graph with vertices s, t, o, a_1, a_2,
b_1, …, b_m in which a_1, a_2, b_1, …, b_m form a clique, s is adjacent to
a_1, a_2 and t, each of t and o is adjacent to b_1, …, b_m, t is adjacent
to o, and there are no other edges. Put G_7 = G^{(2)} (7 vertices, 14
edges) and G_8 = G^{(3)} (8 vertices, 20 edges).

**Proposition 5.13.** (i) G_7 ∈ 𝒰_1, but G_7/st, which is K_6 with two
adjacent edges deleted, is not in 𝒰_1.
(ii) G_8 ∈ 𝒱_1, but G_8/st, which is K_7 with two adjacent edges deleted,
is not in 𝒱_1.
(iii) Every graph with at most five vertices lies in 𝒰_1, and every graph
with at most six vertices lies in 𝒱_1. Consequently a graph in 𝒰_1 (resp.
𝒱_1) that has a minor outside the class has at least seven (resp. eight)
vertices.

*Proof.* (i), (ii). Let G = G^{(m)}, R = G − st, A = {a_1, a_2} and B =
{b_1, …, b_m}. G is 2-connected: after deleting a vertex, at least three
vertices of the clique A ∪ B remain, and each of s, t, o still has a
neighbour among them. In R the neighbours of s are a_1 and a_2, those of a_i
are s, the other vertex of A and B, and those of o are t and B. Hence every
terminal path P of (R; s, t) contains a vertex of A and a vertex of B, and R
− V(P) is a subgraph of the graph induced on o, one vertex of A and m − 1
vertices of B, in which o is not adjacent to the vertex of A. For m = 2 this
is a path with three vertices; for m = 3 it is K_4 with an edge deleted. R
is connected, so R is admissible over 𝒰_0 for m = 2 and over 𝒱_0 for m = 3.
Since G is the expansion of the graph with vertices s, t and two parallel
edges by R and a single edge, G_7 ∈ 𝒰_1 and G_8 ∈ 𝒱_1.

Let H = G/st and let z be the new vertex. H is simple because s and t
have no common neighbour; z is adjacent to all other vertices, and the
only non-adjacent pairs of H are oa_1 and oa_2. So H is K_{m+4} with two
adjacent edges deleted; it is 3-connected: if o is deleted, a complete
graph remains; otherwise at least one of the m + 1 ≥ 3 neighbours of o
remains after deleting two vertices, and the vertices other than o are
pairwise adjacent. Let N = {z} ∪ B, the set of
vertices adjacent to all others. For every pair x ≠ y the following
vertex u is adjacent to x and to y, and the m + 1 vertices other than x,
u, y do not include o together with a vertex of A, so that they are
pairwise adjacent:

  x, y ∈ N: u = o;      {x, y} = A: u = z;      x = a_i, y ∈ N: u = the other vertex of A;
  x = o, y ∈ N: u ∈ N ∖ {y};      x = o, y = a_i: u = z.

Thus for every pair x, y there is a path W = (x, u, y) with
H − V(W) = K_{m+1}, a triangle for m = 2 and K_4 for m = 3. Also H itself
contains K_{m+1}, so H ∉ 𝒰_0 for m = 2 and H ∉ 𝒱_0 for m = 3. By Lemma 5.6
with k = 1, G_7/st ∉ 𝒰_1 and G_8/st ∉ 𝒱_1.

(iii) Let Y be a block with at least three vertices, and at most five
(resp. six), and let x, y be the ends of an edge of Y. Let R be obtained
from Y by deleting all edges joining x and y. R is connected, because
Y − x is connected and x has a neighbour other than y (otherwise y would
be a cut vertex). Y is the expansion of a bundle on {x, y}
by R and by single edges. A terminal path of R has an interior vertex,
so it leaves at most two (resp. three) vertices, and R is admissible
over 𝒰_0 (resp. 𝒱_0). Hence Y ∈ 𝒰_1 (resp. 𝒱_1). A minor outside the
class therefore has at least six (resp. seven) vertices, and it has
fewer vertices than the graph, since otherwise it would be a subgraph
(Proposition 5.3). ∎

Propositions 5.1, 5.3, 5.5, 5.9 and 5.13 and Corollary 5.12 together are
part (II).

## 6. Path decompositions, apex classes and decorated ladders: proof of (III)

### 6.1 Bounded adhesion

Let (X_1, …, X_m) be a path decomposition of G, and put
L_j = X_1 ∪ … ∪ X_j, R_j = X_{j+1} ∪ … ∪ X_m. By the interval property
L_j ∩ R_j ⊆ X_j ∩ X_{j+1}, and since every edge lies in a bag there is no
edge between L_j ∖ R_j and R_j ∖ L_j. If B is a connected subgraph of G,
the indices j with X_j ∩ V(B) ≠ ∅ form an interval, and the sets
X_j ∩ V(B) for these j form a path decomposition of B with nonempty bags,
whose adhesion is at most that of the original one and whose induced bag
graphs are subgraphs of the original induced bag graphs.

**Proposition 6.1.** Let a ≥ 1 and i ≥ 0 be integers. If G has a path decomposition
of adhesion at most a all of whose induced bag graphs belong to 𝒰_i
(resp. 𝒱_i), then G ∈ 𝒰_{i+a−1} (resp. 𝒱_{i+a−1}).

*Proof.* Induction on a. Let B be a block of G, with the restricted
decomposition (Y_1, …, Y_r); its induced bag graphs lie in 𝒜_i by
Proposition 5.3. We show B ∈ 𝒜_{i+a−1}. Bundles lie in 𝒰_0; let B be
2-connected.

*a = 1.* For every j < r the sets L_j, R_j (formed with the Y's) meet in
at most one vertex and have no edge between their differences, so V(B)
lies in L_j or in R_j. Let j* be the least j with V(B) ⊆ L_j (L_r = V(B)).
If j* > 1 then V(B) ⊆ R_{j*−1}; in every case each vertex of B lies in a
bag of index at most j* and in a bag of index at least j*, hence in
Y_{j*}. So B is a subgraph of an induced bag graph and B ∈ 𝒜_i.

*a ≥ 2.* If r = 1 then B ∈ 𝒜_i. Let r ≥ 2. If Y_1 ∩ Y_r ≠ ∅ choose
s ∈ Y_1 ∩ Y_r and any t ≠ s; otherwise choose s ∈ Y_1 and t ∈ Y_r. Every
s–t path P meets every set Y_j ∩ Y_{j+1}: in the first case s lies in all
bags; in the second case either s or t lies in L_j ∩ R_j ⊆ Y_j ∩ Y_{j+1},
or s ∈ L_j ∖ R_j and t ∈ R_j ∖ L_j and P must pass through L_j ∩ R_j.
Hence the sets Y_j ∖ V(P) form a path decomposition of B − V(P) of
adhesion at most a − 1 whose induced bag graphs lie in 𝒜_i. By induction
B − V(P) ∈ 𝒜_{i+a−2} for every s–t path P, and Lemma 5.2 gives
B ∈ 𝒜_{i+a−1}. ∎

**Corollary 6.2 (pathwidth).** Let p ≥ 1 be an integer. Every graph of
pathwidth at most p
belongs to 𝒰_{p−1} ⊆ 𝒰_p, and graphs of pathwidth 0 belong to 𝒰_0.
Consequently τ*(G) ≤ c_1^{p−1} ≤ C^p for every connected graph G with an
edge of pathwidth at most p. (A real bound p ≥ 1 on the pathwidth may be
replaced by its integer part, because the pathwidth is an integer; so the bound
τ*(G) ≤ c_1^{p−1} holds for real p ≥ 1 as well.)

*Proof.* Induction on p. Graphs of pathwidth 0 have no edges. A
2-connected graph B with at least three vertices has pathwidth at least
2: in a decomposition into bags of at most two vertices, restricted to B
and with repeated bags removed, consecutive bags share at most one vertex,
and by the argument for a = 1 above B would lie in a single bag. Hence
every block of a graph of pathwidth at most 1 is a bundle, and the graph
lies in 𝒰_0. Let p ≥ 2 and let B be a
2-connected block of G with a restricted decomposition (Y_1, …, Y_r) into
bags of at most p + 1 vertices. Choose s, t as in the proof of
Proposition 6.1 (any s ≠ t if r = 1). Every s–t path P meets every bag:
this is clear for Y_1, Y_r and if s lies in all bags; otherwise, for
1 < j < r, the bag Y_j separates L_{j−1} ∖ Y_j from R_j ∖ Y_j. So
B − V(P) is either the graph without vertices, which lies in 𝒰_{p−2} because it
belongs to every class, or a nonempty graph covered by the sets Y_j ∖ V(P) of at
most p vertices; in the second case it has pathwidth at most p − 1 and lies in
𝒰_{p−2} by induction. (The first case occurs: K_3 with one bag, p = 2, has an
s–t path through all three vertices.) Lemma 5.2 gives B ∈ 𝒰_{p−1}. The bound on τ* is Proposition 5.1. ∎

### 6.2 The classes 𝒢_k

**Proposition 6.3.** 𝒢_k ⊆ 𝒱_k for every k ≥ 0.

*Proof.* Induction on k; 𝒢_0 = 𝒱_0. Let k ≥ 1, G ∈ 𝒢_k and let B be a
block of G that is not a bundle. B has a vertex v with
B − v ∈ 𝒢_{k−1} ⊆ 𝒱_{k−1}, and 𝒱_{k−1} is closed under subgraphs, so
Lemma 5.2 gives B ∈ 𝒱_k. ∎

### 6.3 Decorated binary ladders

The graphs T_h, L_h, Z_h and the classes 𝒫_r were defined in Section 0.1.
For a vertex u of T_h let Z(u)
be the subgraph of Z_h induced by all vertices belonging to tree vertices
in the subtree rooted at u; Z(u) ≅ Z_{h′}, where h′ is the height of that
subtree, and if u is not the root, Z(u) is joined to the rest of Z_h by
exactly two edges, the rails from (u, 0) and (u, 1) to the parent.

The definition of 𝒫_r is recursive and treats the blocks separately: the
path P is deleted from the block B alone, and the next round is applied to
B − V(P), for each block B on its own. It is a different matter to delete paths
from all blocks at once inside the whole graph, because two blocks can share a
cut vertex and the path chosen in one of them may contain it. A *simultaneous
round* on a graph G chooses in every block of G a simple path or nothing and
deletes the vertices of all chosen paths from G; the next round uses the blocks
of the remaining graph. For example, join to every vertex of Z_3 a new vertex
of degree one. Z_3 is a block of the resulting graph, and Z_3 ∉ 𝒫_1 by
Proposition 6.4(iii) below, so this graph is not in 𝒫_1; but the simultaneous
round that chooses the path formed by each new edge deletes all vertices. For
the ladders Z_h themselves rounds of both kinds fail, by (iii) and (iv) of
Proposition 6.4. Since a single vertex is a path, 𝒢_r ⊆ 𝒫_r by induction on r.

**Proposition 6.4.** (i) Z_h ∈ 𝒱_1 for every h ≥ 0.
(ii) τ(Z_h, ℓ) ≤ (2K + 1)(K + 2) for all h and all ℓ, and
d(Z_h) ≤ 4(2K + 1)(K + 2).
(iii) Z_h ∉ 𝒫_r whenever h ≥ 3r. In particular no class 𝒫_r and no class
𝒢_k contains all Z_h.
(iv) If h ≥ 3r, then every graph obtained from Z_h by r simultaneous rounds
contains K_4.

*Proof.* (i), (ii). L_h with terminals (ρ, 0), (ρ, 1), ρ the root, is the
network of the expression E(ρ), where E(u) = (rung at u) for a leaf u of
T_h and

  E(u) = (rung at u) ∥ (rail·(E(u_1)·rail)) ∥ (rail·(E(u_2)·rail))

for a vertex u with children u_1, u_2. By Lemma 4.12, L_h ∈ 𝒱_0, and
every series node of E(ρ) has a leaf child, so τ(L_h, l) ≤ K for all
lengths l by Lemma 4.5. Z_h is 2-connected (after deleting a
vertex, one of the two copies of T_h is intact and every other vertex has a
neighbour in it). Z_h is the expansion of L_h in which every
rail is replaced by itself and every rung by a K_4 with two terminals.
Deleting a terminal path from this K_4 leaves an edge, a vertex or
nothing, so the replacements are admissible over 𝒰_0 and Z_h ∈ 𝒱_1. For
every length function, the remainders R_e − V(P_e) have components of
stretch 1, so Proposition 3.3 with A = K, M = 1 gives
τ(Z_h, ℓ) ≤ (2K + 1)(K + 2). The bound on d(Z_h) follows from
(1 + d)/4 ≤ λ* ≤ τ* (Proposition 7.6 below, which does not depend on this
section).

(iii) *Claim.* Let u be a vertex of T_h whose subtree has height at least
3, and let P be a simple path of Z_h. Then u has a descendant c, three levels
below u, such that P is disjoint from Z(c).

The four subgraphs Z(g), g two levels below u, are pairwise disjoint and P
has at most two ends, so for one of them Z(g) contains no end of P. If P is
disjoint from Z(g), take any child of g. Otherwise P enters and leaves Z(g)
through its two boundary rails, each of which it uses once; so P uses both
of them, and each of the vertices (g, 0), (g, 1) is incident with at most
one further edge of P. Let c_1, c_2 be the children of g. As Z(c_i) contains
no end of P, if P meets Z(c_i) it uses both rails from (g, 0) and (g, 1) to
Z(c_i). This is possible for at most one i; take c to be the other child.

Now we prove by induction on r: *if G ⊆ Z_h contains Z(u) for a vertex u
whose subtree has height at least 3r, then G ∉ 𝒫_r.* For r = 0, G contains
the K_4 at u. Let r ≥ 1. Z(u) is 2-connected, so it lies in a block B of
G; by induction B ∉ 𝒫_{r−1}. If P is a path of B, the claim gives a
descendant c of u, three levels below, with Z(c) ⊆ B − V(P); the subtree
at c has height at least 3(r − 1), so B − V(P) ∉ 𝒫_{r−1} by induction.
Hence G ∉ 𝒫_r. With G = Z_h and u the root this is (iii).

(iv) We prove by induction on r: *if G ⊆ Z_h contains Z(u) for a vertex u whose
subtree has height at least 3r, then every graph obtained from G by r
simultaneous rounds contains K_4.* For r = 0, G contains the K_4 at u. Let
r ≥ 1, and let B be the block of G that contains the 2-connected graph Z(u). By
the claim, applied to the path P chosen in B, u has a descendant c, three levels
below, such that P is disjoint from Z(c) (any such c if nothing is chosen in B).
The paths chosen in the other blocks avoid Z(c) too. Indeed, the only edges of
Z_h between Z(u) and the rest are the rails from (u, 0) and (u, 1) to the parent
of u, so another block can meet Z(u) only at these two vertices. In detail, let v
be a vertex of Z(c). Since c is a proper descendant of u, every edge of G at v
lies in Z(u) and hence in B. Every vertex of a block is an end of an edge of that
block, and different blocks have no common edge; so v lies in no block other than
B. Therefore the graph G_1 left by the first round contains Z(c). It is a
subgraph of Z_h, and the subtree at c has height at least 3(r − 1), so the
induction hypothesis applies to G_1 and the remaining r − 1 rounds. With G = Z_h
and u the root this is (iv). ∎

## 7. Gradient projections: the first half of (IV)

Throughout this section G is a graph with a fixed orientation, ∂ its
incidence matrix, W = im ∂ᵀ ⊆ ℝ^E its gradient space and ‖x‖_ℓ =
max_e |x_e|/ℓ_e. A *projection onto W* is a linear map P of ℝ^E with
P² = P and im P = W; its norm ‖P‖_ℓ is the operator norm for ‖·‖_ℓ, that
is, max_e Σ_f |P_ef| ℓ_f/ℓ_e, and 0 if E is empty. The minimum λ(G, ℓ) is
attained. Loops may be present: gradients vanish on them. If G has no edge
except loops, then W = 0, the zero map is the only projection onto W, and
λ(G, ℓ) = 0.

**Lemma 7.1 (λ ≤ τ).** For every connected G with an edge and every ℓ,
λ(G, ℓ) ≤ τ(G, ℓ).

*Proof.* For a spanning tree T define P_T x = ∂ᵀφ, where φ(v) is the sum
of ±x_f along the path of T from a fixed root to v (sign + if f is
traversed forwards). P_T is linear, maps into W, and fixes every gradient.
For an edge e = uv, (P_T x)_e is the signed sum of x over the path of T
between u and v, so |(P_T x)_e| ≤ ‖x‖_ℓ·d_T(u, v). For a distribution μ of
stretch τ the average P = E_μ P_T is again a projection onto W, and
|(Px)_e| ≤ ‖x‖_ℓ E_μ d_T(u, v) ≤ τ ℓ_e ‖x‖_ℓ. ∎

**Lemma 7.2 (routing duality).** Let G be connected. The map P ↦ Q, where
Pᵀ = Q∂, is a bijection between the projections onto W and the linear
oblivious routings, and ‖P‖_ℓ equals the ratio of Q. Hence λ(G, ℓ) is the
least ratio of a linear oblivious routing on (G, ℓ).

*Proof.* W^⊥ = ker ∂. If P is a projection onto W, then
ker Pᵀ = (im P)^⊥ = ker ∂, so Pᵀ = Q∂ for a unique linear map Q defined on
im ∂, the space of zero-sum demands; and P∂ᵀ = ∂ᵀ gives ∂Pᵀ = ∂, that is
∂Q∂ = ∂, so ∂Qb = b for all demands b. Conversely, if ∂Qb = b for all b,
then Q∂ is idempotent with kernel ker ∂, so P = (Q∂)ᵀ is idempotent with
image (ker ∂)^⊥ = W. The norm dual to ‖·‖_ℓ under the standard pairing is
‖f‖_{1,ℓ} = Σ_e ℓ_e|f_e|, and ‖P‖_ℓ is the operator norm of Pᵀ for
‖·‖_{1,ℓ}:

  ‖P‖_ℓ = sup_f ‖Q∂f‖_{1,ℓ}/‖f‖_{1,ℓ} = sup_{b ≠ 0} ‖Qb‖_{1,ℓ}/min{‖f‖_{1,ℓ} : ∂f = b}.

Here the first supremum ranges over f ≠ 0. For each fixed b ≠ 0 the
quotient is largest for a cheapest flow with ∂f = b. Nonzero flows with
∂f = 0 give quotient zero. If G has only one
vertex, then ∂ = 0, W = 0 and b = 0 is the only demand; then P = 0 and Q = 0 are
the only projection and the only routing, and the norm and the ratio are both 0
by the conventions of Section 0.1. ∎

**Lemma 7.3 (minors).** (i) Deleting loops, or replacing a class of
parallel edges by one edge of the least length in the class, does not
change λ(G, ℓ). (ii) If G′ is obtained from G by deleting or contracting
an edge, or deleting an isolated vertex, then λ*(G′) ≤ λ*(G). Hence
λ*(Z) ≤ λ*(G) whenever Z is a minor of G.

*Proof.* λ*(G) is finite: the gradient space splits over the components
of G, and for a connected graph Lemma 7.1 applies with a minimum spanning
tree T, which has d_T(u, v) ≤ (|V| − 1)ℓ_uv for every edge uv.

(i) A projection may be assumed to ignore a loop coordinate and to return
0 on it. Let e, e′ be parallel with ℓ_e ≤ ℓ_{e′}. Put σ = 1 if e and e′ are
oriented alike and σ = −1 if they have opposite orientations; every gradient x
of G satisfies x_{e′} = σx_e. From a projection P for G − e′ we get one for G by
ignoring the input coordinate e′ and returning σ times the output of P at e as
the output at e′; it maps into the gradients of G and fixes them. From a
projection P for G we get one for G − e′ by extending an input x by the
coordinate x_{e′} := σx_e, applying P and forgetting the coordinate e′; a gradient
of G − e′ is extended to a gradient of G in this way, so it is fixed.
Neither operation increases the norm, because |σ| = 1 and ℓ_e ≤ ℓ_{e′}.

(ii) *Deletion.* Let ℓ be a length function on G − e, and for L > 0 let
P_L be a projection for G of least norm for the lengths (ℓ, ℓ_e = L);
‖P_L‖ ≤ λ*(G). Let P′_L x be the restriction to E ∖ {e} of P_L(x, 0). It is
the restriction of a gradient of G, hence a gradient of G − e, and
‖P′_L‖_ℓ ≤ λ*(G). If x is a gradient of G − e with potential φ and
x_e = φ(head e) − φ(tail e), then (x, x_e) is a gradient of G and
(x, 0) = (x, x_e) − (0, x_e), so P′_L x differs from x by the restriction of
P_L(0, x_e), whose norm is at most λ*(G)|x_e|/L. A limit point of the
bounded family P′_L, L → ∞, is a projection onto the gradient space of
G − e of norm at most λ*(G).

*Contraction.* Let e be a non-loop and ℓ a length function on G/e (edges
parallel to e become loops of G/e; by (i) they may be kept). The gradients
of G/e are the restrictions of the gradients of G that vanish on e. For
δ > 0 let P_δ be a projection for G of least norm for the lengths
(ℓ, ℓ_e = δ) and let P′_δ x be the restriction of P_δ(x, 0). Then
‖P′_δ‖_ℓ ≤ λ*(G), P′_δ fixes the gradients of G/e, and P_δ(x, 0) is a
gradient of G whose coordinate e is at most λ*(G)‖x‖_ℓ δ in absolute
value. A limit point for δ → 0 maps into the restrictions of gradients of
G vanishing on e, and is a projection onto the gradient space of G/e of
norm at most λ*(G). ∎

**Lemma 7.4 (diamonds).** λ(D_h, 1) ≥ (h − 1)/2 for every h ≥ 1.

*Proof.* Orient every edge of D_h from the first terminal towards the
second. D_h has 4^h edges; for 0 ≤ t ≤ h it is obtained from D_{h−t} by
replacing every edge by a copy of D_t, and E(D_t) is the union of 2^t
edge-disjoint terminal paths (induction on t). So for every gradient g
and every copy X of D_t in D_h,

  Σ_{f ∈ X} g_f = 2^t·(drop of the potential of g across X).   (7.1)

Let P be a projection onto the gradient space, with matrix (P_fe). Its
norm is the largest row sum of |P|, hence at least the average row sum
4^{−h} Σ_{f,e} |P_fe|.

Fix t with 1 ≤ t ≤ h − 1 and a copy of D_{t+1} in D_h; it consists of two
branches, each formed by two copies of D_t in series. Take one branch,
with copies X_1 (first) and X_2 (second); call this a *pair of level t*.
Each X_k consists of two branches Y_{k1}, Y_{k2}, each formed by two
copies of D_{t−1} in series and having 2·4^{t−1} edges. Let u be +1 on
E(X_1), −1 on E(X_2) and 0 elsewhere. It is a gradient: its potential
rises by one along every edge of X_1, falls by one along every edge of
X_2, and vanishes outside. Write u = u_11 + u_12 − u_21 − u_22 with
u_kl the indicator of E(Y_kl), and put

  M_{(kl),(ij)} = Σ_{f ∈ Y_kl} (P u_ij)_f,   so that |M_{(kl),(ij)}| ≤ Σ_{f ∈ Y_kl} Σ_{e ∈ Y_ij} |P_fe|.

Since P u_ij is a gradient, (7.1) applied to the two halves of a branch
shows that M_{(k1),(ij)} = M_{(k2),(ij)} (both equal 2^{t−1} times the drop
across X_k). So in every column (ij) of the 4 × 4 matrix M the four
entries have absolute values α, α, β, β, and the diagonal entry accounts
for at most half of the column sum of |M|. On the other hand Pu = u gives,
for every row (kl), Σ_{ij} ±M_{(kl),(ij)} = Σ_{f ∈ Y_kl} u_f = ±2·4^{t−1},
hence Σ_{ij} |M_{(kl),(ij)}| ≥ 2·4^{t−1} and Σ |M| ≥ 2·4^t. Therefore

  Σ {|P_fe| : f, e in different sets among Y_11, Y_12, Y_21, Y_22} ≥ 4^t.   (7.2)

There are 2·4^{h−t−1} pairs of level t. The sets of positions (f, e)
counted in (7.2) for different pairs are disjoint: pairs of the same
level have disjoint edge sets. Let a pair of a lower level t′ < t meet a
pair of level t. It is a branch of a copy D′ of D_{t′+1}, and since
t′ + 1 ≤ t, D′ lies inside X_1 or X_2, say in X_k. If t′ + 1 = t then
D′ = X_k and the lower pair is Y_k1 or Y_k2; if t′ + 1 ≤ t − 1 then D′ lies
inside one of the four copies of D_{t−1} of X_k. In both cases the lower
pair lies inside a single set Y_kl, so all its positions have f and e in
the same Y_kl, and these positions are not counted in (7.2) for the pair of
level t. Summing (7.2),

  Σ_{f,e} |P_fe| ≥ Σ_{t=1}^{h−1} 2·4^{h−t−1}·4^t = (h − 1)·4^h/2,

and ‖P‖ ≥ (h − 1)/2. ∎

No symmetry of D_h beyond the exchange of the two branches of a copy enters
this proof: the averaging over rows only uses that the largest row sum of
|P| is at least the average row sum.

**Proposition 7.6.** For every connected loopless graph G with an edge,

  (1 + d(G))/4 ≤ λ*(G) ≤ τ*(G).

*Proof.* The upper bound is Lemma 7.1. Since G has an edge that is not a loop,
its gradient space is not zero. A projection onto a nonzero space
has norm at least 1, so λ*(G) ≥ 1. (For a graph all of whose edges are loops,
λ* = 0 and d = 0, and the lower bound fails.) If d = d(G) ≥ 1, D_d is a minor of G,
so λ*(G) ≥ λ(D_d, 1) ≥ (d − 1)/2 by Lemmas 7.3 and 7.4. Finally
max{1, (d − 1)/2} ≥ (1 + d)/4 for every d ≥ 0. ∎

## 8. Recovery instances: the second half of (IV)

### 8.1 The four quantities

Fix an instance: unknowns q ∈ ℝ^n, a connected simple graph of reports on
{0, …, n} with edge set E, widths ε ∈ (0, ∞)^E, and a forest B ⊆ E with
(0, n) ∈ B. For v ∈ ℝ^n let φ_v(j) = v_1 + … + v_j be its *potential* on
{0, …, n}; then (Av)_e = φ_v(j) − φ_v(i) for a report e = (i, j), and
v_r = φ_v(r) − φ_v(r − 1). Since the report graph is connected, A is
injective. The feasible observations are the vectors y = Aq + η with
|η_e| ≤ ε_e; they contain a neighbourhood of 0 in ℝ^E. The worst-case
error of an estimator z is sup ‖z(Aq + η) − q‖_∞ over all q and all such
η. Put

  S = ker A_B,
  F = max_r dist_ε(r − 1, r),
  U = max {m(ξ) : ξ ∈ ℝ^B, |ξ_b| ≤ ε_b},   m(ξ) = min {‖v‖_∞ : A_B v = ξ},

where dist_ε is the distance in the report graph with edge lengths ε.

**Lemma 8.1.** (i) A_B maps ℝ^n onto ℝ^B, so m(ξ) is defined.
(ii) S is the gradient space of the contracted atomic graph H, when ℝ^n
is identified with ℝ^{E(H)} (coordinate r is the atom (r − 1, r), oriented
from r − 1 to r). Hence the least norm of a projection of (ℝ^n, ‖·‖_∞)
onto S is λ(H, 1) = λ(H^s, 1).
(iii) max {v_r : |(Av)_e| ≤ ε_e for all e ∈ E} = dist_ε(r − 1, r).

*Proof.* (i) Given ξ, choose φ on every component of the forest B with
the prescribed differences along its edges, and let v be the vector with
potential φ. (ii) A_B v = 0 says that φ_v is constant on the components
of B, that is, φ_v is a function on V(H); and v is its gradient on H. The
last equality is Lemma 7.3(i). (iii) If |Av| ≤ ε then φ_v changes by at
most ε_e along every report, so v_r = φ_v(r) − φ_v(r − 1) ≤
dist_ε(r − 1, r). Equality holds for the potential φ(j) = dist_ε(r − 1, j). ∎

**Lemma 8.2 (nonlinear bounds).** max{F, U} ≤ N ≤ 2F + U.

*Proof.* N ≥ F: by Lemma 8.1(iii) choose r and v with |Av| ≤ ε and
v_r = F. The observation y = 0 is feasible for q = v (η = −Av) and for
q = −v, and ‖z(0) − v‖_∞ + ‖z(0) + v‖_∞ ≥ 2‖v‖_∞ ≥ 2F.

N ≥ U: let ξ attain U, and observe y = Aq + η with η_B = ξ. The error
w = z(y) − q satisfies A_B w = y_B − A_B q = ξ, so ‖w‖_∞ ≥ m(ξ) = U.

N ≤ 2F + U: for a feasible y choose any q̂ with |Aq̂ − y| ≤ ε, put
ξ = y_B − A_B q̂ (so |ξ| ≤ ε_B) and z(y) = q̂ + w, where A_B w = ξ and
‖w‖_∞ = m(ξ) ≤ U. Then A_B z(y) = y_B. If q is the true vector,
|A(q̂ − q)| ≤ 2ε, so ‖q̂ − q‖_∞ ≤ 2F by Lemma 8.1(iii), and
‖z(y) − q‖_∞ ≤ 2F + U. ∎

A linear estimator is z(y) = Gy. It is exact on noiseless data iff
GA = I; it satisfies A_B z(y) = y_B on the feasible observations iff
A_B G = Π_B, the coordinate projection ℝ^E → ℝ^B, because the feasible
observations span ℝ^E. If GA = I, then z(Aq + η) − q = Gη for all q and η, so
the worst-case error is
‖G‖_ε := max_r Σ_e |G_re| ε_e.
If GA ≠ I, the error (GA − I)q + Gη is unbounded in q, whatever the value of
‖G‖_ε; so the formula is used only for estimators with GA = I, as the
definition of L requires.

**Lemma 8.3 (linear upper bound).** For every projection P of ℝ^n onto
S, L ≤ ‖P‖_∞ F + (1 + ‖P‖_∞) U. Consequently

  L/N ≤ 1 + 2λ(H, 1).

*Proof.* Let Z_0 be the E-indexed matrix whose row r is the signed
indicator of a shortest path from r − 1 to r in the report graph (for
lengths ε); then Z_0 A = I and ‖Z_0‖_ε = F. Let V be any linear map
ℝ^B → ℝ^n with A_B V = I (Lemma 8.1(i)), and put

  G = P Z_0 + (I − P) V Π_B.

Then A_B G = A_B V Π_B = Π_B, because A_B P = 0. Also
GA = P + (I − P) V A_B, and (I − P)(V A_B − I) = 0 because
A_B(V A_B − I) = 0 means that V A_B − I maps into S, which I − P
annihilates; so GA = I. For |η| ≤ ε we have ‖P Z_0 η‖_∞ ≤ ‖P‖ F, and
(I − P) V η_B = (I − P) w for every w with A_B w = η_B, in particular for
one with ‖w‖_∞ = m(η_B) ≤ U; so ‖(I − P) V η_B‖_∞ ≤ (1 + ‖P‖) U. The last
statement follows with Lemma 8.2 and Lemma 8.1(ii):
L ≤ λ·max{F, U} + (1 + λ) max{F, U} ≤ (1 + 2λ) N for λ = λ(H, 1). ∎

**Lemma 8.4 (linear lower bound).** If all widths are 1 and every report
is an atom or protected (and all atoms are reports), then L ≥ λ(H, 1),
F = 1, and L/N ≥ λ(H, 1)/(2 + U).

*Proof.* Let G satisfy GA = I and A_B G = Π_B, and put P = I − G_B A_B,
where G_B consists of the columns of G indexed by B. Then Pv = v for
v ∈ S, and A_B P = A_B − (A_B G_B) A_B = 0, so P is a projection onto S.
The rows of A at the atoms form the identity matrix, so GA = I reads
Σ_{atoms e ∉ B} G_e a_e + G_B A_B = I, where a_e is the row of e; thus the
column of P at coordinate r is the column of G at the atom (r − 1, r) if
this atom is not protected, and is 0 otherwise. Hence
‖P‖_∞ ≤ max_r Σ_e |G_re| = ‖G‖_ε, and λ(H, 1) ≤ L by Lemma 8.1(ii).
F = 1 because the atoms are reports of width 1 and all widths are 1.
Finally N ≤ 2 + U by Lemma 8.2. ∎

### 8.2 Subdivisions and Euler tours

**Lemma 8.5 (subdivisions).** Let G be a graph (loops allowed), let
m ∈ ℤ^E, m ≥ 1, and let G′ be obtained from G by replacing every edge e by
a path of m_e edges. For a loop e at a vertex v this means that both ends of a
new path with m_e edges are identified with v, so that e is replaced by a closed
chain through v: a loop if m_e = 1, two parallel edges if m_e = 2, and a cycle
with m_e edges if m_e ≥ 3. The closed chain is still called the path of e. Then

  λ(G, m) ≤ λ(G′, 1) ≤ 2 + λ(G, m).

Moreover ℓ ↦ λ(G, ℓ) is continuous, and
sup {λ(G, m) : m ∈ ℤ^E, m ≥ 2} = λ*(G).

*Proof.* Orient the edges of the path of e like e. Let
J : ℝ^{E(G)} → ℝ^{E(G′)} spread x_e equally, (Jx)_f = x_e/m_e for f on
the path of e, and let Σ : ℝ^{E(G′)} → ℝ^{E(G)} sum along the paths. Then
‖Jx‖_∞ = ‖x‖_m (‖·‖_∞ is the norm for unit lengths),
‖Σy‖_m ≤ ‖y‖_∞, ΣJ = I, and both maps send gradients to gradients. (For a
loop e a gradient x of G has x_e = 0, and Jx vanishes on the closed chain of e;
a gradient y of G′ has signed sum 0 along this closed chain, so (Σy)_e = 0.) If P′
is a projection for (G′, 1), then ΣP′J is a projection for (G, m) of norm
at most ‖P′‖; this proves the first inequality. If P is a projection for
(G, m), put

  P′y = JPΣy + (y − JΣy).

The vector y − JΣy sums to zero along every path, also along the closed chain
of a loop, so it is the gradient
of a function vanishing at the vertices of G. Hence P′ maps into the
gradients of G′; it fixes them, because for a gradient y the vector Σy is
a gradient of G; and ‖P′y‖_∞ ≤ ‖P‖‖y‖_∞ + 2‖y‖_∞.

If ℓ ≤ ℓ′ ≤ (1 + θ)ℓ coordinatewise, the norms ‖·‖_ℓ and ‖·‖_{ℓ′} differ
by a factor at most 1 + θ, so the norms of any operator differ by a
factor at most (1 + θ)², and λ is continuous; it is also invariant under
scaling ℓ. Every ℓ is approximated in ratio by integer vectors m ≥ 2. ∎

**Lemma 8.6 (Euler-tour instances).** Let G′ be a connected simple graph
with at least one edge. There is an instance with all widths 1, all of
whose reports are atoms or protected, such that H^s = G′ and U ≤ 2.
Consequently its price satisfies L/N ≥ λ(G′, 1)/4. If G′ arises from a
connected loopless graph G with an edge by replacing every edge by a path
with at least two edges, the instance can be chosen with U ≤ 3/2, and then
L/N ≥ 2λ(G′, 1)/7.

*Proof.* Doubling every edge of G′ gives a connected graph with even
degrees; let x_0, x_1, …, x_n = x_0 be a closed walk traversing each of
its edges once, n = 2|E(G′)| ≥ 2. Let the reports be the n atoms and, for
every vertex u of G′ with positions i_1 < i_2 < … < i_p (the indices i
with x_i = u), the pairs (i_1, i_2), (i_1, i_3), …, (i_1, i_p); the latter
form B. No pair of B is an atom, since consecutive positions carry
different vertices; B is a forest of stars and contains (0, n). The
components of B are the sets of positions of the vertices of G′, so H is
G′ with every edge doubled and H^s = G′. Given ξ with |ξ_b| ≤ 1, let φ be
0 at the first position of every vertex and ξ_{(i_1, i_k)} at the position
i_k; the vector v with potential φ satisfies A_B v = ξ and ‖v‖_∞ ≤ 2. So
U ≤ 2, and Lemma 8.4 gives L/N ≥ λ(H, 1)/4 = λ(G′, 1)/4 (Lemma 7.3(i)).

Now let G′ be a subdivision of G as in the last statement, and start the
closed walk at a vertex x_0 of G. A subdividing vertex u has degree 2 in
G′, hence degree 4 after doubling, and it is not x_0 = x_n; so it has
exactly two positions i_1 < i_2. Change φ at these positions to −ξ/2 and
ξ/2, where ξ = ξ_{(i_1, i_2)}; the other values of φ stay as before, and
still φ(0) = 0 and A_B v = ξ. Every edge of G′ has a subdividing vertex as
an end, so every atom has an end at which |φ| ≤ 1/2, while |φ| ≤ 1
everywhere. Hence ‖v‖_∞ ≤ 3/2, U ≤ 3/2, and Lemma 8.4 gives
L/N ≥ λ(H, 1)/(7/2). ∎

**Proposition 8.7.** For every connected loopless graph G with an edge,

  λ*(G)/4 ≤ R_sub(G) ≤ 5 + 2λ*(G).

Moreover there is a single instance with all widths 1, all of whose
reports are atoms or protected, for which H^s is a subdivision of G and
L/N ≥ λ*(G)/4.

*Proof.* Upper bound: for a unit-width instance for which H^s is a
subdivision G′ of G with path sizes m_e, Lemmas 8.3, 8.1(ii) and 8.5 give
L/N ≤ 1 + 2λ(G′, 1) ≤ 1 + 2(2 + λ(G, m)) ≤ 5 + 2λ*(G).

Lower bound: λ*(G) is finite and positive (Lemma 7.3 and its proof, and
G has an edge), so by Lemma 8.5 there is an m ∈ ℤ^E, m ≥ 2, with
λ(G, m) ≥ (7/8)λ*(G). The subdivision G′ of G with path sizes m is simple,
also if G has parallel edges. The second instance of Lemma 8.6 has
H^s = G′ and, by Lemma 8.5, price at least
2λ(G′, 1)/7 ≥ 2λ(G, m)/7 ≥ (2/7)(7/8)λ*(G) = λ*(G)/4. ∎

**Corollary 8.8 (the four properties).** Let k ≥ 0 and let 𝒦 ⊆ 𝒱_k be a
nonempty collection of connected graphs with an edge. The following are
equivalent: (a) sup_𝒦 d < ∞; (b) sup_𝒦 τ* < ∞; (c) sup_𝒦 λ* < ∞, that is,
the optimal linear oblivious routing ratios are bounded over all graphs
of 𝒦 and all length functions; (d) sup_𝒦 R_sub < ∞.

*Proof.* (a) ⇒ (b) by Proposition 5.1; (b) ⇒ (c) and (c) ⇒ (a) by
Proposition 7.6; (c) ⇔ (d) by Proposition 8.7. The reformulation in (c)
is Lemma 7.2. ∎

Proposition 7.6, Lemma 7.2, Proposition 8.7 and Corollary 8.8 together
are part (IV). Statement (IV′) is the last statement of Proposition 8.7
together with λ*(G) ≥ (1 + d(G))/4.

## 9. Crossing graphs: proof of (V)

### 9.1 The upper bounds

An interval (i, j) is identified with its set of atoms {i + 1, …, j}. Two
intervals that do not cross are nested or disjoint as sets of atoms.

**Lemma 9.1 (non-crossing families).** Let B′ be a forest of intervals
containing (0, n), no two of which cross, and let H′ be the path
0, 1, …, n with the vertices of every component of B′ identified. For
I ∈ B′ let O(I) be the set of atoms of I lying in no member of B′
properly contained in I. Then the sets O(I) are nonempty and partition
the atoms; each O(I) is the edge set of a cycle C_I of H′ (a loop if
|O(I)| = 1, two parallel edges if |O(I)| = 2); and H′ has no other
cycles. Deleting from every C_I one edge, chosen uniformly and
independently, gives a random spanning tree T′ of H′ such that an atom
r ∈ O(I) is absent with probability 1/|O(I)|, and then its ends are at
distance |O(I)| − 1 in T′.

*Proof.* The sets O(I) are pairwise disjoint, and they cover the atoms
because every atom lies in a smallest member of B′. The rows a_I of A,
I ∈ B′, are linearly independent because B′ is a forest (Lemma 8.1(i)).
If I_1, …, I_p are the maximal members of B′ properly contained in I,
the indicator vector of O(I) is a_I − a_{I_1} − … − a_{I_p} ≠ 0; so
O(I) ≠ ∅. Walk along the path from the left end of I to its right end,
jumping from the left end of each I_k to its right end, which is the same
vertex of H′: this traverses exactly the atoms of O(I) and returns to the
initial vertex of H′. So the atoms of O(I) form a closed walk C_I in H′
without repeated edges, and the |B′| closed walks C_I partition E(H′).
H′ is connected with n edges and n + 1 − |B′| vertices, so its cycle
space over the field of two elements has dimension |B′|. Each C_I is an
edge-disjoint union of at least one cycle; all cycles obtained in this
way are pairwise edge-disjoint, hence independent, so there are at most
|B′| of them. Therefore every C_I is a cycle and the C_I form a basis of
the cycle space. A cycle of H′ is a sum of some of the C_I, that is, an
edge-disjoint union of them, and so it is one of them. The statement
about T′ follows: T′ is connected and has no cycle. ∎

**Lemma 9.2 (few vertices).** Let (K, ℓ) be a connected graph with
lengths, possibly with loops and parallel edges, on s vertices. Then
λ(K, ℓ) ≤ 18·H_s, where H_s = 1 + 1/2 + … + 1/s.

*Proof.* For s = 1 the gradient space is zero. Let s ≥ 2 and let d be
the shortest-path metric. For all vertices a, b fix a shortest path
γ(a, b) from a to b. For x ∈ ℝ^E and a
path γ let x(γ) be the signed sum of x along γ; |x(γ)| is at most ‖x‖_ℓ
times the length of γ, and x(γ(a, b)) = ψ(b) − ψ(a) if x is the gradient
of ψ.

Let π be a linear order of V and β ∈ [1, 2]. For j ∈ ℤ and a vertex v let
c_j(v) be the π-first vertex u with d(u, v) ≤ β2^j. Choose integers
j_0 < j_1 with 2^{j_0+1} less than all distances between distinct
vertices and 2^{j_1} at least the diameter; then c_{j_0}(v) = v and
c_{j_1}(v) is the π-first vertex u_0, for all v. Put

  φ(v) = Σ_{j=j_0}^{j_1−1} x(γ(c_{j+1}(v), c_j(v))),   P_{π,β} x = ∂ᵀφ.

P_{π,β} is linear and maps into the gradient space; if x is the gradient
of ψ, the sum telescopes to φ(v) = ψ(v) − ψ(u_0), so P_{π,β} x = x.

Let e = vw be an edge that is not a loop, and δ = d(v, w) ≤ ℓ_e. Call j
*bad* if c_j(v) ≠ c_j(w). The j-th terms of φ(v) and φ(w) agree unless j
or j + 1 is bad, and each is at most 3β2^j ‖x‖_ℓ in absolute value,
because d(c_{j+1}(v), c_j(v)) ≤ β2^{j+1} + β2^j. Hence

  |(P_{π,β} x)_e| ≤ ‖x‖_ℓ Σ_j 6β2^j (1[j bad] + 1[j + 1 bad]) ≤ 9‖x‖_ℓ Σ_j β2^j 1[j bad].

Now let π be uniformly random and β uniform on [1, 2], independently. For
a vertex u let a_u ≤ b_u be its distances to v and w in increasing order;
b_u − a_u ≤ δ. Number the vertices u_1, …, u_s so that a_{u_1} ≤ … ≤
a_{u_s}, and write a_i, b_i for a_{u_i}, b_{u_i}. Suppose j is bad, and
let u be the π-first vertex with a_u ≤ β2^j. Then u is c_j(v) or c_j(w),
and it is not both, so a_u ≤ β2^j < b_u. If u = u_i, then u_i precedes
u_1, …, u_{i−1} in π, because these vertices also satisfy a ≤ β2^j; this
has probability 1/i for every value of β. Therefore

  E Σ_j β2^j 1[j bad] ≤ Σ_{i=1}^s (1/i) Σ_j E_β (β2^j 1[a_i ≤ β2^j < b_i]) ≤ Σ_{i=1}^s (1/i)·2(b_i − a_i) ≤ 2δ H_s,

where the middle step substitutes ρ = β2^j:
E_β (β2^j 1[a_i ≤ β2^j < b_i]) = ∫_{2^j}^{2^{j+1}} (ρ/2^j) 1[a_i ≤ ρ < b_i] dρ,
and ρ/2^j ≤ 2. So E|(P_{π,β} x)_e| ≤ 18 H_s δ ‖x‖_ℓ ≤ 18 H_s ℓ_e ‖x‖_ℓ, and
the average of the P_{π,β} is a projection onto the gradient space of
norm at most 18 H_s. ∎

**Lemma 9.3 (spanning subgraphs).** Let H be connected, H_0 a connected
spanning subgraph of H, and P_0 a projection onto the gradient space of
H_0 for unit lengths. For x ∈ ℝ^{E(H)} let φ be a potential of
P_0(x restricted to E(H_0)) and put Px = ∂_Hᵀ φ. Then P is a projection
onto the gradient space of H, |(Px)_e| ≤ ‖P_0‖‖x‖_∞ for e ∈ E(H_0), and
|(Px)_e| ≤ ‖P_0‖‖x‖_∞·d_{H_0}(u, v) for every other edge e = uv.

*Proof.* φ is determined up to a constant because H_0 is connected and
spanning. If x is a gradient of H, its restriction is a gradient of H_0
with the same potential, so Px = x. For e = uv, φ(u) − φ(v) is the signed
sum of the gradient P_0(x|E(H_0)) along a shortest path of H_0. ∎

**Proposition 9.4 (upper bounds).** Consider any instance, with
contracted atomic graph H, and let ν be the matching number of its
crossing graph. Then

  λ(H, 1) ≤ 2 if ν = 0,   λ(H, 1) ≤ 2(2 + 18·H_{8ν}) if ν ≥ 1,

and consequently L/N ≤ 231 + 72 log(1 + ν). If moreover H^s ∈ 𝒱_k, then
L/N ≤ 1 + 2c_1^k C_0 (1 + d(H^s)).

*Proof.* Let M* be a maximum matching of the crossing graph, B″ the set
of the 2ν intervals covered by M*, and B′ = B ∖ B″. The intervals of
B′ ∖ {(0, n)} are pairwise non-adjacent in the crossing graph, since M*
is maximal, and (0, n) crosses nothing; so Lemma 9.1 applies to B′. H is
obtained from H′ by identifying, for every (i, j) ∈ B″, the vertices of
H′ containing i and j. Call these at most 4ν vertices of H′ *marked*.

If ν = 0 then H = H′, and the random tree T′ of Lemma 9.1 has stretch
(1 − 1/m) + (m − 1)/m < 2 on an atom of a cycle of length m ≥ 2; so
λ(H, 1) < 2 by Lemma 7.1, applied to H without its loops (Lemma 7.3(i);
if all edges of H are loops, λ(H, 1) = 0).

Let ν ≥ 1 and fix an outcome T′. Let H_0 be the image of T′ in H; it is
a connected spanning subgraph of H. Let T_c be the smallest subtree of
T′ containing all marked vertices. An edge of T′ outside T_c separates no
two marked vertices, so it is a bridge of H_0; hence the gradient space
of H_0 is the direct sum of the gradient space of the image T_c/∼ of T_c
and of the coordinate space of the edges outside T_c. Call the marked
vertices and the vertices of degree at least 3 of T_c *retained*, and call a
path of T_c with at least one edge a *chain* if its two ends are retained and
none of its interior vertices is retained. All leaves of T_c are marked, so a
vertex of T_c that is not retained has degree 2 in T_c; hence every edge of T_c
lies in exactly one chain. Let T_s be the tree whose vertices are the retained
vertices and whose edges are the chains, each joining its two ends; T_c arises
from T_s by replacing every edge by its chain. All
leaves of T_c are marked, so T_s has at most 4ν + (4ν − 2) vertices.
T_c/∼ is obtained from K = T_s/∼, a connected graph on at most 8ν
vertices, by replacing every edge by a path in the sense of Lemma 8.5: the
identification ∼ concerns marked vertices only, so the interior vertices of the
chains stay distinct, and the path that replaces an edge of K is the image of
the corresponding chain. An edge of T_s becomes a loop of K exactly when the two
ends of its chain are identified, and this loop is replaced by a closed chain. A
path of T_c with identified ends that has a retained interior vertex is not an
edge of T_s and gives no loop by itself; it is a union of several chains, and
each of them is replaced separately. (For example, let T_c be the path 0, 1, 2, 3
with all vertices marked, and let ∼ identify 0 with 2 and 1 with 3. Then
T_s = T_c, and K has two vertices joined by three parallel edges and no loop; the
path 0, 1, 2 is mapped onto two of these edges.) By Lemmas
8.5 and 9.2, which allow loops,
λ(T_c/∼, 1) ≤ 2 + 18·H_{8ν}, so H_0 has a projection P_0 with
‖P_0‖ ≤ 2 + 18·H_{8ν}. Let P^{(T′)} be the projection for H given by Lemma
9.3. For an atom r in a cycle of length m of H′ we get
|(P^{(T′)}x)_r| ≤ ‖P_0‖‖x‖_∞ if r ∈ T′, and
|(P^{(T′)}x)_r| ≤ ‖P_0‖‖x‖_∞ (m − 1) if r ∉ T′, because the path of T′
between the ends of r is mapped onto a walk of H_0. Averaging over T′
gives a projection of norm less than 2(2 + 18·H_{8ν}).

For the price use Lemma 8.3: L/N ≤ 1 + 2λ(H, 1). If ν = 0 this is at most
5; if ν ≥ 1 it is at most 9 + 72·H_{8ν} ≤ 9 + 72(1 + log 8 + log ν)
< 231 + 72 log(1 + ν). The last statement follows from Lemma 8.3, Lemma
7.1 and Proposition 5.1 applied to the connected graph H^s (if H^s has no
edge, λ(H, 1) = 0). ∎

### 9.2 The nested words

Let h ≥ 1 and n = 6^h. A *node of level t* (0 ≤ t ≤ h) is one of the
6^{h−t} intervals (p, p + 6^t) with p divisible by 6^t; it has six
*children* of level t − 1 if t ≥ 1, with end points p = p_0 < p_1 < … <
p_6 = p + 6^t, and three *pairs* (p_0, p_2), (p_2, p_4), (p_4, p_6). The
instance 𝒲_h has the n atoms as reports and

  B = {(0, n)} ∪ {(p_0, p_4), (p_2, p_6) : nodes of level t ≥ 1},

all with width 1. There are m_h = (6^h − 1)/5 nodes of level at least 1.

**Lemma 9.5.** (i) B is a forest containing no atom, and the crossing
graph of 𝒲_h is a perfect matching with m_h edges.
(ii) U ≤ 2, hence N ≤ 4 and L/N ≥ λ(H, 1)/4.

*Proof.* The two intervals of a node cross. Intervals of different nodes
do not: the nodes are disjoint or nested, and an interval of a node lying
inside a child of another node is contained in or disjoint from each
interval of that node, whose end points are end points of children. No
interval of B is an atom, since its length is n or 4·6^{t−1} ≥ 4.

Let ξ ∈ ℝ^B. We construct v with A_B v = ξ by assigning to every node a
*total* (the sum of v over its atoms), starting with ξ_{(0,n)} for the
node (0, n). If a node of level t ≥ 1 has total f and its two intervals
carry the values d′ = ξ_{(p_0,p_4)} and e′ = ξ_{(p_2,p_6)}, give its three
pairs the totals f − e′, d′ + e′ − f, f − d′ and each child half of the
total of its pair. The totals of the nodes of level 0 define v, and
A_B v = ξ. So A_B is onto, the rows of A_B are independent, and B is a
forest (a cycle in B would give a vanishing signed sum of rows). If
|ξ| ≤ 1, then by induction from the node (0, n) downwards the totals of all
nodes are at most 2 in absolute value: |f| ≤ 2 gives pair totals of absolute
value at most 3, 4, 3, which may exceed 2, and the children, which are nodes,
get half of these, hence totals of absolute value at most 2. The coordinates of
v are the totals of the nodes of level 0. So ‖v‖_∞ ≤ 2 and U ≤ 2; the rest is Lemma 8.4. ∎

**Lemma 9.6 (the quotient).** Let Θ_t be the two-terminal network defined
by: Θ_0 is one edge, and Θ_t consists of three parallel branches, each
formed by two copies of Θ_{t−1} in series. The contracted atomic graph H
of 𝒲_h is Θ_h with its two terminals identified, and H, hence H^s, is a
minor of D_{2h+1}.

*Proof.* For a node I of level t let Θ(I) be the path of its atoms with
the identifications prescribed by the intervals of B belonging to I and
to the nodes inside I, and with terminals the two end points of I. Then
Θ(I) is one edge for t = 0. For t ≥ 1 the intervals of I identify p_0
with p_4 and p_2 with p_6; calling these two vertices a and b, the six
children give copies of Θ_{t−1} from a to p_1 and from p_1 to b, from b
to p_3 and from p_3 to a, from a to p_5 and from p_5 to b. Each Θ_{t−1}
is symmetric under exchanging its terminals, by induction; so
Θ(I) ≅ Θ_t with terminals a ∋ p_0 and b ∋ p_6. Finally (0, n) identifies
the two terminals of Θ((0, n)).

Say that a network N′ is a terminal minor of N as in Section 4.2. Three
parallel paths of length two form a terminal minor of D_2: in each of the
two branches of D_2 contract a terminal path of the second copy of D_1
and delete the rest of that copy; this leaves four parallel paths of
length two, and one is deleted. Since D_{2t} is D_2 with every edge
replaced by D_{2t−2}, and Θ_t is the network of three parallel paths of
length two with every edge replaced by Θ_{t−1}, induction (performing the
operations inside the replacing copies) shows that Θ_h is a terminal
minor of D_{2h}. Now D_{2h+1} has two branches, each formed by two copies
of D_{2h}; reduce the first copy of the first branch to Θ_h, contract a
path from its second terminal through the second copy and back through
the other branch to its first terminal, and delete everything else. The
result is H. ∎

**Lemma 9.7.** For the instance 𝒲_h, λ(H, 1) ≥ 2(h − 1)/3.

*Proof.* Recall S = ker A_B ⊆ ℝ^n. For a node I and v ∈ ℝ^n write v(I)
for the sum of v over the atoms of I.

(a) If v ∈ S and I is a node of level t, then Σ_{r ∈ I} |v_r| ≥ 3^t |v(I)|.
Indeed, for t ≥ 1 the two intervals of I give that the pairs of I have
the sums v(I), −v(I), v(I); so the six children satisfy
Σ |v(child)| ≥ 3|v(I)|, and induction applies.

(b) Define vectors v_t ∈ {−1, 1}^{6^t} by v_0 = (1) and v_t = (v_{t−1},
v_{t−1}, −v_{t−1}, −v_{t−1}, v_{t−1}, v_{t−1}). The sum of v_t is 2^t, and
v_t, placed on a node of level t, satisfies the homogeneous conditions of
all intervals belonging to that node and the nodes inside it.

Let 1 ≤ t ≤ h − 1 and let X_1, X_2 be the two children forming a pair of
a node of level t + 1; call this a *pair of level t*. Let u be v_t on
X_1, −v_t on X_2 and 0 elsewhere. By (b), u ∈ S: the conditions inside
X_1 and X_2 hold, and every other interval of B contains both X_1 and X_2
or neither. Each X_k has three pairs Y_k1, Y_k2, Y_k3; let u_kl be the
restriction of u to Y_kl, so u is the sum of the six vectors u_kl. Let P
be a projection onto S and put

  M_{(kl),(ij)} = Σ_{r ∈ Y_kl} (P u_ij)_r.

Since P u_ij ∈ S, the three sums over the pairs of X_k are g, −g, g; so
in every column of the 6 × 6 matrix M the absolute values are α, α, α, β,
β, β, and the diagonal entry accounts for at most one third of the column
sum of |M|. On the other hand Pu = u, and the sum of u over Y_kl is ±2^t;
so every row of |M| has sum at least 2^t, Σ|M| ≥ 6·2^t, and the
off-diagonal entries of |M| sum to at least 4·2^t. For (kl) ≠ (ij), part
(a), applied to P u_ij ∈ S and the two children forming Y_kl, gives

  Σ_{r ∈ Y_kl} Σ_{q ∈ Y_ij} |P_rq| ≥ Σ_{r ∈ Y_kl} |(P u_ij)_r| ≥ 3^{t−1} |M_{(kl),(ij)}|,

because the coordinates of u_ij are ±1 on Y_ij and 0 elsewhere. Hence

  Σ {|P_rq| : r, q in different pairs among the six Y_kl} ≥ 3^{t−1}·4·2^t = 8·6^{t−1}.   (9.1)

There are 3·6^{h−t−1} pairs of level t, and the sets of positions (r, q)
counted in (9.1) for different pairs are disjoint, exactly as in the
proof of Lemma 7.4: a pair of a lower level that meets X_1 ∪ X_2 lies
inside one Y_kl. Summing,

  Σ_{r,q} |P_rq| ≥ Σ_{t=1}^{h−1} 3·6^{h−t−1}·8·6^{t−1} = (h − 1)·(2/3)·6^h,

so some row of |P| has sum at least 2(h − 1)/3. ∎

### 9.3 Proof of (V)

Let 𝒞 ⊆ 𝒱_k be minor-closed and contain the one-vertex graph, let J be a
finite simple graph, and put d = d(𝒞) ≤ ∞, ν = ν(J) and
μ = min{d, log(1 + ν)}.

*Upper bounds.* Let an instance have H^s ∈ 𝒞 and a crossing graph
isomorphic to a subgraph of J; the matching number of the crossing graph
is at most ν. By Proposition 9.4,

  L/N ≤ min{231 + 72 log(1 + ν), 1 + 2c_1^k C_0 (1 + d)}.

If μ = log(1 + ν), the first bound is at most 231(1 + μ) ≤ C^{k+1}(1 + μ).
If μ = d, the second bound is at most (1 + 2c_1^k C_0)(1 + d) ≤
C^{k+1}(1 + μ), because 1 + 2·16002·24003^k ≤ 10^{5(k+1)}. Without the
condition on the crossing graph only the second bound is used:
R(𝒞) ≤ C^{k+1}(1 + d).

*Two small instances.* (1) n = 2, reports (0, 1), (1, 2), (0, 2), all of
width 1, B = {(0, 2), (0, 1)}. Here B is a path, H consists of one vertex
with two loops, H^s is the one-vertex graph, and the crossing graph is a
single vertex. The conditions z_1 = y_{01}, z_1 + z_2 = y_{02} determine the
estimator; it is linear and exact on noiseless data, so L = N (= 2). (2) n =
2, the same reports, B = {(0, 2)}: H^s = K_2, the crossing graph has no
vertex, and L/N ≥ 1, because every estimator admitted for L is admitted for
N, and N ≥ F > 0 by Lemma 8.2. So R(𝒞) ≥ 1; R(𝒞, J) ≥ 1 if J has a vertex,
by (1); and R(𝒞, J) ≥ 1 if 𝒞 contains a graph with an edge, hence K_2, by
(2).

*Lower bounds.* Let h ≥ 1 satisfy 2h + 1 ≤ d and m_h ≤ ν. Some G ∈ 𝒞 has
d(G) ≥ 2h + 1, so D_{2h+1}, being a minor of D_{d(G)} and hence of G,
belongs to 𝒞; by Lemma 9.6 the instance 𝒲_h has H^s ∈ 𝒞. Its crossing
graph is a perfect matching with m_h ≤ ν edges, which is isomorphic to a
subgraph of J. By Lemmas 9.5 and 9.7 its price is at least
λ(H, 1)/4 ≥ (h − 1)/6. Hence

  R(𝒞, J) ≥ max{1, (h* − 1)/6},

where h* is the largest such h, which exists if there is any, because m_h ≤ ν
bounds h (and R(𝒞, J) ≥ 1 if there is none). We
claim that this is at least (1 + μ)/18. This is clear if μ ≤ 17. Let
μ > 17. The largest h with (6^h − 1)/5 ≤ ν is at least
log(1 + ν)/log 6 − 1 ≥ μ/2 − 1, because 6^h ≤ 1 + ν implies m_h ≤ ν and
log 6 < 2. If d < ∞, the largest h with 2h + 1 ≤ d is at least
(d − 2)/2 ≥ μ/2 − 1; if d = ∞, the condition 2h + 1 ≤ d holds for every h and
is no restriction. A number h that satisfies one of the two conditions can be
replaced by any smaller one, so h* is the smaller of the two largest values if
d < ∞, and the largest h with m_h ≤ ν if d = ∞. In both cases
h* ≥ μ/2 − 1 > 7, and

  (h* − 1)/6 ≥ μ/12 − 1/3 ≥ (1 + μ)/18   for μ ≥ 14.

This proves R(𝒞, J) ≥ c(1 + μ) with c = 1/18, and in fact that a single
instance has price at least c(1 + μ): one of the two small instances if
μ ≤ 17, and 𝒲_{h*} if μ > 17. For R(𝒞) the condition m_h ≤ ν is dropped.
If d < ∞, the same computation with μ = d gives a single instance of price
at least (1 + d)/18 (for μ ≤ 17 the small instance (1), whose H^s = K_1
always belongs to 𝒞). If d = ∞, every 𝒲_h is admitted, its price is at
least (h − 1)/6, and R(𝒞) = ∞. All instances used have unit widths and only
atomic and protected reports, and their crossing graphs are perfect
matchings, a single vertex, or without vertices. This proves (V) and
(V′). ∎

**Remark 9.8 (the excluded case).** If J has no vertex, an admissible
instance must have B = {(0, n)}; then H is a cycle of length n ≥ 2 and
H^s has an edge. So if in addition every graph of 𝒞 is edgeless, no
instance is admitted and R(𝒞, J) is a supremum over the empty family, which is
0 by the convention of Section 0.1, so that the lower bound in (V) fails. This
is why (V) assumes that J has a vertex or that 𝒞 contains a graph with an
edge.

## 10. Three facts about the definitions

(The original document has here a description of finite computations by a
program, with a lemma about the test that the program uses. By its own words
no proof in Sections 0–9 uses them, so they are left out of this copy,
together with a remark in Section 7 that refers to them.)

**(F1)** *The least stretch τ(G, ℓ) of a connected graph G with positive
lengths ℓ is attained, and τ*(G) is a real number.* G has finitely many
spanning trees, and at least one. The distributions on them form a compact
simplex. On it the stretch is a maximum of finitely many linear functions,
or the constant 1 if G has no edge. So it attains its minimum. If G has no
edge, τ*(G) = 1. Let G have an edge, let ℓ be given, and let T be a spanning
tree of least total length. For an edge e = uv of G every edge on the path
of T from u to v has length at most ℓ_e, since otherwise exchanging it for e
would give a shorter spanning tree. Hence d_T(u, v) ≤ (|V(G)| − 1) ℓ_e, and
τ(G, ℓ) ≤ |V(G)| − 1 for every ℓ. Also τ(G, ℓ) ≥ 1, because an edge e = uv
of least length has d_{T′}(u, v) ≥ d_G(u, v) = ℓ_e for every spanning tree
T′. So 1 ≤ τ*(G) ≤ |V(G)| − 1.

**(F2)** *d(G) is a natural number, and for h ≥ 1 the diamond D_h is a minor
of G^s if and only if h ≤ d(G).* D_h has 4^h edges, and a minor of a finite
graph has at most as many edges as the graph. So only finitely many D_h are
minors of G^s, and d(G) is a natural number. D_h is a minor of D_{h+1}:
delete all vertices of one branch of D_{h+1} except the two terminals, and
contract the second copy of D_h in the other branch, which is connected, to
one vertex; the first copy of D_h remains. A minor of a minor is a minor, so
D_h is a minor of G^s for 1 ≤ h ≤ d(G). By the choice of d(G) no D_h with
h > d(G) is.

**(F3)** *0 < N ≤ L < ∞ for every recovery instance.* Every estimator that is
admitted for L is admitted for N, so N ≤ L. By Lemma 8.2, N ≥ F, and F > 0
because F is a distance between different vertices for positive lengths. By
Lemma 8.3, L ≤ ‖P‖_∞ F + (1 + ‖P‖_∞) U for any projection P onto S, and the
right side is finite. So L/N is a real number and at least 1.

## 11. Results used without proof

* [Du] R. J. Duffin, Topology of series-parallel networks, J. Math. Anal.
  Appl. 10 (1965), 303–318: Theorem 4.1 above. (A proof from Menger's
  theorem is included: Lemma 0.4 and the proof of Theorem 4.1.)
* Menger's theorem (K. Menger, Zur allgemeinen Kurventheorie, Fund. Math.
  10 (1927), 96–115): for sets A, B of vertices of a finite graph, the
  largest number of pairwise disjoint A–B paths equals the least number of
  vertices meeting all A–B paths. Used in Lemma 0.4 and Proposition 5.3,
  including the consequence that two edges of a 2-connected graph lie on a
  common cycle. Separately, a nonseparable subgraph lies in a block by
  finite maximality.
* Euler's theorem: a connected graph all of whose degrees are even has a
  closed walk traversing every edge exactly once. Used in Lemma 8.6.
* Duality of norms in finite dimension: the operator norm of a matrix for
  a norm equals the operator norm of its transpose for the dual norm. Used
  in Lemma 7.2.
