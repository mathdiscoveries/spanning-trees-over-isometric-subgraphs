/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.Graph.Maps
public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Combinatorics.Graph.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.EReal.Inv
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Random spanning trees, network substitution and interval-sum recovery: definitions

The file defines finite multigraphs with walks, blocks and minors, the classes `𝒰_k`, `𝒱_k`, `𝒢_k` and `𝒫_r`, the decorated
ladders and path decompositions, random spanning trees and their stretch, projections onto the gradient space and linear
oblivious routings, the diamond networks, and the recovery instances with their prices. `Challenge.lean` repeats these
definitions word for word.
-/

@[expose] public section

open scoped Graph

noncomputable section

namespace SpanningTreesIsometricSubgraphsNetwork

/-! ## Multigraphs, walks and distances

A graph is a Mathlib multigraph `G : Graph α β`: a vertex set `V(G)` in the type `α`, an edge set `E(G)` in the type
`β`, and the relation `G.IsLink e x y`, "the edge `e` joins `x` and `y`". Subgraphs of `G` are graphs `H ≤ G` on the
same two types, so a length function `ℓ : β → ℝ` for `G` is also one for each of its subgraphs. -/

/-- The graphs of this file: finitely many vertices, finitely many edges, no loops. Parallel edges are allowed, and so
is the graph without vertices. -/
def IsFiniteLoopless {α β : Type} (G : Graph α β) : Prop :=
  V(G).Finite ∧ E(G).Finite ∧ G.Loopless

/-- `IsWalk G x p y`: the list `p` of steps is a walk of `G` from `x` to `y`. A step is a pair `(e, z)`: go along the
edge `e` to its end `z`. The empty list is the walk of length zero at a vertex of `G`. -/
def IsWalk {α β : Type} (G : Graph α β) : α → List (β × α) → α → Prop
  | x, [], y => x ∈ V(G) ∧ x = y
  | x, a :: p, y => G.IsLink a.1 x a.2 ∧ IsWalk G a.2 p y

/-- The vertices visited by a walk that starts at `x` and has the steps `p`, both ends included. -/
def walkSupport {α β : Type} (x : α) (p : List (β × α)) : List α :=
  x :: p.map Prod.snd

/-- A simple path from `x` to `y`: a walk that visits no vertex twice. -/
def IsPath {α β : Type} (G : Graph α β) (x : α) (p : List (β × α)) (y : α) : Prop :=
  IsWalk G x p y ∧ (walkSupport x p).Nodup

/-- The length of a walk: the sum of the lengths of its edges, with multiplicity. -/
def walkLength {α β : Type} (ℓ : β → ℝ) (p : List (β × α)) : ℝ :=
  (p.map fun a => ℓ a.1).sum

/-- The shortest-path distance `d_G(x, y)` for the edge lengths `ℓ`. It is used for vertices of a connected graph. -/
def pathDist {α β : Type} (G : Graph α β) (ℓ : β → ℝ) (x y : α) : ℝ :=
  sInf {r : ℝ | ∃ p, IsWalk G x p y ∧ r = walkLength ℓ p}

/-- A connected graph: it has a vertex, and any two of its vertices are joined by a walk. -/
def IsConn {α β : Type} (G : Graph α β) : Prop :=
  V(G).Nonempty ∧ ∀ x ∈ V(G), ∀ y ∈ V(G), ∃ p, IsWalk G x p y

/-- `F` is a connected component of `G`: a maximal connected subgraph. -/
def IsComponent {α β : Type} (F G : Graph α β) : Prop :=
  Maximal (fun K : Graph α β => K ≤ G ∧ IsConn K) F

/-- A nonseparable graph: connected, with at least one edge and without a cut vertex, that is, deleting any one vertex
leaves a connected graph. It is used for loopless graphs. -/
def IsNonseparable {α β : Type} (G : Graph α β) : Prop :=
  IsConn G ∧ E(G).Nonempty ∧ ∀ v ∈ V(G), IsConn (G.deleteVerts {v})

/-- `B` is a block of `G`: a maximal nonseparable subgraph. -/
def IsBlock {α β : Type} (B G : Graph α β) : Prop :=
  Maximal (fun K : Graph α β => K ≤ G ∧ IsNonseparable K) B

/-- The underlying simple graph `G^s`: the vertices of `G`, and one edge for each pair of different adjacent vertices.
Loops are dropped and each class of parallel edges becomes one edge. -/
def simplification {α β : Type} (G : Graph α β) : Graph V(G) (Sym2 V(G)) :=
  Graph.ofSimpleGraph G.toSimpleGraph

/-! ## Minors and classes of graphs -/

/-- `Z` is a minor of `G`. The vertices `z` of `Z` have pairwise disjoint branch sets `S z` that induce connected
subgraphs of `G`, and different edges `e` of `Z` are represented by different edges `φ e` of `G` that join the branch
sets of the ends of `e`. The graph `Z` has no loops, because loops made by a contraction are discarded. The two graphs
may live on different types, so every graph isomorphic to a minor of `G` is a minor of `G`. -/
def IsMinor {α β α' β' : Type} (Z : Graph α' β') (G : Graph α β) : Prop :=
  Z.Loopless ∧ ∃ (S : α' → Set α) (φ : E(Z) → β),
    (∀ z ∈ V(Z), S z ⊆ V(G) ∧ IsConn (G.induce (S z))) ∧
    (∀ z ∈ V(Z), ∀ w ∈ V(Z), z ≠ w → Disjoint (S z) (S w)) ∧
    Function.Injective φ ∧
    ∀ (e : E(Z)) (z w : α'), Z.IsLink e z w → ∃ x ∈ S z, ∃ y ∈ S w, G.IsLink (φ e) x y

open Classical in
/-- Contraction of an edge with the ends `x` and `y`: the vertex `y` is identified with `x`, and all loops are
discarded, the contracted edge and its parallel edges among them. Other parallel edges are kept. -/
def contractEdge {α β : Type} (G : Graph α β) (x y : α) : Graph α β :=
  (G.map (Function.update id y x)).deleteEdges
    {e | ∃ v, (G.map (Function.update id y x)).IsLoopAt e v}

/-- A class of graphs: a property of graphs on arbitrary types of vertices and edges. -/
abbrev GraphClass : Type 1 := ∀ ⦃α β : Type⦄, Graph α β → Prop

/-- A class of graphs that contains every minor of each of its members. -/
def IsMinorClosed (C : GraphClass) : Prop :=
  ∀ ⦃α β α' β' : Type⦄ (G : Graph α β) (Z : Graph α' β'), C G → IsMinor Z G → C Z

/-- The supremum of a quantity over all graphs of a class. -/
def supOver (C : GraphClass) (f : ∀ ⦃α β : Type⦄, Graph α β → EReal) : EReal :=
  sSup {r : EReal | ∃ (α β : Type) (G : Graph α β), C G ∧ r = f G}

/-! ## Two-terminal networks, expansions and the classes `𝒰_k`, `𝒱_k`, `𝒢_k`, `𝒫_r` -/

/-- A two-terminal network `(R; s, t)`: a connected finite loopless graph with two different vertices `s` and `t`, its
terminals. -/
def IsNetwork {α β : Type} (R : Graph α β) (s t : α) : Prop :=
  IsFiniteLoopless R ∧ IsConn R ∧ s ∈ V(R) ∧ t ∈ V(R) ∧ s ≠ t

/-- `(R; s, t)` is admissible over the class `A`: for every simple path from `s` to `t`, deleting all of its vertices,
`s` and `t` among them, leaves a graph of `A`. -/
def IsAdmissible (A : GraphClass) {α β : Type} (R : Graph α β) (s t : α) : Prop :=
  ∀ p, IsPath R s p t → A (R.deleteVerts {v | v ∈ walkSupport s p})

/-- `G` is the expansion of `Q` in which every edge `e` of `Q` is replaced by the two-terminal network
`(R e; s e, t e)`. The terminals are the ends of `e`. The interiors `V(R e) \ {s e, t e}` contain no vertex of `Q` and
are pairwise disjoint, and different networks have no common edge. The vertices of `G` are those of `Q` and of the
networks, and the edges of `G` are those of the networks. -/
structure IsExpansion {α β γ : Type} (G : Graph α β) (Q : Graph α γ) (R : γ → Graph α β) (s t : γ → α) : Prop where
  ends : ∀ e ∈ E(Q), Q.IsLink e (s e) (t e)
  network : ∀ e ∈ E(Q), IsNetwork (R e) (s e) (t e)
  interior_core : ∀ e ∈ E(Q), Disjoint (V(R e) \ {s e, t e}) V(Q)
  interiors : ∀ e ∈ E(Q), ∀ f ∈ E(Q), e ≠ f → Disjoint (V(R e) \ {s e, t e}) (V(R f) \ {s f, t f})
  edges : ∀ e ∈ E(Q), ∀ f ∈ E(Q), e ≠ f → Disjoint E(R e) E(R f)
  vertexSet_eq : V(G) = V(Q) ∪ ⋃ e ∈ E(Q), V(R e)
  isLink_iff : ∀ f x y, G.IsLink f x y ↔ ∃ e ∈ E(Q), (R e).IsLink f x y

/-- `B` is an expansion of a connected finite loopless graph of the class `C` by networks that are admissible over the
class `A`. -/
def IsExpansionOver (C A : GraphClass) {α β : Type} (B : Graph α β) : Prop :=
  ∃ (γ : Type) (Q : Graph α γ) (R : γ → Graph α β) (s t : γ → α),
    IsFiniteLoopless Q ∧ IsConn Q ∧ C Q ∧ IsExpansion B Q R s t ∧
      ∀ e ∈ E(Q), IsAdmissible A (R e) (s e) (t e)

/-- The classes `𝒰_k`. A graph is in `𝒰_0` if its underlying simple graph is a forest. A graph is in `𝒰_(k+1)` if
each of its blocks is in `𝒰_k` or is an expansion of a connected graph of `𝒰_i` by networks admissible over `𝒰_j`, for
some `i, j ≥ 0` with `i + j + 1 ≤ k + 1`. -/
def classU : ℕ → GraphClass
  | 0, _, _, G => IsFiniteLoopless G ∧ G.toSimpleGraph.IsAcyclic
  | k + 1, _, _, G => IsFiniteLoopless G ∧ ∀ B, IsBlock B G →
      classU k B ∨ ∃ i j, ∃ _ : i + j + 1 ≤ k + 1, IsExpansionOver (classU i) (classU j) B
termination_by k => k
decreasing_by all_goals omega

/-- The classes `𝒱_k`. A graph is in `𝒱_0` if it has no `K_4` minor. A graph is in `𝒱_(k+1)` if each of its blocks is
in `𝒱_k`, or is an expansion of a connected graph of `𝒱_i` by networks admissible over `𝒰_j`, or is an expansion of a
connected graph of `𝒰_i` by networks admissible over `𝒱_j`, for some `i, j ≥ 0` with `i + j + 1 ≤ k + 1`. -/
def classV : ℕ → GraphClass
  | 0, _, _, G => IsFiniteLoopless G ∧ ¬ IsMinor (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))) G
  | k + 1, _, _, G => IsFiniteLoopless G ∧ ∀ B, IsBlock B G →
      classV k B ∨ ∃ i j, ∃ _ : i + j + 1 ≤ k + 1,
        IsExpansionOver (classV i) (classU j) B ∨ IsExpansionOver (classU i) (classV j) B
termination_by k => k
decreasing_by all_goals omega

/-- The apex classes `𝒢_k`: `𝒢_0 = 𝒱_0`, and a graph is in `𝒢_(k+1)` if every block `B` of it has a vertex `v` with
`B - v` in `𝒢_k`. -/
def apexClass : ℕ → GraphClass
  | 0, _, _, G => classV 0 G
  | k + 1, _, _, G => IsFiniteLoopless G ∧ ∀ B, IsBlock B G → ∃ v ∈ V(B), apexClass k (B.deleteVerts {v})

/-- The path-deletion classes `𝒫_r`: `𝒫_0 = 𝒱_0`, and a graph is in `𝒫_(r+1)` if every block `B` of it is in `𝒫_r` or
has a simple path such that deleting the vertices of the path from `B` leaves a graph of `𝒫_r`. -/
def pathDeletionClass : ℕ → GraphClass
  | 0, _, _, G => classV 0 G
  | r + 1, _, _, G => IsFiniteLoopless G ∧ ∀ B, IsBlock B G →
      pathDeletionClass r B ∨
        ∃ x p y, IsPath B x p y ∧ pathDeletionClass r (B.deleteVerts {v | v ∈ walkSupport x p})

/-! ## Decorated binary ladders and path decompositions -/

/-- The infinite decorated ladder. A node of the infinite binary tree is a list `u` of Booleans, and its two children are
`b :: u`. Each node `u` carries four vertices: `(u, 0)` and `(u, 1)`, the ends of the rung at `u`, and `(u, 2)` and
`(u, 3)`, the vertices called `x_u` and `y_u` in the text. These four are pairwise adjacent. For a child `b :: u` of `u`
and `i = 0, 1` there is the rail from `(u, i)` to `(b :: u, i)`. -/
def infiniteLadder : SimpleGraph (List Bool × Fin 4) :=
  SimpleGraph.fromRel fun x y => x.1 = y.1 ∨ (x.2 = y.2 ∧ (x.2 = 0 ∨ x.2 = 1) ∧ ∃ b, y.1 = b :: x.1)

/-- The decorated binary ladder `Z_h`: the part of the infinite decorated ladder over the complete binary tree of height
`h`, whose nodes are the lists of length at most `h`. -/
def decoratedLadder (h : ℕ) : Graph (List Bool × Fin 4) (Sym2 (List Bool × Fin 4)) :=
  (Graph.ofSimpleGraph infiniteLadder).induce {v | v.1.length ≤ h}

/-- The bags `X 0, …, X (m - 1)` form a path decomposition of `G`: they are sets of vertices of `G`, every vertex is in some
bag, both ends of every edge are in a common bag, and the indices of the bags that contain a given vertex form an
interval. Empty bags are allowed, and `m = 0` is allowed too: the sequence without bags is a path decomposition of the graph
without vertices and of no other graph. -/
structure IsPathDecomposition {α β : Type} (G : Graph α β) {m : ℕ} (X : Fin m → Set α) : Prop where
  subset : ∀ j, X j ⊆ V(G)
  vertex : ∀ v ∈ V(G), ∃ j, v ∈ X j
  edge : ∀ e x y, G.IsLink e x y → ∃ j, x ∈ X j ∧ y ∈ X j
  interval : ∀ v ∈ V(G), {j | v ∈ X j}.OrdConnected

/-- The adhesion of a sequence of bags `X 0, …, X (m - 1)`: the largest number of common elements of two consecutive bags,
and `0` if `m ≤ 1`. -/
def adhesion {α : Type} {m : ℕ} (X : Fin m → Set α) : ℕ :=
  Finset.univ.sup fun j : Fin m => if h : (j : ℕ) + 1 < m then (X j ∩ X ⟨j + 1, h⟩).ncard else 0

/-- The pathwidth of a finite graph with at least one vertex: the least value of `max_j |X j| - 1` over all path
decompositions. (The truncated subtraction plays no role, since some bag is nonempty. The graph without vertices gets
the value `0`.) -/
def pathwidth {α β : Type} (G : Graph α β) : ℕ :=
  sInf {w : ℕ | ∃ (m : ℕ) (X : Fin m → Set α), IsPathDecomposition G X ∧
    w = (Finset.univ.sup fun j => (X j).ncard) - 1}

/-! ## Random spanning trees and stretch -/

/-- The subgraph `X` of `G` is isometric: distances inside `X` are the distances of `G`. -/
def IsIsometric {α β : Type} (X G : Graph α β) (ℓ : β → ℝ) : Prop :=
  X ≤ G ∧ ∀ x ∈ V(X), ∀ y ∈ V(X), pathDist X ℓ x y = pathDist G ℓ x y

/-- `T` is a spanning tree of the finite graph `G`: a connected subgraph with all vertices of `G`, in which the number of
edges is one less than the number of vertices. -/
def IsSpanningTree {α β : Type} (T G : Graph α β) : Prop :=
  T ≤ G ∧ V(T) = V(G) ∧ IsConn T ∧ E(T).ncard + 1 = V(T).ncard

/-- `μ` is a probability distribution on the spanning trees of `G`. -/
def IsTreeLaw {α β : Type} (G : Graph α β) (μ : PMF (Graph α β)) : Prop :=
  ∀ T ∈ μ.support, IsSpanningTree T G

/-- The expected distance `E_μ[d_T(x, y)]` in the random tree `T`. The sum has finitely many nonzero terms when `μ` is a
distribution on the spanning trees of a finite graph. -/
def expectedDist {α β : Type} (μ : PMF (Graph α β)) (ℓ : β → ℝ) (x y : α) : ℝ :=
  ∑' T, (μ T).toReal * pathDist T ℓ x y

open Classical in
/-- The stretch of `μ`: the maximum over the edges `e = xy` of `G` of `E_μ[d_T(x, y)] / ℓ e`. For a graph without edges
it is `1` by convention. -/
def stretch {α β : Type} (G : Graph α β) (ℓ : β → ℝ) (μ : PMF (Graph α β)) : ℝ :=
  if E(G) = ∅ then 1
  else sSup {r : ℝ | ∃ e x y, G.IsLink e x y ∧ r = expectedDist μ ℓ x y / ℓ e}

/-- `τ(G, ℓ)`: the infimum of the stretches of the distributions on the spanning trees of `G`. For a connected finite loopless
graph with positive edge lengths it is attained, see `least_stretch_attained`. -/
def treeStretch {α β : Type} (G : Graph α β) (ℓ : β → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ μ, IsTreeLaw G μ ∧ r = stretch G ℓ μ}

/-- `τ*(G)`: the supremum of `τ(G, ℓ)` over all positive edge lengths, as an extended real number. -/
def treeStretchSup ⦃α β : Type⦄ (G : Graph α β) : EReal :=
  ⨆ (ℓ : β → ℝ) (_ : ∀ e ∈ E(G), 0 < ℓ e), (treeStretch G ℓ : EReal)

/-! ## Gradients, projections and linear oblivious routings -/

/-- `tl e` and `hd e` are the tail and the head of the edge `e` in an orientation of `G`. -/
def IsOrientation {α β : Type} (G : Graph α β) (tl hd : E(G) → α) : Prop :=
  ∀ e : E(G), G.IsLink e (tl e) (hd e)

/-- The gradient space: the vectors `x_e = φ(hd e) - φ(tl e)` for potentials `φ`. On a loop a gradient vanishes. -/
def gradientSpace {α β : Type} {G : Graph α β} (tl hd : E(G) → α) : Submodule ℝ (E(G) → ℝ) :=
  LinearMap.range (LinearMap.pi (φ := fun _ : E(G) => ℝ) fun e : E(G) =>
    ((LinearMap.proj (hd e) : (α → ℝ) →ₗ[ℝ] ℝ) - (LinearMap.proj (tl e) : (α → ℝ) →ₗ[ℝ] ℝ)))

/-- The weighted maximum norm `‖x‖_ℓ = max_e |x_e| / ℓ_e`. It is `0` if there is no edge. -/
def maxNorm {α β : Type} {G : Graph α β} (ℓ : β → ℝ) (x : E(G) → ℝ) : ℝ :=
  ⨆ e : E(G), |x e| / ℓ e

/-- The operator norm of a linear map of the edge space for the weighted maximum norm. It is `0` if there is no edge. -/
def operatorNorm {α β : Type} {G : Graph α β} (ℓ : β → ℝ) (P : (E(G) → ℝ) →ₗ[ℝ] (E(G) → ℝ)) : ℝ :=
  sInf {c : ℝ | 0 ≤ c ∧ ∀ x, maxNorm ℓ (P x) ≤ c * maxNorm ℓ x}

/-- `P` is a linear projection of the edge space onto the gradient space: `P² = P`, and the image is the gradient
space. -/
def IsGradientProjection {α β : Type} {G : Graph α β} (tl hd : E(G) → α)
    (P : (E(G) → ℝ) →ₗ[ℝ] (E(G) → ℝ)) : Prop :=
  P ∘ₗ P = P ∧ LinearMap.range P = gradientSpace tl hd

/-- `λ(G, ℓ)`: the least operator norm of a linear projection onto the gradient space. The definition minimises over the
orientation as well. For a connected finite loopless graph with at least one edge and positive edge lengths,
`routing_duality` gives the same least value for each orientation, so any fixed orientation may be used. -/
def projectionNorm {α β : Type} (G : Graph α β) (ℓ : β → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ tl hd, IsOrientation G tl hd ∧ ∃ P, IsGradientProjection tl hd P ∧ r = operatorNorm ℓ P}

/-- `λ*(G)`: the supremum of `λ(G, ℓ)` over all positive edge lengths, as an extended real number. -/
def projectionNormSup ⦃α β : Type⦄ (G : Graph α β) : EReal :=
  ⨆ (ℓ : β → ℝ) (_ : ∀ e ∈ E(G), 0 < ℓ e), (projectionNorm G ℓ : EReal)

open Classical in
/-- The vertex-edge incidence matrix `∂`: `+1` at the head and `-1` at the tail of each edge. -/
def incidence {α β : Type} {G : Graph α β} (tl hd : E(G) → α) : Matrix V(G) E(G) ℝ :=
  fun v e => (if hd e = v then 1 else 0) - (if tl e = v then 1 else 0)

/-- The zero-sum vertex demands: vectors `b` with `∑_v b_v = 0`. -/
def zeroSumDemands {α β : Type} (G : Graph α β) [Fintype V(G)] : Submodule ℝ (V(G) → ℝ) :=
  LinearMap.ker (∑ v : V(G), (LinearMap.proj v : (V(G) → ℝ) →ₗ[ℝ] ℝ))

/-- The weighted sum norm `‖f‖_(1,ℓ) = ∑_e ℓ_e |f_e|` of a flow. -/
def sumNorm {α β : Type} {G : Graph α β} [Fintype E(G)] (ℓ : β → ℝ) (f : E(G) → ℝ) : ℝ :=
  ∑ e : E(G), ℓ e * |f e|

/-- `Q` is a linear oblivious routing: it sends every zero-sum demand `b` linearly to a flow `Q b` with
`∂ (Q b) = b`. -/
def IsLinearRouting {α β : Type} {G : Graph α β} [Fintype V(G)] [Fintype E(G)] (tl hd : E(G) → α)
    (Q : zeroSumDemands G →ₗ[ℝ] (E(G) → ℝ)) : Prop :=
  ∀ b, (incidence tl hd).mulVec (Q b) = b

/-- The infimum of `‖f‖_(1,ℓ)` over the flows `f` with `∂ f = b`. It is used for demands `b` that some flow satisfies. -/
def routingCost {α β : Type} {G : Graph α β} [Fintype E(G)] (ℓ : β → ℝ) (tl hd : E(G) → α)
    (b : V(G) → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ f : E(G) → ℝ, (incidence tl hd).mulVec f = b ∧ r = sumNorm ℓ f}

/-- The ratio of a linear oblivious routing: the supremum over the zero-sum demands `b ≠ 0` of the cost of `Q b`
divided by the infimum of the costs of the flows for `b`. It is `0` if `b = 0` is the only zero-sum demand. -/
def routingRatio {α β : Type} {G : Graph α β} [Fintype V(G)] [Fintype E(G)] (ℓ : β → ℝ) (tl hd : E(G) → α)
    (Q : zeroSumDemands G →ₗ[ℝ] (E(G) → ℝ)) : ℝ :=
  sSup {r : ℝ | ∃ b : zeroSumDemands G, b ≠ 0 ∧ r = sumNorm ℓ (Q b) / routingCost ℓ tl hd b}

/-! ## Diamonds and diamond height -/

/-- The vertices of the diamond networks: the two terminals, and the middle vertices. In `D_h` the copies of smaller
diamonds are addressed by words `w` of letters `(b, i)`, where `b` chooses one of the two parallel branches and `i` the
first (`false`) or second (`true`) copy in that branch. The last letter of `w` is the outermost choice. `mid w b` is the
middle vertex of the branch `b` in the copy with address `w`. -/
inductive DiamondVertex : Type
  | source
  | sink
  | mid (w : List (Bool × Bool)) (b : Bool)

/-- The first terminal of the copy with address `w`. -/
def diamondStart : List (Bool × Bool) → DiamondVertex
  | [] => .source
  | (_, false) :: w => diamondStart w
  | (b, true) :: w => .mid w b

/-- The second terminal of the copy with address `w`. -/
def diamondStop : List (Bool × Bool) → DiamondVertex
  | [] => .sink
  | (b, false) :: w => .mid w b
  | (_, true) :: w => diamondStop w

/-- The recursive diamond `D_h`. `D_0` is a single edge that joins the two terminals, and `D_(h+1)` consists of two
parallel branches, each formed by two copies of `D_h` in series. Here the copies of `D_0` inside `D_h` have the words `w`
of length `h` as addresses, and each of them is one edge, which joins `diamondStart w` and `diamondStop w`. The vertices
are the two terminals and the middle vertices of the copies with addresses shorter than `h`. -/
def diamond (h : ℕ) : Graph DiamondVertex (Sym2 DiamondVertex) :=
  (Graph.ofSimpleGraph (SimpleGraph.fromRel fun x y =>
    ∃ w : List (Bool × Bool), w.length = h ∧ x = diamondStart w ∧ y = diamondStop w)).induce
      ({.source, .sink} ∪ {v | ∃ w b, w.length < h ∧ v = .mid w b})

/-- The diamond height `d(G)`: the largest `h ≥ 1` such that `D_h` is a minor of the underlying simple graph of `G`, or
`0` if there is none. It is written as a supremum of extended real numbers. For finite graphs it is a natural number,
see `diamond_height_attained`. -/
def diamondHeight ⦃α β : Type⦄ (G : Graph α β) : EReal :=
  ⨆ (h : ℕ) (_ : h = 0 ∨ IsMinor (diamond h) (simplification G)), (h : EReal)

/-! ## Interval-sum recovery -/

/-- The simple graph on `{0, …, n}` whose edges are the given intervals `(i, j)`. -/
def intervalGraph {n : ℕ} (S : Finset (Fin (n + 1) × Fin (n + 1))) : SimpleGraph (Fin (n + 1)) :=
  SimpleGraph.fromRel fun i j => (i, j) ∈ S

/-- An instance of generalized interval-sum recovery with `n ≥ 2` unknowns: a set of reports `(i, j)`, `i < j`, that form
a connected graph on `{0, …, n}`, positive error half-widths of the reports, and a set of protected reports that form a
forest and contain the full span `(0, n)`. -/
structure RecoveryInstance where
  n : ℕ
  two_le : 2 ≤ n
  reports : Finset (Fin (n + 1) × Fin (n + 1))
  lt : ∀ e ∈ reports, e.1 < e.2
  connected : (intervalGraph reports).Connected
  width : Fin (n + 1) × Fin (n + 1) → ℝ
  width_pos : ∀ e ∈ reports, 0 < width e
  guarded : Finset (Fin (n + 1) × Fin (n + 1))
  guarded_subset : guarded ⊆ reports
  forest : (intervalGraph guarded).IsAcyclic
  full : (0, Fin.last n) ∈ guarded

/-- The interval sum `q_(i+1) + … + q_j` for `e = (i, j)`. The unknown called `q_r` in the text, `1 ≤ r ≤ n`, is
`q ⟨r - 1, _⟩` here, so the sum runs over the indices `r` with `i ≤ r < j`. -/
def intervalSum {n : ℕ} (q : Fin n → ℝ) (e : Fin (n + 1) × Fin (n + 1)) : ℝ :=
  ∑ r : Fin n, if (e.1 : ℕ) ≤ r ∧ (r : ℕ) < e.2 then q r else 0

namespace RecoveryInstance

/-- The observation `y = A q + η`: one number for each report. -/
def observe (I : RecoveryInstance) (q : Fin I.n → ℝ) (η : I.reports → ℝ) : I.reports → ℝ :=
  fun e => intervalSum q e + η e

/-- The noise `η` respects the error half-widths. The feasible observations are the vectors `I.observe q η` with such
an `η`. -/
def IsNoise (I : RecoveryInstance) (η : I.reports → ℝ) : Prop :=
  ∀ e : I.reports, |η e| ≤ I.width e

/-- The estimator `z` is conserved: for every feasible observation `y` the interval sums of `z y` over the protected
intervals are the observed ones. Only the values of `z` at feasible observations matter. -/
def IsConserved (I : RecoveryInstance) (z : (I.reports → ℝ) → Fin I.n → ℝ) : Prop :=
  ∀ q η, I.IsNoise η → ∀ e : I.reports, (e : Fin (I.n + 1) × Fin (I.n + 1)) ∈ I.guarded →
    intervalSum (z (I.observe q η)) e = I.observe q η e

/-- The worst-case error of the estimator `z`: the supremum of `max_r |z (A q + η) r - q r|` over all `q` and all
admissible noise vectors `η`. -/
def worstError (I : RecoveryInstance) (z : (I.reports → ℝ) → Fin I.n → ℝ) : EReal :=
  ⨆ (q : Fin I.n → ℝ) (η : I.reports → ℝ) (_ : I.IsNoise η) (r : Fin I.n),
    ((|z (I.observe q η) r - q r| : ℝ) : EReal)

/-- `L`: the infimum of the worst-case error over the conserved linear estimators that are exact on noiseless
observations. -/
def linearError (I : RecoveryInstance) : EReal :=
  ⨅ (z : (I.reports → ℝ) →ₗ[ℝ] (Fin I.n → ℝ)) (_ : I.IsConserved z ∧ ∀ q, z (I.observe q 0) = q), I.worstError z

/-- `N`: the infimum of the worst-case error over all conserved estimators, linear or not. -/
def conservedError (I : RecoveryInstance) : EReal :=
  ⨅ (z : (I.reports → ℝ) → Fin I.n → ℝ) (_ : I.IsConserved z), I.worstError z

/-- The conserved linearity price `L / N`. Both numbers are positive and finite, see `recovery_errors_finite`. -/
def price (I : RecoveryInstance) : EReal :=
  I.linearError / I.conservedError

/-- The contracted atomic graph `H`: the path `0, 1, …, n`, whose edges are the `n` atoms, with the vertices of each
connected component of the protected forest identified. The edges keep their identity, so `H` may have loops and parallel
edges. -/
def atomicGraph (I : RecoveryInstance) :
    Graph (intervalGraph I.guarded).ConnectedComponent (Sym2 (Fin (I.n + 1))) :=
  (Graph.ofSimpleGraph (SimpleGraph.pathGraph (I.n + 1))).map (intervalGraph I.guarded).connectedComponentMk

/-- The crossing graph: its vertices are the protected intervals other than the full span, and two of them are adjacent
if their end points strictly alternate. -/
def crossingGraph (I : RecoveryInstance) :
    SimpleGraph {e : Fin (I.n + 1) × Fin (I.n + 1) // e ∈ I.guarded ∧ e ≠ (0, Fin.last I.n)} :=
  SimpleGraph.fromRel fun e f => e.1.1 < f.1.1 ∧ f.1.1 < e.1.2 ∧ e.1.2 < f.1.2

/-- All error half-widths are `1`. -/
def IsUnitWidth (I : RecoveryInstance) : Prop :=
  ∀ e ∈ I.reports, I.width e = 1

/-- Every report is an atom `(r - 1, r)` or protected. -/
def IsAtomicOrGuarded (I : RecoveryInstance) : Prop :=
  ∀ e ∈ I.reports, (e.2 : ℕ) = e.1 + 1 ∨ e ∈ I.guarded

/-- The crossing graph is a perfect matching, that is, every vertex has exactly one neighbour, or it has at most one
vertex. In both cases its maximum degree is at most `1`. -/
def HasMatchingCrossings (I : RecoveryInstance) : Prop :=
  (∀ e, ∃! f, I.crossingGraph.Adj e f) ∨
    Subsingleton {e : Fin (I.n + 1) × Fin (I.n + 1) // e ∈ I.guarded ∧ e ≠ (0, Fin.last I.n)}

end RecoveryInstance

/-- `G'` is a subdivision of the loopless graph `G`: the vertices of `G` are embedded in `G'` by `ι`, and every edge
`e = xy` of `G` is replaced by a simple path `p e` of `G'` from `ι x` to `ι y`. The interior vertices of the paths are
new, the paths of different edges have no common interior vertex and no common edge, and there are no other vertices and
edges in `G'`. (The steps of `p e` without the last one end at the interior vertices.) -/
def IsSubdivision {α β α' β' : Type} (G' : Graph α' β') (G : Graph α β) : Prop :=
  ∃ (ι : V(G) → α') (p : E(G) → List (β' × α')),
    Function.Injective ι ∧
    (∀ e : E(G), ∃ x y : V(G), G.IsLink e x y ∧ IsPath G' (ι x) (p e) (ι y)) ∧
    (∀ e, ∀ v ∈ (p e).dropLast.map Prod.snd, v ∉ Set.range ι) ∧
    (∀ e f, e ≠ f → ((p e).dropLast.map Prod.snd).Disjoint ((p f).dropLast.map Prod.snd)) ∧
    (∀ e f, e ≠ f → ((p e).map Prod.fst).Disjoint ((p f).map Prod.fst)) ∧
    V(G') = Set.range ι ∪ {v | ∃ e, v ∈ (p e).dropLast.map Prod.snd} ∧
    E(G') = {a | ∃ e, a ∈ (p e).map Prod.fst}

/-- `R_sub(G)`: the supremum of the price over all recovery instances with unit widths for which `H^s` is a subdivision
of `G`. It is taken in `[0, ∞]`, so it is `0` if there is no such instance. -/
def subdivisionPrice ⦃α β : Type⦄ (G : Graph α β) : EReal :=
  max 0 (⨆ (I : RecoveryInstance) (_ : I.IsUnitWidth ∧ IsSubdivision (simplification I.atomicGraph) G), I.price)

/-- `R(𝒞, J)`: the supremum of the price over all recovery instances for which `H^s` is in the class `𝒞` and the crossing
graph is isomorphic to a subgraph of `J`, not necessarily an induced one. The supremum is taken in `[0, ∞]`,
so it is `0` if there is no such instance. -/
def crossingPrice (C : GraphClass) {W : Type} (J : SimpleGraph W) : EReal :=
  max 0 (⨆ (I : RecoveryInstance) (_ : C (simplification I.atomicGraph) ∧ I.crossingGraph.IsContained J), I.price)

/-- `R(𝒞)`: the supremum of the price over all recovery instances for which `H^s` is in the class `𝒞`. It is
taken in `[0, ∞]`, so it is `0` if there is no such instance. -/
def classPrice (C : GraphClass) : EReal :=
  max 0 (⨆ (I : RecoveryInstance) (_ : C (simplification I.atomicGraph)), I.price)

/-- The matching number `ν(J)` of a finite simple graph: the largest number of edges of a matching. -/
def matchingNumber {W : Type} (J : SimpleGraph W) : ℕ :=
  sSup {m : ℕ | ∃ M : J.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = m}

end SpanningTreesIsometricSubgraphsNetwork
