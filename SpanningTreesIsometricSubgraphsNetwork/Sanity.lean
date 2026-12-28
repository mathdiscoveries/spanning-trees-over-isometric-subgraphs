/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpanningTreesIsometricSubgraphsNetwork.ExampleDiamond
public import SpanningTreesIsometricSubgraphsNetwork.ExampleRecovery
public import SpanningTreesIsometricSubgraphsNetwork.Main

/-!
# Tests of the definitions and witnesses for the hypotheses

For each definition of `Defs.lean` there is a test that holds and a test that fails, on a single edge, two parallel edges,
small complete graphs, small diamonds and recovery instances with two or three unknowns. The exceptions are the type of graph
classes, the type of diamond vertices and the type of recovery instances, which have no such tests. The last part gives, for each
compared theorem with variables or hypotheses, objects that satisfy all of its hypotheses together.
-/

@[expose] public section

open scoped Graph

noncomputable section

namespace SpanningTreesIsometricSubgraphsNetwork.Sanity

/-! ## Graphs, walks and distances -/

theorem isFiniteLoopless_edge : IsFiniteLoopless edgeGraph := edge_finiteLoopless

theorem isFiniteLoopless_loop : ¬ IsFiniteLoopless loopGraph := fun h =>
  h.2.2.not_isLoopAt () () (by simp [loopGraph])

theorem isWalk_edge : IsWalk edgeGraph false [((), true)] true :=
  ⟨(isLink_edge _ _ _).2 (by simp), by simp [vertexSet_edge], rfl⟩

theorem isWalk_nil : ¬ IsWalk edgeGraph false [] true := fun h => Bool.false_ne_true h.2

theorem walkSupport_edge : walkSupport false [((), true)] = [false, true] := rfl

theorem walkSupport_ne : walkSupport false [((), true)] ≠ [true] := by simp [walkSupport]

theorem isPath_edge : IsPath edgeGraph false [((), true)] true := ⟨isWalk_edge, by simp [walkSupport]⟩

/-- Going along the edge and back is a walk but not a simple path. -/
theorem isPath_back : ¬ IsPath edgeGraph false [((), true), ((), false)] false := fun h => by
  simpa [walkSupport] using h.2

theorem walkLength_back : walkLength (fun _ : Unit => (2 : ℝ)) [((), true), ((), false)] = 4 := by
  norm_num [walkLength]

theorem walkLength_back_ne : walkLength (fun _ : Unit => (2 : ℝ)) [((), true), ((), false)] ≠ 2 := by
  norm_num [walkLength]

theorem pathDist_edge_three : pathDist edgeGraph (fun _ => 3) false true = 3 := pathDist_edge (by norm_num) (by simp)

theorem pathDist_edge_ne : pathDist edgeGraph (fun _ => 3) false true ≠ 1 := by
  rw [pathDist_edge_three]; norm_num

theorem isConn_edge : IsConn edgeGraph := edge_conn

theorem isConn_edgeless : ¬ IsConn (Graph.noEdge (Set.univ : Set Bool) Unit) := edgeless_not_conn

theorem isComponent_edge : IsComponent edgeGraph edgeGraph := ⟨⟨le_rfl, edge_conn⟩, fun _ h _ => h.1⟩

/-- One end of an edge is a connected subgraph, but not a component. -/
theorem isComponent_end : ¬ IsComponent (Graph.noEdge {false} Unit) edgeGraph := fun h =>
  end_not_ge (h.2 ⟨le_rfl, edge_conn⟩ end_le_edge)

theorem isNonseparable_edge : IsNonseparable edgeGraph := edge_nonseparable

/-- The path `0, 1, 2` with two edges. -/
theorem isNonseparable_path : ¬ IsNonseparable (Graph.ofSimpleGraph (SimpleGraph.pathGraph 3)) := by
  rintro ⟨-, -, h⟩
  obtain ⟨p, hp⟩ := (h 1 trivial).2 0 (by simp) 2 (by simp)
  cases p with
  | nil => exact absurd hp.2 (by decide)
  | cons a p =>
    have h1 := (Graph.deleteVerts_isLink _ _).1 hp.1
    obtain ⟨⟨h2, h3⟩, -, h4⟩ := h1
    rw [h2, SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj] at h3
    refine h4 (Fin.ext ?_)
    change (a.2 : ℕ) = 1
    simp at h3
    omega

theorem isBlock_edge : IsBlock edgeGraph edgeGraph := ⟨⟨le_rfl, edge_nonseparable⟩, fun _ h _ => h.1⟩

theorem isBlock_end : ¬ IsBlock (Graph.noEdge {false} Unit) edgeGraph := fun h => by
  simpa using h.1.2.2.1

/-- Two parallel edges become one edge. -/
theorem simplification_double : E(simplification doubleEdge).ncard = 1 := by
  refine Set.ncard_eq_one.2 ⟨s(⟨false, by simp [vertexSet_double]⟩, ⟨true, by simp [vertexSet_double]⟩), ?_⟩
  ext e
  induction e with
  | _ x y =>
    obtain ⟨x, hx⟩ := x
    obtain ⟨y, hy⟩ := y
    have key : s((⟨x, hx⟩ : V(doubleEdge)), ⟨y, hy⟩) ∈ E(simplification doubleEdge) ↔ x ≠ y ∧ doubleEdge.Adj x y := by
      simp [simplification, Graph.ofSimpleGraph, Graph.toSimpleGraph]
    rw [key]
    have h2 : doubleEdge.Adj x y ↔ x ≠ y := ⟨fun ⟨e, h⟩ => (isLink_double _ _ _).1 h, fun h => ⟨true, (isLink_double _ _ _).2 h⟩⟩
    rw [h2]
    cases x <;> cases y <;> simp

theorem simplification_double_ne : E(simplification doubleEdge) ≠ ∅ := fun h => by
  simpa [h] using simplification_double

/-! ## Minors and classes of graphs -/

theorem isMinor_edge : IsMinor edgeGraph edgeGraph := @minor_refl _ _ _ edge_finiteLoopless.2.2

theorem isMinor_point : ¬ IsMinor edgeGraph pointGraph := fun h => by
  have := (finite_of_minor h (Set.toFinite _) (Set.toFinite _)).2.2
  simp [edgeSet_edge, pointGraph] at this

theorem not_isLink_contract {e : Unit} {x y : Bool} : ¬ (contractEdge edgeGraph false true).IsLink e x y := by
  intro h
  rw [contractEdge, Graph.deleteEdges_isLink] at h
  obtain ⟨h1, h2⟩ := h
  refine h2 ⟨x, ?_⟩
  have h3 := h1
  rw [Graph.map_isLink] at h3
  obtain ⟨a, b, -, rfl, rfl⟩ := h3
  have key : ∀ (_ : DecidableEq Bool) (c : Bool), Function.update id true false c = false := by
    intro _ c
    cases c <;> simp [Function.update]
  rw [key, key] at h1
  rw [key]
  exact h1

theorem contractEdge_edge : E(contractEdge edgeGraph false true) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun e he => ?_
  obtain ⟨x, y, h⟩ := Graph.exists_isLink_of_mem_edgeSet he
  exact not_isLink_contract h

theorem contractEdge_edge_ne : contractEdge edgeGraph false true ≠ edgeGraph := fun h => by
  have := contractEdge_edge
  rw [h] at this
  exact edge_nonempty.ne_empty this

theorem isMinorClosed_fewEdges : IsMinorClosed fewEdges := fewEdges_minorClosed

theorem point_minor_edge : IsMinor pointGraph edgeGraph :=
  ⟨⟨fun e => e.elim⟩, fun _ => {false}, fun e => e.1.elim,
    fun _ _ => ⟨by simp [vertexSet_edge], conn_of_vertexSet (v := false) rfl⟩,
    fun _ _ _ _ h => absurd (Subsingleton.elim _ _) h, fun e => e.1.elim, fun e => e.1.elim⟩

/-- The class of graphs with an edge is not minor-closed. -/
theorem isMinorClosed_withEdge : ¬ IsMinorClosed fun _ _ G => E(G).Nonempty := fun h => by
  obtain ⟨e, -⟩ := h _ _ edge_nonempty point_minor_edge
  exact e.elim

theorem supOver_fewEdges : supOver fewEdges (fun _ _ _ => 1) = 1 :=
  le_antisymm (sSup_le fun _ ⟨_, _, _, _, h⟩ => h.le) (le_sSup ⟨_, _, edgeGraph, fewEdges_edge, rfl⟩)

/-- The supremum over the empty class is `⊥`. -/
theorem supOver_empty_ne : supOver (fun _ _ _ => False) (fun _ _ _ => 1) ≠ 1 := by
  have : supOver (fun _ _ _ => False) (fun _ _ _ => 1) = ⊥ :=
    sSup_eq_bot.2 fun _ ⟨_, _, _, h, _⟩ => h.elim
  rw [this]
  exact EReal.bot_ne_coe 1

/-! ## Networks, expansions and the four families of classes -/

theorem isNetwork_edge : IsNetwork edgeGraph false true :=
  ⟨edge_finiteLoopless, edge_conn, by simp [vertexSet_edge], by simp [vertexSet_edge], by simp⟩

theorem isNetwork_edge_same : ¬ IsNetwork edgeGraph false false := fun h => h.2.2.2.2 rfl

theorem isAdmissible_edge : IsAdmissible fewEdges edgeGraph false true := fun _ _ => fewEdges_le Graph.deleteVerts_le

/-- Deleting the terminal path from a single edge leaves the graph without vertices. -/
theorem isAdmissible_nonempty : ¬ IsAdmissible (fun _ _ G => V(G).Nonempty) edgeGraph false true := fun h => by
  obtain ⟨v, hv⟩ := h [((), true)] ⟨⟨(isLink_edge _ _ _).2 (by simp), by simp [vertexSet_edge], rfl⟩, by simp [walkSupport]⟩
  cases v <;> simp [walkSupport] at hv

/-- An edge is the expansion of an edge by an edge. -/
theorem isExpansion_edge :
    IsExpansion edgeGraph edgeGraph (fun _ => edgeGraph) (fun _ => false) fun _ => true where
  ends e _ := (isLink_edge _ _ _).2 (by simp)
  network _ _ := isNetwork_edge
  interior_core _ _ := by
    have : V(edgeGraph) \ {false, true} = ∅ := by ext b; cases b <;> simp
    rw [this]; exact Set.empty_disjoint _
  interiors e _ f _ h := absurd (Subsingleton.elim e f) h
  edges e _ f _ h := absurd (Subsingleton.elim e f) h
  vertexSet_eq := by ext b; simp [vertexSet_edge]
  isLink_iff f x y := ⟨fun h => ⟨(), trivial, h⟩, fun ⟨_, _, h⟩ => h⟩

/-- The expansion contains the edges of the networks. -/
theorem isExpansion_edgeless :
    ¬ IsExpansion (Graph.noEdge Set.univ Unit) edgeGraph (fun _ => edgeGraph) (fun _ => false) fun _ => true := fun h =>
  (h.isLink_iff () false true).2 ⟨(), trivial, (isLink_edge _ _ _).2 (by simp)⟩

theorem isExpansionOver_edge : IsExpansionOver fewEdges fewEdges edgeGraph :=
  ⟨_, edgeGraph, _, _, _, edge_finiteLoopless, edge_conn, fewEdges_edge, isExpansion_edge, fun _ _ => isAdmissible_edge⟩

/-- An expansion of a graph with an edge has at least two vertices. -/
theorem isExpansionOver_point : ¬ IsExpansionOver (fun _ _ Q => E(Q).Nonempty) fewEdges pointGraph := by
  rintro ⟨γ, Q, R, s, t, -, -, ⟨e, he⟩, h, -⟩
  exact (h.network e he).2.2.2.2 (Subsingleton.elim _ _)

theorem complete_finiteLoopless (n : ℕ) : IsFiniteLoopless (complete n) :=
  ⟨Set.toFinite _, Set.toFinite _, complete_loopless n⟩

/-- Two parallel edges are in `𝒰_0`, since the underlying simple graph is a single edge. -/
theorem classU_zero_double : classU 0 doubleEdge := by
  rw [classU]
  refine ⟨⟨Set.toFinite _, Set.toFinite _, ⟨fun e x h => (isLink_double e x x).1 h rfl⟩⟩, SimpleGraph.IsAcyclic.of_card_le_two ?_⟩
  refine (ENat.card_le_card_of_injective (f := fun v : V(doubleEdge) => (v : Bool)) Subtype.val_injective).trans ?_
  simp

/-- A triangle is not in `𝒰_0`. -/
theorem classU_zero_triangle : ¬ classU 0 (complete 3) := by
  rw [classU]
  rintro ⟨-, h⟩
  have adj : ∀ a b : Fin 3, a ≠ b → (complete 3).toSimpleGraph.Adj ⟨a, trivial⟩ ⟨b, trivial⟩ := fun a b hab => by
    have h1 : (complete 3).Adj a b := ⟨s(a, b), rfl, (SimpleGraph.mem_edgeSet _).2 hab⟩
    exact ⟨fun h => hab (congrArg Subtype.val h), h1⟩
  refine h (.cons (adj 0 1 (by decide)) (.cons (adj 1 2 (by decide)) (.cons (adj 2 0 (by decide)) .nil))) ?_
  have ne : ∀ a b : Fin 3, a ≠ b → (⟨a, trivial⟩ : V(complete 3)) ≠ ⟨b, trivial⟩ := fun a b h h' => h (congrArg Subtype.val h')
  have h01 := ne 0 1 (by decide)
  have h02 := ne 0 2 (by decide)
  have h12 := ne 1 2 (by decide)
  rw [SimpleGraph.Walk.isCycle_def]
  refine ⟨?_, by simp, ?_⟩
  · simp [SimpleGraph.Walk.isTrail_def, h01, h02, h12, h01.symm, h02.symm]
  · simp [h12, h01.symm, h02.symm]

theorem classV_zero_edge : classV 0 edgeGraph := fewEdges_classV _ _ _ fewEdges_edge

/-- `K_4` is not in `𝒱_0`. -/
theorem classV_zero_K4 : ¬ classV 0 (complete 4) := by
  rw [classV]
  exact fun h => h.2 (@minor_refl _ _ _ (complete_loopless 4))

/-- Deleting a vertex from a subgraph of `K_4` leaves at most three edges, so no `K_4` minor. -/
theorem classV_zero_delete {B : Graph (Fin 4) (Sym2 (Fin 4))} (hB : B ≤ complete 4) (v : Fin 4) {S : Set (Fin 4)}
    (hv : v ∈ S) : classV 0 (B.deleteVerts S) := by
  have hf : IsFiniteLoopless (B.deleteVerts S) := ⟨Set.toFinite _, Set.toFinite _,
    ⟨fun e x h => (complete_loopless 4).not_isLoopAt e x (hB.isLink_mono (Graph.deleteVerts_le.isLink_mono h))⟩⟩
  rw [classV]
  refine ⟨hf, fun h => ?_⟩
  have h1 := (finite_of_minor h hf.1 hf.2.1).2.2
  have h2 : E(B.deleteVerts S) ⊆ ((Finset.univ.filter fun e : Sym2 (Fin 4) => ¬ e.IsDiag ∧ v ∉ e : Finset _) : Set _) := by
    intro e he
    obtain ⟨x, y, h3⟩ := Graph.exists_isLink_of_mem_edgeSet he
    obtain ⟨h4, h5, h6⟩ := (Graph.deleteVerts_isLink _ _).1 h3
    obtain ⟨rfl, h7⟩ := hB.isLink_mono h4
    have h8 : x ≠ y := (SimpleGraph.mem_edgeSet _).1 h7 |>.ne
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Sym2.mk_isDiag_iff, Sym2.mem_iff, not_or]
    exact ⟨h8, fun h => h5 (h ▸ hv), fun h => h6 (h ▸ hv)⟩
  have h3 := Set.ncard_le_ncard h2 (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at h3
  have h4 : ∀ v : Fin 4, (Finset.univ.filter fun e : Sym2 (Fin 4) => ¬ e.IsDiag ∧ v ∉ e).card = 3 := by decide
  have h5 : E(complete 4) = ((Finset.univ.filter fun e : Sym2 (Fin 4) => ¬ e.IsDiag : Finset _) : Set _) := by
    ext e
    induction e with
    | _ x y => simp [complete, Graph.ofSimpleGraph]
  have h6 : (Finset.univ.filter fun e : Sym2 (Fin 4) => ¬ e.IsDiag).card = 6 := by decide
  change E(complete 4).ncard ≤ _ at h1
  rw [h5, Set.ncard_coe_finset, h6] at h1
  rw [h4] at h3
  omega

/-- `K_4` is in `𝒢_1` but not in `𝒢_0`. -/
theorem apexClass_one_K4 : apexClass 1 (complete 4) := by
  rw [apexClass]
  refine ⟨complete_finiteLoopless 4, fun B hB => ?_⟩
  obtain ⟨v, hv⟩ := hB.1.2.1.1
  refine ⟨v, hv, ?_⟩
  rw [apexClass]
  exact classV_zero_delete hB.1.1 v rfl

theorem apexClass_zero_K4 : ¬ apexClass 0 (complete 4) := by
  rw [apexClass]; exact classV_zero_K4

/-- `K_4` is in `𝒫_1` but not in `𝒫_0`. -/
theorem pathDeletionClass_one_K4 : pathDeletionClass 1 (complete 4) := by
  rw [pathDeletionClass]
  refine ⟨complete_finiteLoopless 4, fun B hB => .inr ?_⟩
  obtain ⟨v, hv⟩ := hB.1.2.1.1
  refine ⟨v, [], v, ⟨⟨hv, rfl⟩, by simp [walkSupport]⟩, ?_⟩
  rw [pathDeletionClass]
  exact classV_zero_delete hB.1.1 v (by simp [walkSupport])

theorem pathDeletionClass_zero_K4 : ¬ pathDeletionClass 0 (complete 4) := by
  rw [pathDeletionClass]; exact classV_zero_K4

/-! ## Ladders and path decompositions -/

theorem infiniteLadder_rail : infiniteLadder.Adj ([], 0) ([true], 0) := by
  simp [infiniteLadder, SimpleGraph.fromRel_adj]

/-- There is no rail at the vertices `x_u`. -/
theorem infiniteLadder_no_rail : ¬ infiniteLadder.Adj ([], 2) ([true], 2) := by
  simp [infiniteLadder, SimpleGraph.fromRel_adj]

theorem decoratedLadder_zero : V(decoratedLadder 0) = {([], 0), ([], 1), ([], 2), ([], 3)} := by
  ext ⟨u, i⟩
  have : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have := this i
  simp only [decoratedLadder, Graph.vertexSet_induce, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    Prod.mk.injEq, Nat.le_zero, List.length_eq_zero_iff]
  tauto

theorem decoratedLadder_height : ¬ (([true], 0) ∈ V(decoratedLadder 0)) := by
  simp [decoratedLadder]

theorem isPathDecomposition_edge : IsPathDecomposition edgeGraph (m := 1) fun _ => Set.univ := edge_decomposition

theorem isPathDecomposition_end : ¬ IsPathDecomposition edgeGraph (m := 1) fun _ => {false} := fun h => by
  obtain ⟨_, h⟩ := h.vertex true (by simp [vertexSet_edge])
  exact Bool.false_ne_true h.symm

/-- The sequence without bags is a path decomposition of the graph without vertices. -/
theorem isPathDecomposition_no_bags : IsPathDecomposition (Graph.noEdge (∅ : Set Bool) Unit) (m := 0) Fin.elim0 :=
  ⟨fun j => j.elim0, fun _ h => h.elim, fun _ _ _ h => h.left_mem.elim, fun _ h => h.elim⟩

/-- A graph with a vertex has no path decomposition without bags. -/
theorem isPathDecomposition_edge_no_bags : ¬ IsPathDecomposition edgeGraph (m := 0) Fin.elim0 := fun h => by
  obtain ⟨j, -⟩ := h.vertex true (by simp [vertexSet_edge])
  exact j.elim0

theorem adhesion_two : adhesion (m := 2) (fun _ => (Set.univ : Set Bool)) = 2 := by
  simp [adhesion, Fin.univ_succ]

theorem adhesion_no_bags : adhesion (m := 0) (Fin.elim0 : Fin 0 → Set Bool) = 0 := by simp [adhesion]

theorem adhesion_one_bag : adhesion (m := 1) (fun _ => (Set.univ : Set Bool)) = 0 := by simp [adhesion]

theorem adhesion_two_ne : adhesion (m := 2) (fun _ => (Set.univ : Set Bool)) ≠ 0 := by
  rw [adhesion_two]; decide

theorem pathwidth_edge_one : pathwidth edgeGraph = 1 := pathwidth_edge

theorem pathwidth_edge_ne : pathwidth edgeGraph ≠ 0 := by rw [pathwidth_edge]; decide

/-! ## Random spanning trees and stretch -/

theorem isIsometric_edge : IsIsometric edgeGraph edgeGraph fun _ => 1 := ⟨le_rfl, fun _ _ _ _ => rfl⟩

/-- Two parallel edges of lengths `1` and `3`: the longer edge alone is not an isometric subgraph. -/
theorem isIsometric_long : ¬ IsIsometric (doubleEdge.restrict {true}) doubleEdge fun e => if e then 3 else 1 := by
  rintro ⟨-, h⟩
  have h := h false (by simp [vertexSet_double]) true (by simp [vertexSet_double])
  have hpos : ∀ p : List (Bool × Bool), 0 ≤ walkLength (fun e => if e then (3 : ℝ) else 1) p := fun p =>
    List.sum_nonneg fun r hr => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hr
      dsimp only
      split_ifs <;> norm_num
  have h1 : pathDist doubleEdge (fun e => if e then (3 : ℝ) else 1) false true ≤ 1 :=
    csInf_le ⟨0, by rintro r ⟨p, -, rfl⟩; exact hpos p⟩
      ⟨[(false, true)], ⟨(isLink_double _ _ _).2 (by simp), by simp [vertexSet_double], rfl⟩, by simp [walkLength]⟩
  have h2 : 3 ≤ pathDist (doubleEdge.restrict {true}) (fun e => if e then (3 : ℝ) else 1) false true := by
    refine le_csInf ⟨3, [(true, true)], ⟨?_, by simp [vertexSet_double], rfl⟩, by simp [walkLength]⟩ ?_
    · exact (Graph.restrict_isLink _ _ _ _ _).mpr ⟨by simp, (isLink_double _ _ _).2 (by simp)⟩
    · rintro r ⟨p, hp, rfl⟩
      cases p with
      | nil => exact absurd hp.2 (by simp)
      | cons a p =>
        have ha : a.1 = true := ((Graph.restrict_isLink _ _ _ _ _).mp hp.1).1
        have := hpos p
        simp only [walkLength, List.map_cons, List.sum_cons, ha, ite_true] at this ⊢
        linarith
  linarith

theorem isSpanningTree_edge : IsSpanningTree edgeGraph edgeGraph := spanningTree_edge.2 rfl

/-- Two parallel edges contain a cycle. -/
theorem isSpanningTree_double : ¬ IsSpanningTree doubleEdge doubleEdge := fun h => by
  have h1 : E(doubleEdge) = Set.univ := rfl
  have := h.2.2.2
  rw [h1, vertexSet_double, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_bool] at this
  omega

theorem isTreeLaw_edge : IsTreeLaw edgeGraph (PMF.pure edgeGraph) := treeLaw_edge.2 rfl

theorem isTreeLaw_double : ¬ IsTreeLaw doubleEdge (PMF.pure doubleEdge) := fun h =>
  isSpanningTree_double (pure_treeLaw.1 h)

theorem expectedDist_edge : expectedDist (PMF.pure edgeGraph) (fun _ => 3) false true = 3 := by
  rw [expectedDist_pure, pathDist_edge (by norm_num) (by simp)]

theorem expectedDist_edge_ne : expectedDist (PMF.pure edgeGraph) (fun _ => 3) false true ≠ 1 := by
  rw [expectedDist_edge]; norm_num

theorem stretch_edge_one : stretch edgeGraph (fun _ => 3) (PMF.pure edgeGraph) = 1 := stretch_edge (by norm_num)

theorem stretch_edge_ne : stretch edgeGraph (fun _ => 3) (PMF.pure edgeGraph) ≠ 3 := by
  rw [stretch_edge_one]; norm_num

theorem treeStretch_edge_one : treeStretch edgeGraph (fun _ => 3) = 1 := treeStretch_edge (by norm_num)

theorem treeStretch_edge_ne : treeStretch edgeGraph (fun _ => 3) ≠ 0 := by
  rw [treeStretch_edge_one]; norm_num

theorem treeStretchSup_edge_one : treeStretchSup edgeGraph = 1 := treeStretchSup_edge

theorem treeStretchSup_edge_ne : treeStretchSup edgeGraph ≠ ⊤ := by
  rw [treeStretchSup_edge]; exact EReal.coe_ne_top 1

/-! ## Gradients, projections and routings -/

theorem isOrientation_edge : IsOrientation edgeGraph (fun _ => false) fun _ => true := edge_orientation

theorem isOrientation_same : ¬ IsOrientation edgeGraph (fun _ => false) fun _ => false := fun h =>
  (isLink_edge _ _ _).1 (h ⟨(), trivial⟩) rfl

theorem gradientSpace_edge_top : gradientSpace (G := edgeGraph) (fun _ => false) (fun _ => true) = ⊤ :=
  gradientSpace_edge edge_orientation

/-- On two parallel edges with the same direction a gradient has equal values. -/
theorem gradientSpace_double : gradientSpace (G := doubleEdge) (fun _ => false) (fun _ => true) ≠ ⊤ := fun h => by
  have h1 : (fun e => if e.1 then 1 else 0 : E(doubleEdge) → ℝ) ∈
      gradientSpace (G := doubleEdge) (fun _ => false) (fun _ => true) := h ▸ trivial
  obtain ⟨φ, hφ⟩ := h1
  have h2 := congrFun hφ ⟨true, trivial⟩
  have h3 := congrFun hφ ⟨false, trivial⟩
  simp at h2 h3
  linarith

theorem maxNorm_edge_value : maxNorm (G := edgeGraph) (fun _ => 2) (fun _ => -6) = 3 := by
  rw [maxNorm_edge]; norm_num

theorem maxNorm_edge_ne : maxNorm (G := edgeGraph) (fun _ => 2) (fun _ => -6) ≠ 6 := by
  rw [maxNorm_edge_value]; norm_num

theorem operatorNorm_edge : operatorNorm (G := edgeGraph) (fun _ => 2) LinearMap.id = 1 :=
  operatorNorm_id_edge (by norm_num)

theorem operatorNorm_edge_ne : operatorNorm (G := edgeGraph) (fun _ => 2) LinearMap.id ≠ 0 := by
  rw [operatorNorm_edge]; norm_num

theorem isGradientProjection_id : IsGradientProjection (G := edgeGraph) (fun _ => false) (fun _ => true) LinearMap.id :=
  (gradientProjection_edge edge_orientation).2 rfl

theorem isGradientProjection_zero : ¬ IsGradientProjection (G := edgeGraph) (fun _ => false) (fun _ => true) 0 := fun h => by
  have := LinearMap.congr_fun ((gradientProjection_edge edge_orientation).1 h) fun _ => 1
  exact zero_ne_one (congrFun this ⟨(), trivial⟩)

theorem projectionNorm_edge_one : projectionNorm edgeGraph (fun _ => 2) = 1 := projectionNorm_edge (by norm_num)

theorem projectionNorm_edge_ne : projectionNorm edgeGraph (fun _ => 2) ≠ 0 := by
  rw [projectionNorm_edge_one]; norm_num

theorem projectionNormSup_edge_one : projectionNormSup edgeGraph = 1 := projectionNormSup_edge

theorem projectionNormSup_edge_ne : projectionNormSup edgeGraph ≠ ⊤ := by
  rw [projectionNormSup_edge]; exact EReal.coe_ne_top 1

theorem incidence_head (e) : incidence (G := edgeGraph) (fun _ => false) (fun _ => true) (edgeEnd true) e = 1 := by
  simp [incidence, edgeEnd]

theorem incidence_tail (e) : incidence (G := edgeGraph) (fun _ => false) (fun _ => true) (edgeEnd false) e ≠ 1 := by
  simp only [incidence, edgeEnd]; norm_num

theorem zeroSumDemands_unit : (unitDemand : V(edgeGraph) → ℝ) ∈ zeroSumDemands edgeGraph := unitDemand.2

theorem zeroSumDemands_ones : ¬ ((fun _ => 1 : V(edgeGraph) → ℝ) ∈ zeroSumDemands edgeGraph) := by
  rw [mem_zeroSum_edge]; norm_num

theorem sumNorm_edge_value : sumNorm (G := edgeGraph) (fun _ => 2) (fun _ => -3) = 6 := by
  rw [sumNorm_edge]; norm_num

theorem sumNorm_edge_ne : sumNorm (G := edgeGraph) (fun _ => 2) (fun _ => -3) ≠ 3 := by
  rw [sumNorm_edge_value]; norm_num

theorem isLinearRouting_edge : IsLinearRouting (G := edgeGraph) (fun _ => false) (fun _ => true) edgeRouting :=
  edgeRouting_routing

theorem isLinearRouting_zero : ¬ IsLinearRouting (G := edgeGraph) (fun _ => false) (fun _ => true) 0 := fun h => by
  have h1 := congrFun (h unitDemand) (edgeEnd true)
  rw [incidence_edge, unitDemand_true] at h1
  simp at h1

theorem routingCost_unit : routingCost (G := edgeGraph) (fun _ => 3) (fun _ => false) (fun _ => true) unitDemand = 3 := by
  rw [routingCost_edge, unitDemand_true]; norm_num

theorem routingCost_unit_ne :
    routingCost (G := edgeGraph) (fun _ => 3) (fun _ => false) (fun _ => true) unitDemand ≠ 1 := by
  rw [routingCost_unit]; norm_num

theorem routingRatio_edge_one :
    routingRatio (G := edgeGraph) (fun _ => 3) (fun _ => false) (fun _ => true) edgeRouting = 1 :=
  routingRatio_edge (by norm_num)

theorem routingRatio_edge_ne :
    routingRatio (G := edgeGraph) (fun _ => 3) (fun _ => false) (fun _ => true) edgeRouting ≠ 3 := by
  rw [routingRatio_edge_one]; norm_num

/-! ## Diamonds and diamond height -/

theorem diamondStart_word : diamondStart [(true, false), (false, true)] = .mid [] false := rfl

theorem diamondStart_word_ne : diamondStart [(true, false), (false, true)] ≠ .source := by simp [diamondStart]

theorem diamondStop_word : diamondStop [(true, false), (false, true)] = .mid [(false, true)] true := rfl

theorem diamondStop_word_ne : diamondStop [(true, false), (false, true)] ≠ .sink := by simp [diamondStop]

theorem diamond_zero : (diamond 0).IsLink s(.source, .sink) .source .sink := isLink_diamond []

/-- In `D_1` the terminals are joined by two paths with two edges, and not by an edge. -/
theorem diamond_one : (diamond 1).IsLink s(.source, .mid [] true) .source (.mid [] true) :=
  isLink_diamond [(true, false)]

theorem diamond_one_terminals : ¬ (diamond 1).IsLink s(.source, .sink) .source .sink := by
  rintro ⟨⟨-, h⟩, -, -⟩
  rw [SimpleGraph.mem_edgeSet, SimpleGraph.fromRel_adj] at h
  obtain ⟨-, ⟨w, h1, h2, h3⟩ | ⟨w, h1, h2, h3⟩⟩ := h
  · obtain ⟨⟨b, i⟩, rfl⟩ := List.length_eq_one_iff.1 h1
    cases i <;> simp [diamondStart, diamondStop] at h2 h3
  · exact diamondStart_ne_sink w h2.symm

theorem diamondHeight_edge_zero : diamondHeight edgeGraph = 0 := diamondHeight_edge

theorem diamondHeight_diamond_two : diamondHeight (diamond 2) ≠ 1 := fun h => by
  have h1 := one_le_diamondHeight_diamond 2
  rw [h] at h1
  exact absurd h1 (by norm_num)

/-! ## Interval-sum recovery -/

theorem intervalGraph_adj : (intervalGraph (starReports 2)).Adj 0 1 := by
  rw [intervalGraph_star]; simp [SimpleGraph.starGraph_adj]

theorem intervalGraph_not_adj : ¬ (intervalGraph (starReports 2)).Adj 1 2 := by
  rw [intervalGraph_star]; simp [SimpleGraph.starGraph_adj]

/-- The interval `(1, 3)` stands for `q_2 + q_3`. -/
theorem intervalSum_value : intervalSum ![(1 : ℝ), 10, 100] (1, 3) = 110 := by
  simp [intervalSum, Fin.sum_univ_three]; norm_num

theorem intervalSum_ne : intervalSum ![(1 : ℝ), 10, 100] (1, 3) ≠ 111 := by
  rw [intervalSum_value]; norm_num

theorem observe_value : RecoveryInstance.observe smallInstance (fun _ => 1) smallNoise rep₂ = 3 := by
  rw [RecoveryInstance.observe, sum_rep₂]; simp only [smallNoise, ite_eq_right rep₂_ne_rep₁]; norm_num

theorem observe_ne : RecoveryInstance.observe smallInstance (fun _ => 1) smallNoise rep₂ ≠ 2 := by
  rw [observe_value]; norm_num

theorem isNoise_small : RecoveryInstance.IsNoise smallInstance smallNoise := smallNoise_noise

theorem isNoise_two : ¬ RecoveryInstance.IsNoise smallInstance fun _ => 2 := fun h => by
  have := (small_noise h).1
  norm_num at this

theorem isConserved_small : RecoveryInstance.IsConserved smallInstance smallEstimator := smallEstimator_conserved

theorem isConserved_zero : ¬ RecoveryInstance.IsConserved smallInstance fun _ _ => 0 := fun h => by
  have h1 := h 0 smallNoise smallNoise_noise rep₂ (small_guarded _)
  rw [RecoveryInstance.observe, sum_rep₂, sum_rep₂] at h1
  simp [smallNoise, rep₂_ne_rep₁] at h1

theorem worstError_small : RecoveryInstance.worstError smallInstance smallEstimator = 2 :=
  le_antisymm worstError_smallEstimator (two_le_worstError smallEstimator_conserved)

theorem worstError_small_ne : RecoveryInstance.worstError smallInstance smallEstimator ≠ 1 := by
  rw [worstError_small]; norm_num

theorem linearError_small_two : RecoveryInstance.linearError smallInstance = 2 := linearError_small

theorem linearError_small_ne : RecoveryInstance.linearError smallInstance ≠ 1 := by
  rw [linearError_small]; norm_num

theorem conservedError_small_two : RecoveryInstance.conservedError smallInstance = 2 := conservedError_small

theorem conservedError_small_ne : RecoveryInstance.conservedError smallInstance ≠ 1 := by
  rw [conservedError_small]; norm_num

theorem price_small_one : RecoveryInstance.price smallInstance = 1 := price_small

theorem price_small_ne : RecoveryInstance.price smallInstance ≠ 2 := by
  rw [price_small]; norm_num

/-- The atom `(0, 1)` joins the classes of `0` and `1`. -/
theorem atomicGraph_atom : (RecoveryInstance.atomicGraph smallInstance).IsLink s((0 : Fin 3), (1 : Fin 3))
    ((intervalGraph smallInstance.guarded).connectedComponentMk (0 : Fin 3))
    ((intervalGraph smallInstance.guarded).connectedComponentMk (1 : Fin 3)) := by
  refine (Graph.map_isLink _ _ _ _ _).mpr ⟨(0 : Fin 3), (1 : Fin 3), ⟨rfl, ?_⟩, rfl, rfl⟩
  exact (SimpleGraph.mem_edgeSet (SimpleGraph.pathGraph 3)).2 (SimpleGraph.pathGraph_adj.2 (.inl rfl))

/-- All vertices of `smallInstance` are identified, so its atoms are loops. -/
theorem atomicGraph_loops : ¬ (RecoveryInstance.atomicGraph smallInstance).Loopless := fun h =>
  h.not_isLoopAt _ _ (by
    have := atomicGraph_atom
    rwa [small_component (SimpleGraph.connectedComponentMk _ (1 : Fin 3)) (SimpleGraph.connectedComponentMk _ (0 : Fin 3))] at this)

/-- The protected intervals `(0, 2)` and `(1, 3)` cross. -/
theorem crossingGraph_adj : (RecoveryInstance.crossingGraph crossingInstance).Adj
    ⟨((0 : Fin 4), (2 : Fin 4)), by decide⟩ ⟨((1 : Fin 4), (3 : Fin 4)), by decide⟩ := by
  rw [RecoveryInstance.crossingGraph, SimpleGraph.fromRel_adj]
  refine ⟨fun h => absurd (congrArg (fun e => (e.1.1 : ℕ)) h) (by decide), .inl ⟨?_, ?_, ?_⟩⟩
  · exact (by decide : (0 : Fin 4) < 1)
  · exact (by decide : (1 : Fin 4) < 2)
  · exact (by decide : (2 : Fin 4) < 3)

/-- The protected intervals `(0, 1)` and `(0, 2)` do not cross. -/
theorem crossingGraph_nested (e f) : ¬ (RecoveryInstance.crossingGraph nestedInstance).Adj e f := by
  rw [RecoveryInstance.crossingGraph, SimpleGraph.fromRel_adj]
  have h : ∀ e : Fin 4 × Fin 4, e ∈ starReports 3 → e.1 = 0 := by decide
  have he : e.1.1 = (0 : Fin 4) := h _ e.2.1
  have hf : f.1.1 = (0 : Fin 4) := h _ f.2.1
  rintro ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩
  · exact absurd (he ▸ hf ▸ h) (lt_irrefl _)
  · exact absurd (he ▸ hf ▸ h) (lt_irrefl _)

theorem isUnitWidth_small : RecoveryInstance.IsUnitWidth smallInstance := small_unit

theorem isUnitWidth_wide : ¬ RecoveryInstance.IsUnitWidth wideInstance := fun h => by
  have h1 : (2 : ℝ) = 1 := h _ (wideInstance.guarded_subset wideInstance.full)
  norm_num at h1

theorem isAtomicOrGuarded_small : RecoveryInstance.IsAtomicOrGuarded smallInstance := fun _ h => .inr h

/-- The report `(0, 2)` of `wideInstance` is neither an atom nor protected. -/
theorem isAtomicOrGuarded_wide : ¬ RecoveryInstance.IsAtomicOrGuarded wideInstance := fun h => by
  have h1 : ((2 : Fin 4) : ℕ) = ((0 : Fin 4) : ℕ) + 1 ∨
      ((0 : Fin 4), (2 : Fin 4)) ∈ ({(0, Fin.last 3)} : Finset (Fin 4 × Fin 4)) :=
    h ((0 : Fin 4), (2 : Fin 4)) (by decide : ((0 : Fin 4), (2 : Fin 4)) ∈ starReports 3)
  revert h1
  decide

theorem hasMatchingCrossings_small : RecoveryInstance.HasMatchingCrossings smallInstance :=
  .inr small_crossing_subsingleton

/-- Two protected intervals besides the full span that do not cross. -/
theorem hasMatchingCrossings_nested : ¬ RecoveryInstance.HasMatchingCrossings nestedInstance := by
  rintro (h | h)
  · obtain ⟨f, hf, -⟩ := h ⟨((0 : Fin 4), (1 : Fin 4)), by decide⟩
    exact crossingGraph_nested _ _ hf
  · have h1 := h.elim ⟨((0 : Fin 4), (1 : Fin 4)), by decide⟩ ⟨((0 : Fin 4), (2 : Fin 4)), by decide⟩
    exact absurd (congrArg (fun e => (e.1.2 : ℕ)) h1) (by decide)

/-- The path `0, 1, 2` is a subdivision of an edge. -/
theorem isSubdivision_path : IsSubdivision (Graph.ofSimpleGraph (SimpleGraph.pathGraph 3)) edgeGraph := by
  refine ⟨fun v => if v.1 then 2 else 0, fun _ => [(s(0, 1), 1), (s(1, 2), 2)], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    cases a <;> cases b <;> simp_all
  · refine fun e => ⟨edgeEnd false, edgeEnd true, (isLink_edge _ _ _).2 (by simp [edgeEnd]), ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩, trivial, rfl⟩, ?_⟩
    · exact (SimpleGraph.mem_edgeSet _).2 (SimpleGraph.pathGraph_adj.2 (.inl rfl))
    · exact (SimpleGraph.mem_edgeSet _).2 (SimpleGraph.pathGraph_adj.2 (.inl rfl))
    · simp [walkSupport, edgeEnd]
  · rintro e v hv ⟨⟨b, hb⟩, rfl⟩
    cases b <;> simp at hv
  · exact fun e f h => absurd (Subsingleton.elim e f) h
  · exact fun e f h => absurd (Subsingleton.elim e f) h
  · refine (Set.eq_univ_of_forall fun v => ?_).symm
    have h : ∀ v : Fin 3, v = 0 ∨ v = 1 ∨ v = 2 := by decide
    rcases h v with rfl | rfl | rfl
    · exact .inl ⟨edgeEnd false, rfl⟩
    · exact .inr ⟨default, by simp⟩
    · exact .inl ⟨edgeEnd true, rfl⟩
  · ext e
    have h : ∀ e : Sym2 (Fin 3), e ∈ (SimpleGraph.pathGraph 3).edgeSet ↔ e = s(0, 1) ∨ e = s(1, 2) := by
      intro e
      induction e with
      | _ x y =>
        rw [SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj]
        revert x y
        decide
    refine (h e).trans ⟨fun h => ⟨default, by simpa using h⟩, fun ⟨_, h⟩ => by simpa using h⟩

theorem isSubdivision_point : ¬ IsSubdivision pointGraph edgeGraph := by
  rintro ⟨ι, -, h, -⟩
  exact absurd (congrArg Subtype.val (h (Subsingleton.elim (ι (edgeEnd false)) (ι (edgeEnd true))))) (by simp [edgeEnd])

theorem subdivisionPrice_point : 1 ≤ subdivisionPrice pointGraph :=
  le_max_of_le_right (le_iSup₂_of_le smallInstance ⟨small_unit, small_subdivision⟩ price_small.ge)

theorem subdivisionPrice_point_ne : subdivisionPrice pointGraph ≠ 0 := fun h => by
  have := subdivisionPrice_point
  rw [h] at this
  exact absurd this (by norm_num)

theorem small_fewEdges : fewEdges (simplification smallInstance.atomicGraph) := by
  have hE : E(simplification smallInstance.atomicGraph) = ∅ := Set.eq_empty_of_forall_notMem fun e he => by
    obtain ⟨x, y, h⟩ := Graph.exists_isLink_of_mem_edgeSet he
    exact small_simplification_not_isLink h
  have : Subsingleton (intervalGraph smallInstance.guarded).ConnectedComponent := ⟨small_component⟩
  exact ⟨⟨Set.toFinite _, by simp [hE], (ofSimpleGraph_simple _).toLoopless⟩, by simp [hE]⟩

theorem crossingPrice_fewEdges : 1 ≤ crossingPrice fewEdges (⊥ : SimpleGraph Unit) := by
  refine le_max_of_le_right (le_iSup₂_of_le smallInstance ⟨small_fewEdges, ⟨⟨⟨fun _ => (), fun {a b} h => ?_⟩, fun a b _ => ?_⟩⟩⟩ price_small.ge)
  · exact absurd (small_crossing_subsingleton.elim a b) h.ne
  · exact small_crossing_subsingleton.elim a b

/-- The supremum over no instance is `0`. -/
theorem crossingPrice_empty : crossingPrice (fun _ _ _ => False) (⊥ : SimpleGraph Unit) = 0 := by simp [crossingPrice]

theorem crossingPrice_empty_ne : crossingPrice (fun _ _ _ => False) (⊥ : SimpleGraph Unit) ≠ 1 := by
  rw [crossingPrice_empty]
  exact zero_ne_one

theorem classPrice_fewEdges : 1 ≤ classPrice fewEdges := le_max_of_le_right (le_iSup₂_of_le smallInstance small_fewEdges price_small.ge)

theorem classPrice_empty : classPrice (fun _ _ _ => False) = 0 := by simp [classPrice]

theorem classPrice_empty_ne : classPrice (fun _ _ _ => False) ≠ 1 := by
  rw [classPrice_empty]
  exact zero_ne_one

theorem matchingNumber_edgeless : matchingNumber (⊥ : SimpleGraph Bool) = 0 := by
  have key : {m : ℕ | ∃ M : (⊥ : SimpleGraph Bool).Subgraph, M.IsMatching ∧ M.edgeSet.ncard = m} = {0} := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro m ⟨M, -, rfl⟩
      have : M.edgeSet = ∅ := Set.subset_empty_iff.1 (M.edgeSet_subset.trans (by simp))
      simp [this]
    · rintro _ rfl
      exact ⟨⊥, by simp [SimpleGraph.Subgraph.IsMatching], by simp⟩
  rw [matchingNumber, key, csSup_singleton]

/-- A single edge has a matching with one edge. -/
theorem matchingNumber_complete : matchingNumber (⊤ : SimpleGraph Bool) ≠ 0 := by
  have h1 : (⊤ : (⊤ : SimpleGraph Bool).Subgraph).IsMatching := by
    intro v _
    refine ⟨!v, by simp, fun w hw => ?_⟩
    have : v ≠ w := by simpa using hw
    cases v <;> cases w <;> simp_all
  have h2 : 0 < (⊤ : (⊤ : SimpleGraph Bool).Subgraph).edgeSet.ncard :=
    (Set.ncard_pos (Set.toFinite _)).2 ⟨s(false, true), by simp⟩
  have h3 := le_csSup (s := {m : ℕ | ∃ M : (⊤ : SimpleGraph Bool).Subgraph, M.IsMatching ∧ M.edgeSet.ncard = m})
    ⟨(Set.univ : Set (Sym2 Bool)).ncard, by rintro m ⟨M, -, rfl⟩; exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)⟩
    ⟨_, h1, rfl⟩
  exact (h2.trans_le h3).ne'

/-! ## Witnesses for the hypotheses of the theorems -/

theorem pathDist_self {α β : Type} {G : Graph α β} {ℓ : β → ℝ} (hℓ : ∀ e, 0 ≤ ℓ e) {x : α} (hx : x ∈ V(G)) :
    pathDist G ℓ x x = 0 := by
  refine le_antisymm (csInf_le ⟨0, ?_⟩ ⟨[], ⟨hx, rfl⟩, by simp [walkLength]⟩)
    (le_csInf ⟨0, [], ⟨hx, rfl⟩, by simp [walkLength]⟩ ?_)
  all_goals
    rintro r ⟨p, -, rfl⟩
    refine List.sum_nonneg fun r hr => ?_
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hr
    exact hℓ _

/-- What is left of an edge after deleting one end is a single vertex. -/
theorem treeLaw_of_rest {S : Set Bool} (hS : false ∈ S) {F : Graph Bool Unit}
    (hF : IsComponent F (edgeGraph.deleteVerts S)) : ∃ ν, IsTreeLaw F ν ∧ stretch F (fun _ => 1) ν ≤ 1 := by
  have key : ∀ x ∈ V(F), x = true := fun x hx => by
    have := hF.1.1.vertexSet_mono hx
    rw [Graph.vertexSet_deleteVerts] at this
    cases x
    · exact absurd hS this.2
    · rfl
  obtain ⟨v, hv⟩ := hF.1.2.1
  refine point_treeLaw (v := true) (Set.eq_singleton_iff_unique_mem.2 ⟨key v hv ▸ hv, key⟩) ?_ _
  refine Set.eq_empty_of_forall_notMem fun e he => ?_
  obtain ⟨x, y, h⟩ := Graph.exists_isLink_of_mem_edgeSet he
  refine (isLink_edge e x y).1 (Graph.deleteVerts_le.isLink_mono (hF.1.1.isLink_mono h)) ?_
  rw [key x h.left_mem, key y h.right_mem]

theorem isometric_extension_nonvacuous :
  ∃ (α β : Type) (G X : Graph α β) (ℓ : β → ℝ) (A M : ℝ) (μX : PMF (Graph α β))
    (_ : IsFiniteLoopless G)
    (_ : IsConn G)
    (_ : ∀ e ∈ E(G), 0 < ℓ e)
    (_ : IsConn X)
    (_ : IsIsometric X G ℓ)
    (_ : 1 ≤ A)
    (_ : 1 ≤ M)
    (_ : IsTreeLaw X μX)
    (_ : stretch X ℓ μX ≤ A)
    (_ : ∀ F, IsComponent F (G.deleteVerts V(X)) → ∃ ν, IsTreeLaw F ν ∧ stretch F ℓ ν ≤ M), True :=
  ⟨Bool, Unit, edgeGraph, Graph.noEdge {false} Unit, fun _ => 1, 1, 1, PMF.pure (Graph.noEdge {false} Unit),
    edge_finiteLoopless, edge_conn, fun _ _ => one_pos, conn_of_vertexSet (v := false) rfl,
    ⟨end_le_edge, fun x hx y hy => by
      obtain rfl : x = false := hx
      obtain rfl : y = false := hy
      rw [pathDist_self (fun _ => zero_le_one) (by simp), pathDist_self (fun _ => zero_le_one) (by simp [vertexSet_edge])]⟩,
    le_rfl, le_rfl, pure_treeLaw.2 ⟨le_rfl, rfl, conn_of_vertexSet (v := false) rfl, by simp⟩, by simp [stretch],
    fun _ hF => treeLaw_of_rest (by simp) hF, trivial⟩

theorem shortest_path_extension_nonvacuous :
  ∃ (α β : Type) (G : Graph α β) (ℓ : β → ℝ) (M : ℝ) (x y : α) (p : List (β × α))
    (_ : IsFiniteLoopless G)
    (_ : IsConn G)
    (_ : ∀ e ∈ E(G), 0 < ℓ e)
    (_ : IsPath G x p y)
    (_ : walkLength ℓ p = pathDist G ℓ x y)
    (_ : 1 ≤ M)
    (_ : ∀ F, IsComponent F (G.deleteVerts {v | v ∈ walkSupport x p}) → ∃ ν, IsTreeLaw F ν ∧ stretch F ℓ ν ≤ M), True :=
  ⟨Bool, Unit, edgeGraph, fun _ => 1, 1, false, false, [], edge_finiteLoopless, edge_conn, fun _ _ => one_pos,
    ⟨⟨by simp [vertexSet_edge], rfl⟩, by simp [walkSupport]⟩,
    by rw [pathDist_self (fun _ => zero_le_one) (by simp [vertexSet_edge])]; simp [walkLength], le_rfl,
    fun _ hF => treeLaw_of_rest (by simp [walkSupport]) hF, trivial⟩

theorem classes_subgraphs_and_minors_nonvacuous :
  ∃ (_k : ℕ) (α β : Type) (_G : Graph α β), True :=
  ⟨0, Bool, Unit, edgeGraph, trivial⟩

theorem classes_not_contraction_closed_nonvacuous :
  ∃ (k : ℕ)
    (_ : 1 ≤ k), True :=
  ⟨1, le_rfl, trivial⟩

theorem class_stretch_bounds_nonvacuous :
  ∃ (_k : ℕ) (α β : Type) (G : Graph α β)
    (_ : IsConn G)
    (_ : E(G).Nonempty), True :=
  ⟨0, Bool, Unit, edgeGraph, edge_conn, edge_nonempty, trivial⟩

theorem stretch_minor_monotone_nonvacuous :
  ∃ (α β α' β' : Type) (G : Graph α β) (Z : Graph α' β')
    (_ : IsFiniteLoopless G)
    (_ : IsConn G)
    (_ : IsConn Z)
    (_ : E(Z).Nonempty)
    (_ : IsMinor Z G), True :=
  ⟨Bool, Unit, Bool, Unit, edgeGraph, edgeGraph, edge_finiteLoopless, edge_conn, edge_conn, edge_nonempty, isMinor_edge, trivial⟩

theorem minor_stretch_bounds_nonvacuous :
  ∃ (_k : ℕ) (α β α' β' : Type) (G : Graph α β) (Z : Graph α' β')
    (_ : IsConn Z)
    (_ : E(Z).Nonempty)
    (_ : IsMinor Z G), True :=
  ⟨0, Bool, Unit, Bool, Unit, edgeGraph, edgeGraph, edge_conn, edge_nonempty, isMinor_edge, trivial⟩

theorem bounded_adhesion_nonvacuous :
  ∃ (a _i m : ℕ) (α β : Type) (G : Graph α β) (X : Fin m → Set α)
    (_ : IsFiniteLoopless G)
    (_ : 1 ≤ a)
    (_ : IsPathDecomposition G X)
    (_ : adhesion X ≤ a), True :=
  ⟨1, 0, 1, Bool, Unit, edgeGraph, fun _ => Set.univ, edge_finiteLoopless, le_rfl, edge_decomposition, by simp [adhesion], trivial⟩

theorem bounded_pathwidth_nonvacuous :
  ∃ (α β : Type) (G : Graph α β)
    (_ : IsFiniteLoopless G), True :=
  ⟨Bool, Unit, edgeGraph, edge_finiteLoopless, trivial⟩

theorem apex_subset_classV_nonvacuous :
  ∃ (k : ℕ) (α β : Type) (G : Graph α β)
    (_ : apexClass k G), True :=
  ⟨0, Bool, Unit, edgeGraph, by rw [apexClass]; exact fewEdges_classV _ _ _ fewEdges_edge, trivial⟩

theorem decorated_ladders_nonvacuous :
  ∃ (_h : ℕ), True :=
  ⟨0, trivial⟩

theorem diamond_projection_stretch_nonvacuous :
  ∃ (α β : Type) (G : Graph α β)
    (_ : IsFiniteLoopless G)
    (_ : IsConn G)
    (_ : E(G).Nonempty), True :=
  ⟨Bool, Unit, edgeGraph, edge_finiteLoopless, edge_conn, edge_nonempty, trivial⟩

theorem routing_duality_nonvacuous :
  ∃ (α β : Type) (G : Graph α β) (_ : Fintype V(G)) (_ : Fintype E(G)) (ℓ : β → ℝ) (tl hd : E(G) → α)
    (_ : G.Loopless)
    (_ : IsConn G)
    (_ : E(G).Nonempty)
    (_ : ∀ e ∈ E(G), 0 < ℓ e)
    (_ : IsOrientation G tl hd), True :=
  ⟨Bool, Unit, edgeGraph, inferInstance, inferInstance, fun _ => 1, fun _ => false, fun _ => true, edge_finiteLoopless.2.2,
    edge_conn, edge_nonempty, fun _ _ => one_pos, edge_orientation, trivial⟩

theorem subdivision_price_bounds_nonvacuous :
  ∃ (α β : Type) (G : Graph α β)
    (_ : IsFiniteLoopless G)
    (_ : IsConn G)
    (_ : E(G).Nonempty), True :=
  ⟨Bool, Unit, edgeGraph, edge_finiteLoopless, edge_conn, edge_nonempty, trivial⟩

theorem four_bounded_quantities_nonvacuous :
  ∃ (k : ℕ) (KK : GraphClass)
    (_ : ∃ (α β : Type) (G : Graph α β), KK G)
    (_ : ∀ (α β : Type) (G : Graph α β), KK G → classV k G ∧ IsConn G ∧ E(G).Nonempty), True :=
  ⟨0, oneEdge, ⟨Bool, Unit, edgeGraph, oneEdge_edge⟩, fun _ _ _ h => ⟨fewEdges_classV _ _ _ h.1, h.2⟩, trivial⟩

theorem crossing_price_bounds_nonvacuous :
  ∃ (k : ℕ) (CC : GraphClass) (W : Type) (_ : Finite W) (_J : SimpleGraph W)
    (_ : IsMinorClosed CC)
    (_ : ∀ (α β : Type) (G : Graph α β), CC G → classV k G)
    (_ : CC (Graph.noEdge (Set.univ : Set Unit) Empty))
    (_ : Nonempty W ∨ ∃ (α β : Type) (G : Graph α β), CC G ∧ E(G).Nonempty), True :=
  ⟨0, fewEdges, Unit, inferInstance, ⊥, fewEdges_minorClosed, fewEdges_classV, fewEdges_point, .inl ⟨()⟩, trivial⟩

theorem class_price_bounds_nonvacuous :
  ∃ (k : ℕ) (CC : GraphClass)
    (_ : IsMinorClosed CC)
    (_ : ∀ (α β : Type) (G : Graph α β), CC G → classV k G)
    (_ : CC (Graph.noEdge (Set.univ : Set Unit) Empty)), True :=
  ⟨0, fewEdges, fewEdges_minorClosed, fewEdges_classV, fewEdges_point, trivial⟩

theorem crossing_price_attained_nonvacuous :
  ∃ (k : ℕ) (CC : GraphClass) (W : Type) (_ : Finite W) (_J : SimpleGraph W)
    (_ : IsMinorClosed CC)
    (_ : ∀ (α β : Type) (G : Graph α β), CC G → classV k G)
    (_ : CC (Graph.noEdge (Set.univ : Set Unit) Empty))
    (_ : Nonempty W ∨ ∃ (α β : Type) (G : Graph α β), CC G ∧ E(G).Nonempty), True :=
  ⟨0, fewEdges, Unit, inferInstance, ⊥, fewEdges_minorClosed, fewEdges_classV, fewEdges_point, .inl ⟨()⟩, trivial⟩

theorem class_price_attained_nonvacuous :
  ∃ (k : ℕ) (CC : GraphClass)
    (_ : IsMinorClosed CC)
    (_ : ∀ (α β : Type) (G : Graph α β), CC G → classV k G)
    (_ : CC (Graph.noEdge (Set.univ : Set Unit) Empty)), True :=
  ⟨0, fewEdges, fewEdges_minorClosed, fewEdges_classV, fewEdges_point, trivial⟩

theorem least_stretch_attained_nonvacuous :
  ∃ (α β : Type) (G : Graph α β)
    (_ : IsFiniteLoopless G)
    (_ : IsConn G), True :=
  ⟨Bool, Unit, edgeGraph, edge_finiteLoopless, edge_conn, trivial⟩

theorem diamond_height_attained_nonvacuous :
  ∃ (α β : Type) (G : Graph α β)
    (_ : IsFiniteLoopless G), True :=
  ⟨Bool, Unit, edgeGraph, edge_finiteLoopless, trivial⟩

theorem recovery_errors_finite_nonvacuous :
  ∃ (_I : RecoveryInstance), True :=
  ⟨smallInstance, trivial⟩

end SpanningTreesIsometricSubgraphsNetwork.Sanity
