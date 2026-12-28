/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpanningTreesIsometricSubgraphsNetwork.Defs
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

/-!
# Small example graphs

A single edge, two parallel edges, a loop and a single vertex, with their walks, spanning trees, stretch, gradient
projections and routings. `Sanity.lean` uses them.
-/

@[expose] public section

open scoped Graph

noncomputable section

namespace SpanningTreesIsometricSubgraphsNetwork

/-- A single edge with the ends `false` and `true`. -/
def edgeGraph : Graph Bool Unit := Graph.banana false true Set.univ

/-- Two vertices joined by two parallel edges. -/
def doubleEdge : Graph Bool Bool := Graph.banana false true Set.univ

/-- One vertex with a loop. -/
def loopGraph : Graph Unit Unit := Graph.bouquet () Set.univ

/-- One vertex and no edge. -/
def pointGraph : Graph Unit Empty := Graph.noEdge Set.univ Empty

theorem isLink_edge (e : Unit) (x y : Bool) : edgeGraph.IsLink e x y ↔ x ≠ y := by
  cases x <;> cases y <;> simp [edgeGraph, Graph.banana_isLink]

theorem isLink_double (e x y : Bool) : doubleEdge.IsLink e x y ↔ x ≠ y := by
  cases x <;> cases y <;> simp [doubleEdge, Graph.banana_isLink]

theorem vertexSet_edge : V(edgeGraph) = Set.univ := by
  ext x; cases x <;> simp [edgeGraph]

theorem vertexSet_double : V(doubleEdge) = Set.univ := by
  ext x; cases x <;> simp [doubleEdge]

theorem edgeSet_edge : E(edgeGraph) = Set.univ := rfl

theorem edge_finiteLoopless : IsFiniteLoopless edgeGraph :=
  ⟨Set.toFinite _, Set.toFinite _, ⟨fun e x h => (isLink_edge e x x).1 h rfl⟩⟩

theorem edge_conn : IsConn edgeGraph := by
  refine ⟨⟨false, by simp [vertexSet_edge]⟩, fun x _ y _ => ?_⟩
  by_cases h : x = y
  · exact ⟨[], by simp [IsWalk, vertexSet_edge, h]⟩
  · exact ⟨[((), y)], by simp [IsWalk, isLink_edge, vertexSet_edge, h]⟩

theorem edge_nonempty : E(edgeGraph).Nonempty := ⟨(), trivial⟩

/-- A graph with a single vertex and no edge is connected. -/
theorem conn_of_vertexSet {α β : Type} {G : Graph α β} {v : α} (h : V(G) = {v}) : IsConn G :=
  ⟨by simp [h], fun x hx y hy => ⟨[], by simp_all [IsWalk]⟩⟩

theorem point_conn : IsConn pointGraph := conn_of_vertexSet (v := ()) (by ext; simp [pointGraph])

theorem edge_nonseparable : IsNonseparable edgeGraph := by
  refine ⟨edge_conn, edge_nonempty, fun v _ => conn_of_vertexSet (v := !v) ?_⟩
  ext x
  cases x <;> cases v <;> simp [vertexSet_edge]

/-- Without edges a walk stays where it is. -/
theorem walk_of_edgeSet_empty {α β : Type} {G : Graph α β} (h : E(G) = ∅) {x y : α} {p : List (β × α)}
    (hp : IsWalk G x p y) : x = y := by
  cases p with
  | nil => exact hp.2
  | cons a p => exact absurd hp.1.edge_mem (by simp [h])

theorem edgeless_not_conn : ¬ IsConn (Graph.noEdge (Set.univ : Set Bool) Unit) := by
  rintro ⟨-, h⟩
  obtain ⟨p, hp⟩ := h false (by simp) true (by simp)
  exact Bool.false_ne_true (walk_of_edgeSet_empty (by simp) hp)

theorem minor_refl {α β : Type} (G : Graph α β) [hG : G.Loopless] : IsMinor G G := by
  refine ⟨hG, fun z => {z}, fun e => e, fun z hz => ⟨by simpa using hz, conn_of_vertexSet (v := z) rfl⟩,
    fun z _ w _ h => by simpa using h, Subtype.val_injective, fun e z w h => ⟨z, rfl, w, rfl, h⟩⟩

theorem finite_of_minor {α β α' β' : Type} {G : Graph α β} {Z : Graph α' β'} (h : IsMinor Z G)
    (hV : V(G).Finite) (hE : E(G).Finite) : V(Z).Finite ∧ E(Z).Finite ∧ E(Z).ncard ≤ E(G).ncard := by
  obtain ⟨-, S, φ, hS, hd, hφ, hl⟩ := h
  have hmem : ∀ e, φ e ∈ E(G) := fun e => by
    obtain ⟨z, w, hzw⟩ := Graph.exists_isLink_of_mem_edgeSet e.2
    obtain ⟨x, -, y, -, h⟩ := hl e z w hzw
    exact h.edge_mem
  have hEf : E(Z).Finite := by
    have : Finite E(G) := hE
    exact Finite.of_injective (fun e : E(Z) => (⟨φ e, hmem e⟩ : E(G))) fun a b h => hφ (by simpa using h)
  refine ⟨?_, hEf, ?_⟩
  · have : Finite V(G) := hV
    choose f hf using fun z : V(Z) => (hS z z.2).2.1
    refine Finite.of_injective (fun z : V(Z) => (⟨f z, (hS z z.2).1 (hf z)⟩ : V(G))) fun a b h => ?_
    by_contra hne
    have h' : f a = f b := by simpa using h
    exact (Set.disjoint_left.1 (hd a a.2 b b.2 fun e => hne (Subtype.ext e))) (hf a) (h' ▸ hf b)
  · rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    have : Finite E(G) := hE
    exact Nat.card_le_card_of_injective (fun e : E(Z) => (⟨φ e, hmem e⟩ : E(G))) fun a b h => hφ (by simpa using h)

/-- The class of finite loopless graphs with at most one edge. -/
def fewEdges : GraphClass := fun _ _ G => IsFiniteLoopless G ∧ E(G).ncard ≤ 1

theorem fewEdges_minorClosed : IsMinorClosed fewEdges := fun _ _ _ _ _ _ hG hZ => by
  obtain ⟨h1, h2, h3⟩ := finite_of_minor hZ hG.1.1 hG.1.2.1
  exact ⟨⟨h1, h2, hZ.1⟩, h3.trans hG.2⟩

theorem fewEdges_edge : fewEdges edgeGraph := ⟨edge_finiteLoopless, by simp [edgeSet_edge]⟩

theorem fewEdges_point : fewEdges pointGraph :=
  ⟨⟨Set.toFinite _, Set.toFinite _, ⟨fun e => e.elim⟩⟩, by simp [pointGraph]⟩

theorem fewEdges_classV : ∀ (α β : Type) (G : Graph α β), fewEdges G → classV 0 G := by
  intro α β G hG
  rw [classV]
  refine ⟨hG.1, fun h => ?_⟩
  have h1 := (finite_of_minor h hG.1.1 hG.1.2.1).2.2.trans hG.2
  rw [Set.ncard_le_one (Set.toFinite _)] at h1
  have := h1 s(0, 1) (by simp [Graph.ofSimpleGraph]) s(0, 2) (by simp [Graph.ofSimpleGraph])
  revert this
  decide

theorem classU_zero_edge : classU 0 edgeGraph := by
  rw [classU]
  refine ⟨edge_finiteLoopless, SimpleGraph.IsAcyclic.of_card_le_two ?_⟩
  refine (ENat.card_le_card_of_injective (f := fun v : V(edgeGraph) => (v : Bool)) Subtype.val_injective).trans ?_
  simp

theorem pure_treeLaw {α β : Type} {G T : Graph α β} : IsTreeLaw G (PMF.pure T) ↔ IsSpanningTree T G := by
  simp [IsTreeLaw]

/-- A connected graph with a single vertex and no edge is its own spanning tree, with stretch `1`. -/
theorem point_treeLaw {α β : Type} {G : Graph α β} {v : α} (hV : V(G) = {v}) (hE : E(G) = ∅) (ℓ : β → ℝ) :
    ∃ ν, IsTreeLaw G ν ∧ stretch G ℓ ν ≤ 1 :=
  ⟨PMF.pure G, pure_treeLaw.2 ⟨le_rfl, rfl, conn_of_vertexSet hV, by simp [hV, hE]⟩, by simp [stretch, hE]⟩

theorem ofSimpleGraph_simple {α : Type} (G : SimpleGraph α) : (Graph.ofSimpleGraph G).Simple where
  not_isLoopAt e x h := by
    obtain ⟨rfl, h2⟩ : e = s(x, x) ∧ e ∈ G.edgeSet := h
    exact G.loopless.irrefl x h2
  eq_of_isLink e f x y h h' := h.1.trans h'.1.symm

/-- The complete graph on `n` vertices as a multigraph. -/
def complete (n : ℕ) : Graph (Fin n) (Sym2 (Fin n)) := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin n))

theorem complete_loopless (n : ℕ) : (complete n).Loopless := (ofSimpleGraph_simple _).toLoopless

theorem end_le_edge : (Graph.noEdge {false} Unit : Graph Bool Unit) ≤ edgeGraph :=
  Graph.noEdge_le_iff.2 (by simp [vertexSet_edge])

theorem end_not_ge : ¬ edgeGraph ≤ (Graph.noEdge {false} Unit : Graph Bool Unit) := fun h => by
  have := h.vertexSet_mono (show true ∈ V(edgeGraph) by simp [vertexSet_edge])
  simp at this

theorem fewEdges_le {H : Graph Bool Unit} (h : H ≤ edgeGraph) : fewEdges H := by
  refine ⟨⟨Set.toFinite _, Set.toFinite _, ⟨fun e x hx => edge_finiteLoopless.2.2.not_isLoopAt e x (h.isLink_mono hx)⟩⟩, ?_⟩
  exact (Set.ncard_le_ncard (Set.subset_univ _)).trans (by simp)

/-- The connected graphs with exactly one edge. -/
def oneEdge : GraphClass := fun _ _ G => fewEdges G ∧ IsConn G ∧ E(G).Nonempty

theorem oneEdge_edge : oneEdge edgeGraph := ⟨fewEdges_edge, edge_conn, edge_nonempty⟩

theorem walkLength_edge {ℓ : Unit → ℝ} (hℓ : 0 ≤ ℓ ()) {x y : Bool} {p : List (Unit × Bool)} (hp : IsWalk edgeGraph x p y)
    (h : x ≠ y) : ℓ () ≤ walkLength ℓ p := by
  cases p with
  | nil => exact absurd hp.2 h
  | cons a p =>
    have : 0 ≤ (p.map fun a => ℓ a.1).sum := 
      List.sum_nonneg fun r hr => by
        obtain ⟨a, -, rfl⟩ := List.mem_map.1 hr
        exact hℓ
    simpa [walkLength] using this

theorem pathDist_edge {ℓ : Unit → ℝ} (hℓ : 0 ≤ ℓ ()) {x y : Bool} (h : x ≠ y) : pathDist edgeGraph ℓ x y = ℓ () := by
  refine le_antisymm (csInf_le ⟨ℓ (), ?_⟩ ⟨[((), y)], ?_, by simp [walkLength]⟩) (le_csInf ⟨ℓ (), [((), y)], ?_, by simp [walkLength]⟩ ?_)
  · rintro r ⟨p, hp, rfl⟩
    exact walkLength_edge hℓ hp h
  · exact ⟨(isLink_edge _ _ _).2 h, by simp [vertexSet_edge], rfl⟩
  · exact ⟨(isLink_edge _ _ _).2 h, by simp [vertexSet_edge], rfl⟩
  · rintro r ⟨p, hp, rfl⟩
    exact walkLength_edge hℓ hp h

theorem spanningTree_edge {T : Graph Bool Unit} : IsSpanningTree T edgeGraph ↔ T = edgeGraph := by
  constructor
  · rintro ⟨h1, h2, -, h4⟩
    refine Graph.Compatible.ext h2 ?_ (.of_le h1)
    rw [h2, vertexSet_edge, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_bool] at h4
    have : E(T).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨e, he⟩ := this
    ext x
    exact ⟨fun _ => trivial, fun _ => he⟩
  · rintro rfl
    exact ⟨le_rfl, rfl, edge_conn, by simp [vertexSet_edge, edgeSet_edge]⟩

theorem treeLaw_edge {μ : PMF (Graph Bool Unit)} : IsTreeLaw edgeGraph μ ↔ μ = PMF.pure edgeGraph := by
  constructor
  · intro h
    have h1 : μ.support = {edgeGraph} := by
      refine Set.Subset.antisymm (fun T hT => spanningTree_edge.1 (h T hT)) ?_
      obtain ⟨T, hT⟩ := μ.support_nonempty
      rintro _ rfl
      exact spanningTree_edge.1 (h T hT) ▸ hT
    ext T
    by_cases hT : T = edgeGraph
    · subst hT
      rw [(PMF.apply_eq_one_iff μ _).2 h1, PMF.pure_apply_self]
    · rw [PMF.pure_apply_of_ne _ _ hT, PMF.apply_eq_zero_iff, h1]
      exact hT
  · rintro rfl
    exact pure_treeLaw.2 (spanningTree_edge.2 rfl)

theorem expectedDist_pure {α β : Type} (T : Graph α β) (ℓ : β → ℝ) (x y : α) :
    expectedDist (PMF.pure T) ℓ x y = pathDist T ℓ x y := by
  rw [expectedDist, tsum_eq_single T fun T' h => by simp [PMF.pure_apply_of_ne _ _ h]]
  simp

theorem stretch_edge {ℓ : Unit → ℝ} (hℓ : 0 < ℓ ()) : stretch edgeGraph ℓ (PMF.pure edgeGraph) = 1 := by
  rw [stretch, ite_eq_right edge_nonempty.ne_empty]
  convert csSup_singleton (1 : ℝ)
  ext r
  constructor
  · rintro ⟨e, x, y, h, rfl⟩
    rw [expectedDist_pure, pathDist_edge hℓ.le ((isLink_edge _ _ _).1 h)]
    exact div_self hℓ.ne'
  · rintro rfl
    refine ⟨(), false, true, (isLink_edge _ _ _).2 (by simp), ?_⟩
    rw [expectedDist_pure, pathDist_edge hℓ.le (by simp), div_self hℓ.ne']

theorem treeStretch_edge {ℓ : Unit → ℝ} (hℓ : 0 < ℓ ()) : treeStretch edgeGraph ℓ = 1 := by
  rw [treeStretch]
  convert csInf_singleton (1 : ℝ)
  ext r
  constructor
  · rintro ⟨μ, hμ, rfl⟩
    rw [treeLaw_edge.1 hμ]
    exact stretch_edge hℓ
  · rintro rfl
    exact ⟨_, treeLaw_edge.2 rfl, (stretch_edge hℓ).symm⟩

theorem treeStretchSup_edge : treeStretchSup edgeGraph = 1 := by
  refine le_antisymm (iSup₂_le fun ℓ hℓ => ?_) ?_
  · rw [treeStretch_edge (hℓ () trivial)]; rfl
  · refine le_iSup₂_of_le (fun _ => 1) (fun _ _ => one_pos) ?_
    rw [treeStretch_edge one_pos]; rfl

instance : Unique E(edgeGraph) := ⟨⟨⟨(), trivial⟩⟩, fun _ => rfl⟩

theorem maxNorm_edge (ℓ : Unit → ℝ) (x : E(edgeGraph) → ℝ) : maxNorm ℓ x = |x default| / ℓ () := by
  rw [maxNorm, ciSup_unique]

theorem edge_orientation : IsOrientation edgeGraph (fun _ => false) (fun _ => true) :=
  fun e => (isLink_edge _ _ _).2 (by simp)

theorem gradientSpace_edge {tl hd : E(edgeGraph) → Bool} (h : IsOrientation edgeGraph tl hd) :
    gradientSpace tl hd = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  have hne := (isLink_edge _ _ _).1 (h default)
  refine ⟨fun v => if v = hd default then x default else 0, funext fun e => ?_⟩
  rw [Subsingleton.elim e default]
  simp [hne]

theorem gradientProjection_edge {tl hd : E(edgeGraph) → Bool} (h : IsOrientation edgeGraph tl hd)
    {P : (E(edgeGraph) → ℝ) →ₗ[ℝ] (E(edgeGraph) → ℝ)} : IsGradientProjection tl hd P ↔ P = LinearMap.id := by
  rw [IsGradientProjection, gradientSpace_edge h]
  constructor
  · rintro ⟨h1, h2⟩
    refine LinearMap.ext fun x => ?_
    obtain ⟨y, rfl⟩ := LinearMap.range_eq_top.1 h2 x
    exact LinearMap.congr_fun h1 y
  · rintro rfl
    exact ⟨rfl, LinearMap.range_id⟩

theorem operatorNorm_id_edge {ℓ : Unit → ℝ} (hℓ : 0 < ℓ ()) :
    operatorNorm (G := edgeGraph) ℓ LinearMap.id = 1 := by
  refine le_antisymm (csInf_le ⟨0, fun c hc => hc.1⟩ ⟨zero_le_one, fun x => by simp⟩)
    (le_csInf ⟨1, zero_le_one, fun x => by simp⟩ ?_)
  rintro c ⟨-, hc⟩
  have h1 := hc fun _ => ℓ ()
  simpa [maxNorm_edge, abs_of_pos hℓ, div_self hℓ.ne'] using h1

theorem projectionNorm_edge {ℓ : Unit → ℝ} (hℓ : 0 < ℓ ()) : projectionNorm edgeGraph ℓ = 1 := by
  rw [projectionNorm]
  convert csInf_singleton (1 : ℝ)
  ext r
  constructor
  · rintro ⟨tl, hd, h, P, hP, rfl⟩
    rw [(gradientProjection_edge h).1 hP]
    exact operatorNorm_id_edge hℓ
  · rintro rfl
    exact ⟨_, _, edge_orientation, _, (gradientProjection_edge edge_orientation).2 rfl, (operatorNorm_id_edge hℓ).symm⟩

theorem projectionNormSup_edge : projectionNormSup edgeGraph = 1 := by
  refine le_antisymm (iSup₂_le fun ℓ hℓ => ?_) ?_
  · rw [projectionNorm_edge (hℓ () trivial)]; rfl
  · refine le_iSup₂_of_le (fun _ => 1) (fun _ _ => one_pos) ?_
    rw [projectionNorm_edge one_pos]; rfl

/-- The two ends of the single edge, as elements of its vertex set. -/
def edgeEnd (b : Bool) : V(edgeGraph) := ⟨b, by simp [vertexSet_edge]⟩

instance : Fintype V(edgeGraph) := Fintype.ofSurjective edgeEnd fun v => ⟨v, rfl⟩

theorem sum_edgeEnd {M : Type} [AddCommMonoid M] (f : V(edgeGraph) → M) : ∑ v, f v = f (edgeEnd true) + f (edgeEnd false) := by
  rw [← Fintype.sum_bool fun b => f (edgeEnd b)]
  exact (Function.Bijective.sum_comp ⟨fun a b h => by simpa [edgeEnd] using h, fun v => ⟨v, rfl⟩⟩ f).symm

theorem mem_zeroSum_edge (b : V(edgeGraph) → ℝ) : b ∈ zeroSumDemands edgeGraph ↔ b (edgeEnd true) + b (edgeEnd false) = 0 := by
  rw [zeroSumDemands, LinearMap.mem_ker, sum_edgeEnd]
  rfl

theorem incidence_edge (b : Bool) (f : E(edgeGraph) → ℝ) :
    (incidence (G := edgeGraph) (fun _ => false) (fun _ => true)).mulVec f (edgeEnd b) = (if b then 1 else -1) * f default := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_unique]
  cases b <;> simp [incidence, edgeEnd]

/-- The routing that sends the demand at `true` over the edge. -/
def edgeRouting : zeroSumDemands edgeGraph →ₗ[ℝ] (E(edgeGraph) → ℝ) :=
  LinearMap.pi fun _ => (LinearMap.proj (edgeEnd true)).comp (zeroSumDemands edgeGraph).subtype

theorem edgeRouting_apply (b : zeroSumDemands edgeGraph) (e) : edgeRouting b e = b.1 (edgeEnd true) := rfl

theorem edgeRouting_routing : IsLinearRouting (G := edgeGraph) (fun _ => false) (fun _ => true) edgeRouting := by
  intro b
  have hb := (mem_zeroSum_edge b.1).1 b.2
  funext v
  obtain ⟨v, hv⟩ := v
  have h := incidence_edge v (edgeRouting b)
  rw [edgeRouting_apply] at h
  refine h.trans ?_
  cases v
  · change _ = b.1 (edgeEnd false)
    simp; linarith
  · change _ = b.1 (edgeEnd true)
    simp

theorem sumNorm_edge (ℓ : Unit → ℝ) (f : E(edgeGraph) → ℝ) : sumNorm ℓ f = ℓ () * |f default| := by
  rw [sumNorm, Fintype.sum_unique]

theorem routingCost_edge (ℓ : Unit → ℝ) (b : zeroSumDemands edgeGraph) :
    routingCost (G := edgeGraph) ℓ (fun _ => false) (fun _ => true) b = ℓ () * |b.1 (edgeEnd true)| := by
  rw [routingCost]
  convert csInf_singleton (ℓ () * |b.1 (edgeEnd true)|)
  ext r
  constructor
  · rintro ⟨f, hf, rfl⟩
    have h := incidence_edge true f
    rw [hf] at h
    simp only [ite_true, one_mul] at h
    rw [Set.mem_singleton_iff, sumNorm_edge, ← h]
  · rintro rfl
    exact ⟨edgeRouting b, edgeRouting_routing b, by rw [sumNorm_edge, edgeRouting_apply]⟩

/-- One unit of demand from `false` to `true`. -/
def unitDemand : zeroSumDemands edgeGraph :=
  ⟨fun v => if v.1 then 1 else -1, by rw [mem_zeroSum_edge]; simp [edgeEnd]⟩

theorem unitDemand_true : unitDemand.1 (edgeEnd true) = 1 := by simp [unitDemand, edgeEnd]

theorem routingRatio_edge {ℓ : Unit → ℝ} (hℓ : 0 < ℓ ()) :
    routingRatio (G := edgeGraph) ℓ (fun _ => false) (fun _ => true) edgeRouting = 1 := by
  rw [routingRatio]
  convert csSup_singleton (1 : ℝ)
  ext r
  constructor
  · rintro ⟨b, hb, rfl⟩
    rw [Set.mem_singleton_iff, routingCost_edge, sumNorm_edge, edgeRouting_apply]
    refine div_self (mul_ne_zero hℓ.ne' (abs_ne_zero.2 fun h => hb (Subtype.ext (funext fun v => ?_))))
    have h2 := (mem_zeroSum_edge b.1).1 b.2
    obtain ⟨v, hv⟩ := v
    cases v
    · change b.1 (edgeEnd false) = 0
      linarith
    · exact h
  · rintro rfl
    refine ⟨unitDemand, fun h => ?_, ?_⟩
    · have := unitDemand_true
      rw [h] at this
      exact zero_ne_one this
    · rw [routingCost_edge, sumNorm_edge, edgeRouting_apply, unitDemand_true]
      simp [hℓ.ne']

end SpanningTreesIsometricSubgraphsNetwork
