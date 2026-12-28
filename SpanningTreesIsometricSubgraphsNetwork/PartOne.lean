/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import SpanningTreesIsometricSubgraphsNetwork.Extension

/-!
# Part (I)

The two sentences of Part (I) as they are stated in `Challenge.lean`. A shortest path is an isometric subgraph and has
itself as its only spanning tree, so the second sentence is the first one for `A = 1` and a point mass.
-/

@[expose] public section

open scoped Graph

noncomputable section

namespace SpanningTreesIsometricSubgraphsNetwork

variable {α β : Type} {G X K : Graph α β} {ℓ : β → ℝ} {x y : α} {p : List (β × α)}

/-! ### The graph of a path -/

/-- The subgraph of the vertices and edges that a walk uses. -/
def trail (G : Graph α β) (x : α) (p : List (β × α)) : Graph α β :=
  (G.restrict {e | e ∈ p.map Prod.fst}).induce {v | v ∈ walkSupport x p}

theorem trail_vertexSet : V(trail G x p) = {v | v ∈ walkSupport x p} := rfl

theorem trail_le (h : IsWalk G x p y) : trail G x p ≤ G :=
  ⟨fun _ hv => h.support_mem hv, fun _ _ _ hl => hl.1.2⟩

theorem trail_isLink {e : β} {a b : α} : (trail G x p).IsLink e a b ↔
    (e ∈ p.map Prod.fst ∧ G.IsLink e a b) ∧ a ∈ walkSupport x p ∧ b ∈ walkSupport x p := Iff.rfl

theorem trail_walk (h : IsWalk G x p y) : IsWalk (trail G x p) x p y :=
  h.transfer start_mem_walkSupport fun _ _ _ h1 h2 h3 h4 => trail_isLink.2 ⟨⟨List.mem_map_of_mem h1, h4⟩, h2, h3⟩

theorem trail_conn (h : IsWalk G x p y) : IsConn (trail G x p) := by
  refine isConn_of_center x start_mem_walkSupport fun v hv => ?_
  obtain ⟨p₁, p₂, -, h1, -⟩ := (trail_walk h).split hv
  exact Reach.symm ⟨p₁, h1⟩

theorem trail_edgeSet (h : IsWalk G x p y) : E(trail G x p) = {e | e ∈ p.map Prod.fst} := by
  ext e
  constructor
  · intro he
    obtain ⟨a, b, hab⟩ := Graph.exists_isLink_of_mem_edgeSet he
    exact (trail_isLink.1 hab).1.1
  · intro he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he
    exact (trail_walk h).edge_mem ha

theorem trail_tree (hG : IsFiniteLoopless G) (h : IsPath G x p y) : IsSpanningTree (trail G x p) (trail G x p) := by
  classical
  have h1 := (trail_conn h.1).card_le (hG.mono (trail_le h.1))
  refine ⟨le_rfl, rfl, trail_conn h.1, le_antisymm ?_ h1⟩
  have h2 : {v | v ∈ walkSupport x p} = ((walkSupport x p).toFinset : Set α) := by ext; simp
  have h3 : {e | e ∈ p.map Prod.fst} = ((p.map Prod.fst).toFinset : Set β) := by ext; simp
  rw [trail_edgeSet h.1, trail_vertexSet, h2, h3, Set.ncard_coe_finset, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup h.2]
  have := (p.map Prod.fst).toFinset_card_le
  simp only [walkSupport, List.length_cons, List.length_map] at *
  omega

/-- A shortest path is isometric. -/
theorem trail_isometric (hℓ : ∀ e ∈ E(G), 0 < ℓ e) (h : IsWalk G x p y)
    (hs : walkLength ℓ p = pathDist G ℓ x y) {u v : α} (hu : u ∈ walkSupport x p) (hv : v ∈ walkSupport x p) :
    pathDist (trail G x p) ℓ u v = pathDist G ℓ u v := by
  have hle := trail_le h
  have hℓ' : ∀ e ∈ E(trail G x p), 0 < ℓ e := fun e he => hℓ e (hle.edgeSet_mono he)
  refine le_antisymm ?_ (pathDist_mono hℓ hle ((trail_conn h).reach hu hv))
  -- one direction along the path
  have key : ∀ p₁ p₂ p₃ u v, p = p₁ ++ (p₂ ++ p₃) → IsWalk (trail G x p) x p₁ u → IsWalk (trail G x p) u p₂ v →
      IsWalk (trail G x p) v p₃ y → pathDist (trail G x p) ℓ u v ≤ pathDist G ℓ u v := by
    intro p₁ p₂ p₃ u v hp h1 h2 h3
    refine (pathDist_le hℓ' h2).trans ?_
    have h4 := pathDist_le hℓ (h1.mono hle)
    have h5 := pathDist_le hℓ (h3.mono hle)
    have h6 : Reach G u v := ⟨_, h2.mono hle⟩
    have h7 := pathDist_triangle hℓ (⟨_, h1.mono hle⟩ : Reach G x u) (h6.trans ⟨_, h3.mono hle⟩)
    have h8 := pathDist_triangle hℓ h6 ⟨_, h3.mono hle⟩
    have h9 : walkLength ℓ p = walkLength ℓ p₁ + (walkLength ℓ p₂ + walkLength ℓ p₃) := by
      conv_lhs => rw [hp]
      rw [walkLength_append, walkLength_append]
    linarith
  obtain ⟨p₁, p₂, hp, h1, h2⟩ := (trail_walk h).split hu
  have hv' : v ∈ walkSupport x (p₁ ++ p₂) := hp ▸ hv
  rcases (mem_walkSupport_append h1).1 hv' with h3 | h3
  · obtain ⟨p₃, p₄, rfl, h4, h5⟩ := h1.split h3
    rw [pathDist_comm, pathDist_comm (G := G)]
    exact key p₃ p₄ p₂ v u (by rw [hp, List.append_assoc]) h4 h5 h2
  · obtain ⟨p₃, p₄, rfl, h4, h5⟩ := h2.split h3
    exact key p₁ p₃ p₄ u v hp h1 h4 h5

/-! ### Part (I) for `Str` -/

/-- Part (I) in terms of `Str`. -/
theorem Str.extend (hG : IsFiniteLoopless G) (hGc : IsConn G) (hℓ : ∀ e ∈ E(G), 0 < ℓ e) (hXG : X ≤ G)
    (hiso : ∀ x ∈ V(X), ∀ y ∈ V(X), pathDist X ℓ x y = pathDist G ℓ x y) (hXc : IsConn X) {A M : ℝ} (hA1 : 1 ≤ A)
    (hM1 : 1 ≤ M) (hA : Str X ℓ A) (hM : ∀ F, IsComponent F (G.deleteVerts V(X)) → Str F ℓ M) : Str G ℓ (57 * A * M) := by
  obtain ⟨μX, h1, h2⟩ := hA
  obtain ⟨μ, -, h3, h4⟩ := SpanningTreesIsometricSubgraphsNetwork.extend hG hGc hℓ hXG hiso hXc
    (μX := μX.map fun F => X.restrict F) (h1.map fun _ h => h) hA1 hM1 (fun e x y he => by rw [Law.E_map]; exact h2 e x y he) hM
  refine ⟨μ.map fun a => E(a.2), h3.map fun a ha => ha.2.1.eq_restrict ▸ ha.2.1, fun e x y he => ?_⟩
  rw [Law.E_map]
  refine le_trans (le_of_eq (Law.E_congr h3 fun a ha => ?_)) (h4 e x y he)
  rw [← ha.2.1.eq_restrict]

/-- A graph that is a tree, for example a path or a single vertex. -/
theorem Str.of_tree (hℓ : ∀ e ∈ E(X), 0 < ℓ e) (h : IsSpanningTree X X) : Str X ℓ 1 := by
  refine ⟨Law.pure E(X), Law.all_pure (h.eq_restrict ▸ h), fun e x y he => ?_⟩
  rw [Law.E_pure, ← h.eq_restrict, one_mul]
  exact pathDist_link hℓ he

theorem Law.toPMF_congr {A : Type} {μ ν : Law A} (h : ∀ f, μ.E f = ν.E f) : μ.toPMF = ν.toPMF := by
  classical
  ext a
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), Law.toPMF_apply_toReal,
    Law.toPMF_apply_toReal]
  have h1 : ∀ μ : Law A, (∑ ω, if a = μ.val ω then μ.w ω else 0) = μ.E fun b => if a = b then 1 else 0 := by
    intro μ
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp
  rw [h1, h1, h]

/-! ### The compared theorems -/

/-- Part (I), first sentence. Let `X` be a connected isometric subgraph of the connected graph `G` with positive edge lengths,
let `μX` be a distribution on the spanning trees of `X` of stretch at most `A`, `A ≥ 1`, and let every connected component
of `G - V(X)` have a distribution on its spanning trees of stretch at most `M`, `M ≥ 1`. Then `G` has a distribution on
its spanning trees of stretch at most `8001 A M ≤ 10^5 A M` whose restriction to `X`, the law of the graph with the vertices
of `X` and the common edges of `X` and `T`, is exactly `μX`. -/
theorem isometric_extension
    {α β : Type} (G X : Graph α β) (ℓ : β → ℝ) (A M : ℝ) (μX : PMF (Graph α β)) (hG : IsFiniteLoopless G)
    (hGc : IsConn G) (hℓ : ∀ e ∈ E(G), 0 < ℓ e) (hXc : IsConn X) (hX : IsIsometric X G ℓ) (hA : 1 ≤ A) (hM : 1 ≤ M)
    (hμX : IsTreeLaw X μX) (hs : stretch X ℓ μX ≤ A)
    (hF : ∀ F, IsComponent F (G.deleteVerts V(X)) → ∃ ν, IsTreeLaw F ν ∧ stretch F ℓ ν ≤ M) :
    ∃ μ : PMF (Graph α β), IsTreeLaw G μ ∧ stretch G ℓ μ ≤ 8001 * A * M ∧ 8001 * A * M ≤ 10 ^ 5 * A * M ∧
      μ.map (fun T => X.restrict E(T)) = μX := by
  have hAM : 1 ≤ A * M := by nlinarith
  have hXf := hG.mono hX.1
  have hXℓ : ∀ e ∈ E(X), 0 < ℓ e := fun e he => hℓ e (hX.1.edgeSet_mono he)
  obtain ⟨μ₀, rfl, h1⟩ := exists_law hXf hμX
  rw [stretch_le_iff hXf hXℓ hA] at hs
  obtain ⟨μ, h2, h3, h4⟩ := extend hG hGc hℓ hX.1 hX.2 hXc h1 hA hM
    (fun e x y he => by rw [← expectedDist_toPMF]; exact hs e x y he) (fun F hF' => by
      obtain ⟨ν, h5, h6⟩ := hF F hF'
      have hle : F ≤ G := hF'.prop.1.trans Graph.deleteVerts_le
      exact str_of_treeLaw (hG.mono hle) (fun e he => hℓ e (hle.edgeSet_mono he)) hM h5 h6)
  refine ⟨(μ.map Prod.snd).toPMF, Law.toPMF_support (h3.map fun a ha => ha.2.1), ?_, by nlinarith, ?_⟩
  · rw [stretch_le_iff hG hℓ (by nlinarith)]
    intro e x y he
    rw [expectedDist_toPMF, Law.E_map]
    refine (h4 e x y he).trans (mul_le_mul_of_nonneg_right (by nlinarith) (hℓ e he.edge_mem).le)
  · rw [Law.toPMF_map]
    refine Law.toPMF_congr fun f => ?_
    rw [Law.E_map, Law.E_map, ← h2 f]
    refine Law.E_congr h3 fun a ha => ?_
    have h5 : X.restrict E(a.2) = X.restrict E(a.1) := by
      rw [← ha.2.2]
      refine Graph.ext rfl fun e x y => ?_
      exact ⟨fun h => ⟨⟨h.2.edge_mem, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
    rw [h5, ← ha.1.eq_restrict]

/-- Part (I), last sentence. Let `p` be a shortest path from `x` to `y` in the connected graph `G` with positive edge lengths,
and let every connected component of the graph left after deleting the vertices of `p` have a distribution on its spanning
trees of stretch at most `M`, `M ≥ 1`. Then `G` has a distribution on its spanning trees of stretch at most `8001 M` all of
whose trees contain every edge of `p`. -/
theorem shortest_path_extension
    {α β : Type} (G : Graph α β) (ℓ : β → ℝ) (M : ℝ) (x y : α) (p : List (β × α)) (hG : IsFiniteLoopless G)
    (hGc : IsConn G) (hℓ : ∀ e ∈ E(G), 0 < ℓ e) (hp : IsPath G x p y) (hs : walkLength ℓ p = pathDist G ℓ x y)
    (hM : 1 ≤ M)
    (hF : ∀ F, IsComponent F (G.deleteVerts {v | v ∈ walkSupport x p}) → ∃ ν, IsTreeLaw F ν ∧ stretch F ℓ ν ≤ M) :
    ∃ μ : PMF (Graph α β), IsTreeLaw G μ ∧ stretch G ℓ μ ≤ 8001 * M ∧ ∀ T ∈ μ.support, ∀ a ∈ p, a.1 ∈ E(T) := by
  have hle := trail_le hp.1
  have ht := trail_tree hG hp
  obtain ⟨μ, h2, h3, h4⟩ := extend (μX := Law.pure (trail G x p)) hG hGc hℓ hle
    (fun u hu v hv => trail_isometric hℓ hp.1 hs hu hv) (trail_conn hp.1) (Law.all_pure ht) le_rfl hM
    (fun e x y he => by
      rw [Law.E_pure, one_mul]; exact pathDist_link (fun e he => hℓ e (hle.edgeSet_mono he)) he) (fun F hF' => by
      obtain ⟨ν, h5, h6⟩ := hF F hF'
      have hle : F ≤ G := hF'.prop.1.trans Graph.deleteVerts_le
      exact str_of_treeLaw (hG.mono hle) (fun e he => hℓ e (hle.edgeSet_mono he)) hM h5 h6)
  have h5 : μ.All fun a => IsSpanningTree a.2 G ∧ ∀ b ∈ p, b.1 ∈ E(a.2) := by
    intro ω
    refine ⟨(h3 ω).2.1, fun b hb => ?_⟩
    have h6 : b.1 ∈ E(trail G x p) := (trail_walk hp.1).edge_mem hb
    -- a spanning tree of a tree has all its edges
    have h7 : E((μ.val ω).1) = E(trail G x p) := by
      refine Set.eq_of_subset_of_ncard_le (h3 ω).1.1.edgeSet_mono ?_ (hG.2.1.subset hle.edgeSet_mono)
      have h8 := (h3 ω).1.2.2.2
      have h9 := ht.2.2.2
      rw [(h3 ω).1.2.1] at h8
      omega
    rw [← h7, ← (h3 ω).2.2] at h6
    exact h6.2
  refine ⟨(μ.map Prod.snd).toPMF, Law.toPMF_support (h5.map fun a ha => ha.1), ?_,
    Law.toPMF_support (h5.map fun a ha => ha.2)⟩
  rw [stretch_le_iff hG hℓ (by linarith)]
  intro e x y he
  rw [expectedDist_toPMF, Law.E_map]
  exact (h4 e x y he).trans (mul_le_mul_of_nonneg_right (by linarith) (hℓ e he.edge_mem).le)

end SpanningTreesIsometricSubgraphsNetwork
