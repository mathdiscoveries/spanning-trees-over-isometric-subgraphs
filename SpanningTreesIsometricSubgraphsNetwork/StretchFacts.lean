/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import SpanningTreesIsometricSubgraphsNetwork.Blocks
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.Lattice

/-!
# Basic facts about the least stretch

Let `G` be a finite connected loopless graph with positive edge lengths `ℓ`. It has a spanning tree, and `τ(G, ℓ)` is
bounded by a number that depends only on the number of vertices (`exists_str`). The least stretch is at least `1` if there is an edge, and it is attained, because the distributions on the
finitely many spanning trees form a compact simplex (`least_stretch_attained`). A connected spanning subgraph of `G` is a spanning tree
as soon as each of its edges is a bridge (`tree_of_bridges`).
-/

@[expose] public section

open scoped Graph

noncomputable section

namespace SpanningTreesIsometricSubgraphsNetwork

variable {α β : Type} {G T : Graph α β} {ℓ : β → ℝ} {x y : α}

/-- Bounded stretch with a constant that depends only on the number of vertices. -/
theorem exists_str : ∀ (n : ℕ) (G : Graph α β), V(G).ncard ≤ n → IsFiniteLoopless G → IsConn G → ∀ ℓ : β → ℝ, (∀ e ∈ E(G), 0 < ℓ e) →
    Str G ℓ (57 ^ n) := by
  intro n
  induction n with
  | zero =>
    intro G hn hG hc
    have := (Set.ncard_pos hG.1).2 hc.1
    omega
  | succ n ih =>
    intro G hn hG hc ℓ hℓ
    obtain ⟨c, hcG⟩ := hc.1
    -- the graph with the single vertex `c`
    let X : Graph α β := G.induce {c}
    have hXG : X ≤ G := induce_le_of (Set.singleton_subset_iff.2 hcG)
    have hXE : ¬ E(X).Nonempty := by
      rintro ⟨e, he⟩
      obtain ⟨a, b, hl⟩ := Graph.exists_isLink_of_mem_edgeSet he
      exact hG.ne hl.1 ((Set.mem_singleton_iff.1 hl.2.1).trans (Set.mem_singleton_iff.1 hl.2.2).symm)
    have hXc : IsConn X := isConn_of_center c rfl fun v hv => by
      rw [Set.mem_singleton_iff.1 (show v ∈ ({c} : Set α) from hv)]; exact Reach.refl (show c ∈ V(X) from rfl)
    have hℓX : ∀ e ∈ E(X), 0 < ℓ e := fun e he => hℓ e (hXG.edgeSet_mono he)
    have hXt : Str X ℓ 1 := by
      refine Str.of_tree hℓX ⟨le_rfl, rfl, hXc, ?_⟩
      rw [Set.not_nonempty_iff_eq_empty.1 hXE, show V(X) = {c} from rfl, Set.ncard_empty, Set.ncard_singleton]
    have key := Str.extend (A := 1) (M := 57 ^ n) hG hc hℓ hXG (fun x hx y hy => by
      rw [Set.mem_singleton_iff.1 (show x ∈ ({c} : Set α) from hx), Set.mem_singleton_iff.1 (show y ∈ ({c} : Set α) from hy),
        pathDist_self hℓ hcG, pathDist_self hℓX (show c ∈ V(X) from rfl)]) hXc le_rfl (one_le_pow₀ (by norm_num)) hXt fun F hF => by
        have hle : F ≤ G := hF.1.1.trans Graph.deleteVerts_le
        refine ih F ?_ (hG.mono hle) hF.1.2 ℓ fun e he => hℓ e (hle.edgeSet_mono he)
        have h1 : V(F) ⊆ V(G) \ {c} := fun v hv => by
          have := mem_deleteVerts.1 (hF.1.1.vertexSet_mono hv); exact ⟨this.1, this.2⟩
        have h2 := Set.ncard_le_ncard h1 (hG.1.subset Set.sdiff_subset)
        have h3 := Set.ncard_sdiff_singleton_add_one hcG hG.1
        omega
    rw [mul_one, ← pow_succ'] at key
    exact key

/-- A connected graph has a spanning tree. -/
theorem exists_spanningTree (hG : IsFiniteLoopless G) (hc : IsConn G) : ∃ F : Set β, IsSpanningTree (G.restrict F) G := by
  obtain ⟨μ, h1, -⟩ := exists_str _ G le_rfl hG hc (fun _ => 1) fun _ _ => one_pos
  obtain ⟨ω, -⟩ := μ.exists_val
  exact ⟨_, h1 ω⟩

/-- Every edge of a spanning tree is a bridge. -/
theorem IsSpanningTree.bridge (hG : IsFiniteLoopless G) (h : IsSpanningTree T G) {e : β} (he : T.IsLink e x y) :
    ¬ Reach (T.deleteEdges {e}) x y := by
  intro hr
  have hT := hG.mono h.1
  have hle : T.deleteEdges {e} ≤ T := Graph.deleteEdges_le
  have hc : IsConn (T.deleteEdges {e}) := by
    refine isConn_of_center x he.left_mem fun v hv => ?_
    refine Reach.symm ((h.2.2.1.reach he.left_mem hv).closed (W := {u | Reach (T.deleteEdges {e}) x u}) (fun f a b hl ha => ?_)
      (Reach.refl he.left_mem))
    by_cases hf : f = e
    · subst hf
      rcases hl.eq_and_eq_or_eq_and_eq he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hr
      · exact Reach.refl he.left_mem
    · exact Reach.trans ha (Reach.of_link (e := f) (by rw [Graph.deleteEdges_isLink]; exact ⟨hl, hf⟩))
  have h1 := hc.card_le (hT.mono hle)
  have h2 : E(T.deleteEdges {e}) ⊆ E(T) \ {e} := fun f hf => by
    obtain ⟨a, b, hl⟩ := Graph.exists_isLink_of_mem_edgeSet hf
    rw [Graph.deleteEdges_isLink] at hl
    exact ⟨hl.1.edge_mem, hl.2⟩
  have h3 := Set.ncard_le_ncard h2 (hT.2.1.subset Set.sdiff_subset)
  have h4 := Set.ncard_sdiff_singleton_add_one he.edge_mem hT.2.1
  have h5 := h.2.2.2
  have h6 : V(T.deleteEdges {e}).ncard = V(T).ncard := rfl
  omega

/-- A connected spanning subgraph all of whose edges are bridges is a spanning tree. -/
theorem tree_of_bridges (hG : IsFiniteLoopless G) (hT : T ≤ G) (hV : V(T) = V(G)) (hc : IsConn T)
    (hb : ∀ e x y, T.IsLink e x y → ¬ Reach (T.deleteEdges {e}) x y) : IsSpanningTree T G := by
  obtain ⟨F, hF⟩ := exists_spanningTree (hG.mono hT) hc
  have hEF : E(T) ⊆ F := fun e he => by
    by_contra hn
    obtain ⟨a, b, hl⟩ := Graph.exists_isLink_of_mem_edgeSet he
    refine hb e a b hl ((hF.2.2.1.reach hl.left_mem hl.right_mem).mono ⟨subset_rfl, fun f u v hf => ?_⟩)
    rw [Graph.deleteEdges_isLink]
    exact ⟨hf.2, fun h => hn ((Set.mem_singleton_iff.1 h) ▸ hf.1)⟩
  have h1 := (isSpanningTree_restrict_iff.1 hF).2
  rw [Set.inter_eq_left.2 hEF] at h1
  exact ⟨hT, hV, hc, h1⟩

/-- A walk between different vertices has an edge, so it is at least as long as the shortest edge. -/
theorem le_pathDist_of_ne {m : ℝ} (hr : Reach G x y) (hxy : x ≠ y) (hℓ : ∀ e ∈ E(G), 0 < ℓ e) (hm : ∀ e ∈ E(G), m ≤ ℓ e) :
    m ≤ pathDist G ℓ x y := by
  refine le_pathDist hr fun p hp => ?_
  cases p with
  | nil => exact absurd hp.2 hxy
  | cons a p =>
    rw [walkLength_cons]
    have h1 := hm a.1 hp.1.edge_mem
    have h2 := walkLength_nonneg (p := p) (ℓ := ℓ) fun b hb => (hℓ _ (hp.2.edge_mem hb)).le
    linarith

theorem le_stretch (hG : IsFiniteLoopless G) (ν : PMF (Graph α β)) {e : β} (he : G.IsLink e x y) :
    expectedDist ν ℓ x y / ℓ e ≤ stretch G ℓ ν := by
  unfold stretch
  rw [ite_eq_right (Set.nonempty_iff_ne_empty.1 ⟨e, he.edge_mem⟩)]
  refine le_csSup ?_ ⟨e, x, y, he, rfl⟩
  refine (((hG.2.1.prod (hG.1.prod hG.1)).image fun a : β × α × α => expectedDist ν ℓ a.2.1 a.2.2 / ℓ a.1).subset ?_).bddAbove
  rintro r ⟨e, x, y, h, rfl⟩
  exact ⟨(e, x, y), ⟨h.edge_mem, h.left_mem, h.right_mem⟩, rfl⟩

theorem one_le_stretch (hG : IsFiniteLoopless G) (hℓ : ∀ e ∈ E(G), 0 < ℓ e) {ν : PMF (Graph α β)} (hν : IsTreeLaw G ν) :
    1 ≤ stretch G ℓ ν := by
  by_cases hE : E(G) = ∅
  · unfold stretch; rw [ite_eq_left hE]
  obtain ⟨e, he, hmin⟩ := Set.exists_min_image E(G) ℓ hG.2.1 (Set.nonempty_iff_ne_empty.2 hE)
  obtain ⟨x, y, hl⟩ := Graph.exists_isLink_of_mem_edgeSet he
  refine le_trans ?_ (le_stretch hG ν hl)
  rw [one_le_div (hℓ e he)]
  obtain ⟨μ, rfl, h2⟩ := exists_law hG hν
  rw [expectedDist_toPMF]
  refine (Law.E_const μ (ℓ e)).symm.le.trans (Law.E_mono h2 fun T hT => ?_)
  exact le_pathDist_of_ne (hT.2.2.1.reach (hT.2.1 ▸ hl.left_mem) (hT.2.1 ▸ hl.right_mem)) (hG.ne hl)
    (fun f hf => hℓ f (hT.1.edgeSet_mono hf)) fun f hf => hmin f (hT.1.edgeSet_mono hf)

theorem exists_treeLaw (hG : IsFiniteLoopless G) (hc : IsConn G) (hℓ : ∀ e ∈ E(G), 0 < ℓ e) :
    ∃ ν, IsTreeLaw G ν ∧ stretch G ℓ ν ≤ 57 ^ V(G).ncard :=
  treeLaw_of_str hG hℓ (one_le_pow₀ (by norm_num)) (exists_str _ G le_rfl hG hc ℓ hℓ)

theorem one_le_treeStretch (hG : IsFiniteLoopless G) (hc : IsConn G) (hℓ : ∀ e ∈ E(G), 0 < ℓ e) : 1 ≤ treeStretch G ℓ := by
  obtain ⟨ν, hν, -⟩ := exists_treeLaw hG hc hℓ
  refine le_csInf ⟨_, ν, hν, rfl⟩ ?_
  rintro r ⟨ν, hν, rfl⟩
  exact one_le_stretch hG hℓ hν

/-- Every number larger than the least stretch is a bound for some random spanning tree. -/
theorem str_of_treeStretch_lt (hG : IsFiniteLoopless G) (hc : IsConn G) (hℓ : ∀ e ∈ E(G), 0 < ℓ e) {M : ℝ} (h : treeStretch G ℓ < M) :
    Str G ℓ M := by
  obtain ⟨ν, hν, -⟩ := exists_treeLaw hG hc hℓ
  obtain ⟨r, ⟨ν', hν', rfl⟩, hr⟩ := exists_lt_of_csInf_lt (s := {r : ℝ | ∃ μ, IsTreeLaw G μ ∧ r = stretch G ℓ μ}) ⟨_, ν, hν, rfl⟩ h
  exact str_of_treeLaw hG hℓ ((one_le_treeStretch hG hc hℓ).trans h.le) hν' hr.le

theorem exists_treeStretchSup (hG : IsFiniteLoopless G) (hc : IsConn G) :
    ∃ r : ℝ, 1 ≤ r ∧ treeStretchSup G = r ∧ ∀ ℓ : β → ℝ, (∀ e ∈ E(G), 0 < ℓ e) → treeStretch G ℓ ≤ r := by
  have h1 : treeStretchSup G ≤ ((57 ^ V(G).ncard : ℝ) : EReal) :=
    treeStretchSup_le hG (one_le_pow₀ (by norm_num)) fun ℓ hℓ => exists_str _ G le_rfl hG hc ℓ hℓ
  have h2 : ∀ ℓ : β → ℝ, (∀ e ∈ E(G), 0 < ℓ e) → (treeStretch G ℓ : EReal) ≤ treeStretchSup G := fun ℓ hℓ =>
    le_iSup₂_of_le ℓ hℓ le_rfl
  have h3 : (1 : EReal) ≤ treeStretchSup G :=
    le_trans (EReal.coe_le_coe_iff.2 (one_le_treeStretch hG hc (ℓ := fun _ => 1) fun _ _ => one_pos)) (h2 (fun _ => 1) fun _ _ => one_pos)
  have h4 : ((treeStretchSup G).toReal : EReal) = treeStretchSup G :=
    EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) h1) (ne_bot_of_le_ne_bot (EReal.coe_ne_bot 1) h3)
  refine ⟨(treeStretchSup G).toReal, ?_, h4.symm, fun ℓ hℓ => ?_⟩
  · rw [← EReal.coe_le_coe_iff, h4]; exact h3
  · rw [← EReal.coe_le_coe_iff, h4]; exact h2 ℓ hℓ

theorem pathDist_congr_expect {μ : Law (Graph α β)} {e : β} {x y x' y' : α} (h : G.IsLink e x y) (h' : G.IsLink e x' y') :
    (μ.E fun T => pathDist T ℓ x y) = μ.E fun T => pathDist T ℓ x' y' := by
  rcases h.eq_and_eq_or_eq_and_eq h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact congrArg μ.E (funext fun T => pathDist_comm)

/-- The least stretch `τ(G, ℓ)` is attained by a distribution on the spanning trees, for every connected graph and all positive
edge lengths, and `τ*(G)` is a real number. -/
theorem least_stretch_attained
    {α β : Type} (G : Graph α β) (hG : IsFiniteLoopless G) (hc : IsConn G) :
    (∀ ℓ : β → ℝ, (∀ e ∈ E(G), 0 < ℓ e) →
      IsLeast {r : ℝ | ∃ μ, IsTreeLaw G μ ∧ r = stretch G ℓ μ} (treeStretch G ℓ)) ∧
    ∃ r : ℝ, treeStretchSup G = r := by
  classical
  refine ⟨fun ℓ hℓ => ?_, ?_⟩
  swap
  · obtain ⟨r, -, h, -⟩ := exists_treeStretchSup hG hc
    exact ⟨r, h⟩
  have hbd : BddBelow {r : ℝ | ∃ μ, IsTreeLaw G μ ∧ r = stretch G ℓ μ} := ⟨0, by rintro r ⟨ν, hν, rfl⟩; exact stretch_nonneg hℓ hν⟩
  suffices H : ∃ μ, IsTreeLaw G μ ∧ ∀ ν, IsTreeLaw G ν → stretch G ℓ μ ≤ stretch G ℓ ν by
    obtain ⟨μ, h1, h2⟩ := H
    have h3 : treeStretch G ℓ = stretch G ℓ μ := le_antisymm (csInf_le hbd ⟨μ, h1, rfl⟩) (le_csInf ⟨_, μ, h1, rfl⟩ (by
      rintro r ⟨ν, hν, rfl⟩; exact h2 ν hν))
    exact ⟨⟨μ, h1, h3⟩, by rintro r ⟨ν, hν, rfl⟩; exact h3 ▸ h2 ν hν⟩
  -- the finitely many spanning trees and edges
  have hfin := finite_spanningTrees hG
  have : Fintype {T | IsSpanningTree T G} := hfin.fintype
  have : Fintype E(G) := hG.2.1.fintype
  choose a b hab using fun e : E(G) => Graph.exists_isLink_of_mem_edgeSet e.2
  let F : ({T | IsSpanningTree T G} → ℝ) → E(G) → ℝ := fun p e => (∑ T, p T * pathDist T.1 ℓ (a e) (b e)) / ℓ e
  -- the weights of a distribution on the spanning trees
  have hexp : ∀ ν, IsTreeLaw G ν → ∀ x y, expectedDist ν ℓ x y = ∑ T : {T | IsSpanningTree T G}, (ν T).toReal * pathDist T.1 ℓ x y := by
    intro ν hν x y
    unfold expectedDist
    rw [tsum_eq_sum (s := hfin.toFinset) fun T hT => ?_, ← Finset.sum_coe_sort]
    · exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun T => by simp) _ _ fun T => rfl
    · have : T ∉ ν.support := fun h => hT (hfin.mem_toFinset.2 (hν T h))
      rw [(PMF.apply_eq_zero_iff _ _).2 this]; simp
  let Δ : Set ({T | IsSpanningTree T G} → ℝ) := {p | (∀ T, 0 ≤ p T) ∧ ∑ T, p T = 1}
  have hΔ : IsCompact Δ := by
    refine (isCompact_Icc (a := (0 : {T | IsSpanningTree T G} → ℝ)) (b := 1)).of_isClosed_subset ?_ fun p hp => ⟨hp.1, fun T => ?_⟩
    · refine IsClosed.inter ?_ (isClosed_eq (continuous_finsetSum _ fun T _ => continuous_apply T) continuous_const)
      have : {p : {T | IsSpanningTree T G} → ℝ | ∀ T, 0 ≤ p T} = ⋂ T, {p | 0 ≤ p T} := by ext; simp
      have h2 : IsClosed (⋂ T, {p : {T | IsSpanningTree T G} → ℝ | 0 ≤ p T}) :=
        isClosed_iInter fun T => isClosed_le continuous_const (continuous_apply T)
      rw [← this] at h2; exact h2
    · exact (Finset.single_le_sum (fun T _ => hp.1 T) (Finset.mem_univ T)).trans hp.2.le
  have hsimp : ∀ ν, IsTreeLaw G ν → (fun T : {T | IsSpanningTree T G} => (ν T).toReal) ∈ Δ := by
    intro ν hν
    refine ⟨fun T => ENNReal.toReal_nonneg, ?_⟩
    rw [← ENNReal.toReal_sum fun T _ => ν.apply_ne_top _]
    have h1 := ν.tsum_coe
    rw [tsum_eq_sum (s := hfin.toFinset) fun T hT => ?_, ← Finset.sum_coe_sort] at h1
    · have h2 : ∑ T : {T | IsSpanningTree T G}, ν T = ∑ T : hfin.toFinset, ν T :=
        Fintype.sum_equiv (Equiv.subtypeEquivRight fun T => by simp) _ _ fun T => rfl
      rw [h2, h1, ENNReal.toReal_one]
    · have : T ∉ ν.support := fun h => hT (hfin.mem_toFinset.2 (hν T h))
      exact (PMF.apply_eq_zero_iff _ _).2 this
  obtain ⟨ν₀, hν₀, -⟩ := exists_treeLaw hG hc hℓ
  by_cases hE : E(G) = ∅
  · exact ⟨ν₀, hν₀, fun ν _ => by unfold stretch; rw [ite_eq_left hE, ite_eq_left hE]⟩
  have : Nonempty E(G) := (Set.nonempty_iff_ne_empty.2 hE).to_subtype
  have hcont : Continuous fun p => Finset.univ.sup' Finset.univ_nonempty (F p) := by
    refine Continuous.finset_sup'_apply _ fun e _ => ?_
    exact (continuous_finsetSum _ fun T _ => (continuous_apply T).mul continuous_const).div_const _
  obtain ⟨p, hp, hmin⟩ := hΔ.exists_isMinOn ⟨_, hsimp ν₀ hν₀⟩ hcont.continuousOn
  let μ : Law (Graph α β) := { Ω := {T | IsSpanningTree T G}, w := p, val := fun T => T.1, nonneg := hp.1, sum_one := hp.2 }
  have hμ : μ.All fun T => IsSpanningTree T G := fun T => T.2
  refine ⟨μ.toPMF, Law.toPMF_support hμ, fun ν hν => ?_⟩
  rw [stretch_le_iff hG hℓ (one_le_stretch hG hℓ hν)]
  intro e x y he
  rw [expectedDist_toPMF, pathDist_congr_expect he (hab ⟨e, he.edge_mem⟩), ← div_le_iff₀ (hℓ e he.edge_mem)]
  have h1 : F p ⟨e, he.edge_mem⟩ ≤ Finset.univ.sup' Finset.univ_nonempty (F p) := Finset.le_sup' (F p) (Finset.mem_univ _)
  refine h1.trans ((hmin (hsimp ν hν)).trans (Finset.sup'_le _ _ fun f _ => ?_))
  have h2 := le_stretch (ℓ := ℓ) hG ν (hab f)
  rw [hexp ν hν] at h2
  exact h2

end SpanningTreesIsometricSubgraphsNetwork
