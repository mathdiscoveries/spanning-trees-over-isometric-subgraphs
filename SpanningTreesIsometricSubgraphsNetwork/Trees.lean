/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpanningTreesIsometricSubgraphsNetwork.Walks
public import SpanningTreesIsometricSubgraphsNetwork.Law
public import Mathlib.Data.Set.Card

/-!
# Spanning trees

A connected finite graph has a rooting: every vertex other than the root points to a vertex that is closer to the root.
Conversely, pointers with a decreasing rank turn a tree on a part of the vertices into a spanning tree. `Str G ℓ M` says
that some random spanning tree has expected distance at most `M ℓ_e` between the ends of every edge `e`; it is
compared with the definitions `stretch`, `treeStretch` and `treeStretchSup` at the end of the file.
-/

@[expose] public section

open scoped Graph

noncomputable section

namespace SpanningTreesIsometricSubgraphsNetwork

variable {α β : Type} {G H T : Graph α β} {ℓ : β → ℝ}

theorem IsFiniteLoopless.mono (h : IsFiniteLoopless G) (hle : H ≤ G) : IsFiniteLoopless H :=
  ⟨h.1.subset hle.vertexSet_mono, h.2.1.subset hle.edgeSet_mono, have := h.2.2; Graph.Loopless.anti hle⟩

theorem IsFiniteLoopless.ne (h : IsFiniteLoopless G) {e : β} {x y : α} (hl : G.IsLink e x y) : x ≠ y := by
  have := h.2.2; exact hl.ne

/-- A rooting of a connected graph at `ρ`: pointers along edges to vertices of smaller depth. -/
theorem exists_rooting [Nonempty β] (h : IsConn G) {ρ : α} (hρ : ρ ∈ V(G)) :
    ∃ (dep : α → ℕ) (par : α → α) (pe : α → β),
      ∀ v ∈ V(G), v ≠ ρ → G.IsLink (pe v) v (par v) ∧ dep (par v) < dep v := by
  classical
  let dep : α → ℕ := fun v => sInf {n | ∃ p, IsWalk G v p ρ ∧ p.length = n}
  have key : ∀ v, ∃ a : β × α, v ∈ V(G) → v ≠ ρ → G.IsLink a.1 v a.2 ∧ dep a.2 < dep v := by
    intro v
    by_cases hv : v ∈ V(G) ∧ v ≠ ρ
    · obtain ⟨p, hp⟩ := h.reach hv.1 hρ
      obtain ⟨q, hq, hn⟩ : dep v ∈ {n | ∃ p, IsWalk G v p ρ ∧ p.length = n} := Nat.sInf_mem ⟨_, p, hp, rfl⟩
      cases q with
      | nil => exact absurd hq.2 hv.2
      | cons a q =>
        refine ⟨a, fun _ _ => ⟨hq.1, ?_⟩⟩
        have : dep a.2 ≤ q.length := Nat.sInf_le ⟨q, hq.2, rfl⟩
        rw [← hn, List.length_cons]; omega
    · exact ⟨(Classical.arbitrary β, v), fun h1 h2 => absurd ⟨h1, h2⟩ hv⟩
  choose a ha using key
  exact ⟨dep, fun v => (a v).2, fun v => (a v).1, ha⟩

/-- Different vertices use different pointer edges, because the rank decreases along pointers. -/
theorem pointer_injOn {S : Set α} {nx : α → β} {nv : α → α} {γ : Type} [Preorder γ] {t : α → γ}
    (h : ∀ v ∈ S, G.IsLink (nx v) v (nv v)) (ht : ∀ v ∈ S, nv v ∈ S → t (nv v) < t v) : Set.InjOn nx S := by
  intro u hu v hv huv
  by_contra hne
  have h1 := h u hu
  have h2 := h v hv
  rw [huv] at h1
  rcases h1.eq_and_eq_or_eq_and_eq h2 with ⟨h3, -⟩ | ⟨h3, h4⟩
  · exact hne h3
  · have h5 := ht v hv (h3 ▸ hu)
    have h6 := ht u hu (h4 ▸ hv)
    rw [← h3] at h5; rw [h4] at h6
    exact lt_asymm h5 h6

/-- A connected graph with `n` vertices has at least `n - 1` edges. -/
theorem IsConn.card_le (h : IsConn G) (hG : IsFiniteLoopless G) : V(G).ncard ≤ E(G).ncard + 1 := by
  obtain ⟨ρ, hρ⟩ := h.1
  by_cases hβ : Nonempty β
  · obtain ⟨dep, par, pe, hr⟩ := exists_rooting h hρ
    have h1 : Set.InjOn pe (V(G) \ {ρ}) :=
      pointer_injOn (G := G) (nv := par) (t := dep) (fun v hv => (hr v hv.1 hv.2).1) fun v hv _ => (hr v hv.1 hv.2).2
    have h2 : pe '' (V(G) \ {ρ}) ⊆ E(G) := by
      rintro _ ⟨v, hv, rfl⟩; exact (hr v hv.1 hv.2).1.edge_mem
    have h3 := Set.ncard_le_ncard h2 hG.2.1
    rw [h1.ncard_image] at h3
    have h4 := Set.ncard_sdiff_singleton_add_one hρ hG.1
    omega
  · have : V(G) ⊆ {ρ} := fun v hv => by
      obtain ⟨p, hp⟩ := h.reach hv hρ
      cases p with
      | nil => exact hp.2
      | cons a p => exact absurd ⟨a.1⟩ hβ
    have := Set.ncard_le_ncard this
    simp at this; omega

/-- In a rooted tree every edge is a pointer edge. -/
theorem pointer_surj {ρ : α} (hG : IsFiniteLoopless G) (hc : E(G).ncard + 1 = V(G).ncard) (hρ : ρ ∈ V(G))
    {dep : α → ℕ} {par : α → α} {pe : α → β}
    (hr : ∀ v ∈ V(G), v ≠ ρ → G.IsLink (pe v) v (par v) ∧ dep (par v) < dep v) :
    ∀ e ∈ E(G), ∃ v ∈ V(G), v ≠ ρ ∧ pe v = e := by
  have h1 : Set.InjOn pe (V(G) \ {ρ}) :=
    pointer_injOn (G := G) (nv := par) (t := dep) (fun v hv => (hr v hv.1 hv.2).1) fun v hv _ => (hr v hv.1 hv.2).2
  have h2 : pe '' (V(G) \ {ρ}) ⊆ E(G) := by
    rintro _ ⟨v, hv, rfl⟩; exact (hr v hv.1 hv.2).1.edge_mem
  have h4 := Set.ncard_sdiff_singleton_add_one hρ hG.1
  have h3 : pe '' (V(G) \ {ρ}) = E(G) := Set.eq_of_subset_of_ncard_le h2 (by
    rw [h1.ncard_image]; omega) hG.2.1
  intro e he
  rw [← h3] at he
  obtain ⟨v, hv, rfl⟩ := he
  exact ⟨v, hv.1, hv.2, rfl⟩

theorem isSpanningTree_restrict_iff {F : Set β} :
    IsSpanningTree (G.restrict F) G ↔ IsConn (G.restrict F) ∧ (E(G) ∩ F).ncard + 1 = V(G).ncard := by
  constructor
  · rintro ⟨-, -, h1, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨Graph.restrict_le, rfl, h1, h2⟩

theorem IsSpanningTree.eq_restrict (h : IsSpanningTree T G) : T = G.restrict E(T) := by
  refine (Graph.Compatible.of_le_le h.1 Graph.restrict_le).ext h.2.1 ?_
  rw [Graph.edgeSet_restrict]
  exact (Set.inter_eq_right.2 h.1.edgeSet_mono).symm

/-- Pointers with a decreasing rank extend a tree `T₀` on a part of the vertices to a spanning tree. -/
theorem isSpanningTree_of_pointers (hG : IsFiniteLoopless G) {T₀ : Graph α β} {Y : Set α} (h₀ : T₀ ≤ G) (hc : IsConn T₀)
    (hn : E(T₀).ncard + 1 = V(T₀).ncard) (hV : V(G) = V(T₀) ∪ Y) (hd : Disjoint V(T₀) Y) {nx : α → β} {nv : α → α}
    {t : α → ℝ} (hl : ∀ v ∈ Y, G.IsLink (nx v) v (nv v)) (ht : ∀ v ∈ Y, nv v ∈ Y → t (nv v) < t v) :
    IsSpanningTree (G.restrict (E(T₀) ∪ nx '' Y)) G := by
  have hYf : Y.Finite := hG.1.subset (by rw [hV]; exact Set.subset_union_right)
  rw [isSpanningTree_restrict_iff]
  have hsub : E(T₀) ∪ nx '' Y ⊆ E(G) := by
    rintro e (he | ⟨v, hv, rfl⟩)
    · exact h₀.edgeSet_mono he
    · exact (hl v hv).edge_mem
  have hT₀ : T₀ ≤ G.restrict (E(T₀) ∪ nx '' Y) :=
    ⟨h₀.vertexSet_mono, fun e x y h => ⟨Or.inl h.edge_mem, h.mono h₀⟩⟩
  constructor
  · obtain ⟨c, hc0⟩ := hc.1
    refine isConn_of_center c (h₀.vertexSet_mono hc0) ?_
    have hY : ∀ (n : ℕ) (v : α), v ∈ Y → {u ∈ Y | t u < t v}.ncard = n → Reach (G.restrict (E(T₀) ∪ nx '' Y)) v c := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro v hv hvn
        have h1 : (G.restrict (E(T₀) ∪ nx '' Y)).IsLink (nx v) v (nv v) := ⟨Or.inr ⟨v, hv, rfl⟩, hl v hv⟩
        refine (Reach.of_link h1).trans ?_
        have h2 : nv v ∈ V(T₀) ∪ Y := hV ▸ (hl v hv).right_mem
        rcases h2 with h2 | h2
        · exact (hc.reach h2 hc0).mono hT₀
        · refine ih _ ?_ (nv v) h2 rfl
          rw [← hvn]
          refine Set.ncard_lt_ncard ⟨fun u hu => ⟨hu.1, hu.2.trans (ht v hv h2)⟩, fun hs => ?_⟩ (hYf.subset fun u hu => hu.1)
          exact lt_irrefl _ (hs ⟨h2, ht v hv h2⟩).2
    intro x hx
    have hx' : x ∈ V(T₀) ∪ Y := hV ▸ hx
    rcases hx' with hx | hx
    · exact (hc.reach hx hc0).mono hT₀
    · exact hY _ x hx rfl
  · rw [Set.inter_eq_right.2 hsub, Set.ncard_union_eq ?_ (hG.2.1.subset h₀.edgeSet_mono) (hYf.image _),
      (pointer_injOn hl ht).ncard_image, hV, Set.ncard_union_eq hd (hG.1.subset h₀.vertexSet_mono) hYf]
    · omega
    · rw [Set.disjoint_left]
      rintro _ he ⟨v, hv, rfl⟩
      obtain ⟨a, b, hab⟩ := Graph.exists_isLink_of_mem_edgeSet he
      rcases (hl v hv).left_eq_or_eq (hab.mono h₀) with h1 | h1
      · exact Set.disjoint_left.1 hd (h1 ▸ hab.left_mem) hv
      · exact Set.disjoint_left.1 hd (h1 ▸ hab.right_mem) hv

/-! ### Random spanning trees with bounded expected stretch -/

/-- Some random spanning tree of `G`, given by its random edge set, has expected distance at most `M ℓ_e` between the ends
of every edge `e`. -/
def Str (G : Graph α β) (ℓ : β → ℝ) (M : ℝ) : Prop :=
  ∃ μ : Law (Set β), μ.All (fun F => IsSpanningTree (G.restrict F) G) ∧
    ∀ e x y, G.IsLink e x y → μ.E (fun F => pathDist (G.restrict F) ℓ x y) ≤ M * ℓ e

theorem Str.mono {M M' : ℝ} (h : Str G ℓ M) (hℓ : ∀ e ∈ E(G), 0 < ℓ e) (hM : M ≤ M') : Str G ℓ M' := by
  obtain ⟨μ, h1, h2⟩ := h
  exact ⟨μ, h1, fun e x y he => (h2 e x y he).trans (mul_le_mul_of_nonneg_right hM (hℓ e he.edge_mem).le)⟩

theorem finite_spanningTrees (hG : IsFiniteLoopless G) : {T | IsSpanningTree T G}.Finite := by
  refine ((hG.2.1.finite_subsets).image fun F => G.restrict F).subset ?_
  intro T hT
  exact ⟨E(T), hT.1.edgeSet_mono, hT.eq_restrict.symm⟩

theorem exists_law (hG : IsFiniteLoopless G) {ν : PMF (Graph α β)} (hν : IsTreeLaw G ν) :
    ∃ μ : Law (Graph α β), μ.toPMF = ν ∧ μ.All fun T => IsSpanningTree T G := by
  obtain ⟨μ, h1, h2⟩ := Law.exists_toPMF ν ((finite_spanningTrees hG).subset hν)
  exact ⟨μ, h1, fun ω => hν _ (h2 ω)⟩

theorem expectedDist_toPMF (μ : Law (Graph α β)) (x y : α) :
    expectedDist μ.toPMF ℓ x y = μ.E fun T => pathDist T ℓ x y := μ.tsum_toPMF _

theorem stretch_le_iff (hG : IsFiniteLoopless G) (hℓ : ∀ e ∈ E(G), 0 < ℓ e) {ν : PMF (Graph α β)} {M : ℝ} (hM : 1 ≤ M) :
    stretch G ℓ ν ≤ M ↔ ∀ e x y, G.IsLink e x y → expectedDist ν ℓ x y ≤ M * ℓ e := by
  unfold stretch
  split_ifs with hE
  · refine ⟨fun _ e x y h => ?_, fun _ => hM⟩
    have := h.edge_mem; rw [hE] at this; exact this.elim
  · constructor
    · intro h e x y he
      rw [← div_le_iff₀ (hℓ e he.edge_mem)]
      refine le_trans (le_csSup ?_ (show expectedDist ν ℓ x y / ℓ e ∈ {r : ℝ | ∃ e x y, G.IsLink e x y ∧ r = expectedDist ν ℓ x y / ℓ e} from
        ⟨e, x, y, he, rfl⟩)) h
      refine (((hG.2.1.prod (hG.1.prod hG.1)).image fun a : β × α × α => expectedDist ν ℓ a.2.1 a.2.2 / ℓ a.1).subset ?_).bddAbove
      rintro r ⟨e, x, y, h, rfl⟩
      exact ⟨(e, x, y), ⟨h.edge_mem, h.left_mem, h.right_mem⟩, rfl⟩
    · intro h
      obtain ⟨e, he⟩ := Set.nonempty_iff_ne_empty.2 hE
      obtain ⟨x, y, hxy⟩ := Graph.exists_isLink_of_mem_edgeSet he
      refine csSup_le ⟨_, e, x, y, hxy, rfl⟩ ?_
      rintro r ⟨e, x, y, h', rfl⟩
      rw [div_le_iff₀ (hℓ e h'.edge_mem)]
      exact h e x y h'

theorem str_of_treeLaw (hG : IsFiniteLoopless G) (hℓ : ∀ e ∈ E(G), 0 < ℓ e) {ν : PMF (Graph α β)} {M : ℝ} (hM : 1 ≤ M)
    (hν : IsTreeLaw G ν) (hs : stretch G ℓ ν ≤ M) : Str G ℓ M := by
  obtain ⟨μ, rfl, h2⟩ := exists_law hG hν
  rw [stretch_le_iff hG hℓ hM] at hs
  refine ⟨μ.map fun T => E(T), h2.map fun T hT => hT.eq_restrict ▸ hT, fun e x y he => ?_⟩
  refine le_trans (le_of_eq ?_) (hs e x y he)
  rw [expectedDist_toPMF, Law.E_map]
  exact Law.E_congr h2 fun T hT => by rw [← hT.eq_restrict]

theorem treeLaw_of_str (hG : IsFiniteLoopless G) (hℓ : ∀ e ∈ E(G), 0 < ℓ e) {M : ℝ} (hM : 1 ≤ M) (h : Str G ℓ M) :
    ∃ ν, IsTreeLaw G ν ∧ stretch G ℓ ν ≤ M := by
  obtain ⟨μ, h1, h2⟩ := h
  refine ⟨(μ.map fun F => G.restrict F).toPMF, Law.toPMF_support (h1.map fun _ h => h), ?_⟩
  rw [stretch_le_iff hG hℓ hM]
  intro e x y he
  rw [expectedDist_toPMF]
  exact h2 e x y he

theorem stretch_nonneg (hℓ : ∀ e ∈ E(G), 0 < ℓ e) {ν : PMF (Graph α β)} (hν : IsTreeLaw G ν) : 0 ≤ stretch G ℓ ν := by
  unfold stretch
  split_ifs with hE
  · exact zero_le_one
  · refine Real.sSup_nonneg ?_
    rintro r ⟨e, x, y, he, rfl⟩
    refine div_nonneg (tsum_nonneg fun T => ?_) (hℓ e he.edge_mem).le
    by_cases hT : T ∈ ν.support
    · exact mul_nonneg ENNReal.toReal_nonneg (pathDist_nonneg fun e he => hℓ e ((hν T hT).1.edgeSet_mono he))
    · rw [(PMF.apply_eq_zero_iff _ _).2 hT]; simp

theorem treeStretch_le_of_str (hG : IsFiniteLoopless G) (hℓ : ∀ e ∈ E(G), 0 < ℓ e) {M : ℝ} (hM : 1 ≤ M) (h : Str G ℓ M) :
    treeStretch G ℓ ≤ M := by
  obtain ⟨ν, h1, h2⟩ := treeLaw_of_str hG hℓ hM h
  refine (csInf_le ⟨0, ?_⟩ (show stretch G ℓ ν ∈ {r : ℝ | ∃ μ, IsTreeLaw G μ ∧ r = stretch G ℓ μ} from ⟨ν, h1, rfl⟩)).trans h2
  rintro r ⟨ν, hν, rfl⟩
  exact stretch_nonneg hℓ hν

theorem treeStretchSup_le (hG : IsFiniteLoopless G) {M : ℝ} (hM : 1 ≤ M)
    (h : ∀ ℓ : β → ℝ, (∀ e ∈ E(G), 0 < ℓ e) → Str G ℓ M) : treeStretchSup G ≤ (M : EReal) :=
  iSup₂_le fun ℓ hℓ => EReal.coe_le_coe_iff.2 (treeStretch_le_of_str hG hℓ hM (h ℓ hℓ))

end SpanningTreesIsometricSubgraphsNetwork
