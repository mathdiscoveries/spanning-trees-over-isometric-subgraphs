/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import SpanningTreesIsometricSubgraphsNetwork.PartOne

/-!
# Blocks

A finite loopless graph with an edge that is not nonseparable splits into two smaller graphs with at most one common vertex
(`exists_split`). A nonseparable subgraph lies on one side of such a split, so the blocks of a side are blocks of the
whole graph. This gives inductions over the blocks without the block tree. The first one is `str_of_blocks`, for a
finite connected loopless graph with positive edge lengths: if every block has a random spanning tree of stretch at most `M`, where
`M ≥ 1`, then so has the whole graph.
-/

@[expose] public section

open scoped Graph

noncomputable section

namespace SpanningTreesIsometricSubgraphsNetwork

variable {α β : Type} {G G₁ G₂ H K : Graph α β} {ℓ : β → ℝ} {c x y : α}

theorem deleteVerts_link {S : Set α} {e : β} :
    (G.deleteVerts S).IsLink e x y ↔ G.IsLink e x y ∧ x ∉ S ∧ y ∉ S := (Graph.deleteVerts_isLink _ _)

theorem mem_deleteVerts {S : Set α} : x ∈ V(G.deleteVerts S) ↔ x ∈ V(G) ∧ x ∉ S := by
  rw [Graph.vertexSet_deleteVerts]; rfl

theorem deleteVerts_mono {S : Set α} (h : H ≤ G) : H.deleteVerts S ≤ G.deleteVerts S := by
  refine ⟨fun x hx => ?_, fun e x y hl => ?_⟩
  · rw [mem_deleteVerts] at *; exact ⟨h.vertexSet_mono hx.1, hx.2⟩
  · rw [deleteVerts_link] at *; exact ⟨hl.1.mono h, hl.2⟩

theorem deleteVerts_anti {S S' : Set α} (h : S ⊆ S') : G.deleteVerts S' ≤ G.deleteVerts S := by
  refine ⟨fun x hx => ?_, fun e x y hl => ?_⟩
  · rw [mem_deleteVerts] at *; exact ⟨hx.1, fun h' => hx.2 (h h')⟩
  · rw [deleteVerts_link] at *; exact ⟨hl.1, fun h' => hl.2.1 (h h'), fun h' => hl.2.2 (h h')⟩

theorem induce_link {S : Set α} {e : β} : (G.induce S).IsLink e x y ↔ G.IsLink e x y ∧ x ∈ S ∧ y ∈ S := Iff.rfl

theorem induce_le_of {S : Set α} (h : S ⊆ V(G)) : G.induce S ≤ G := ⟨h, fun _ _ _ hl => hl.1⟩

theorem induce_mono {S S' : Set α} (h : S ⊆ S') : G.induce S ≤ G.induce S' :=
  ⟨h, fun _ _ _ hl => ⟨hl.1, h hl.2.1, h hl.2.2⟩⟩

theorem exists_link_of_conn (h : IsConn G) (hx : x ∈ V(G)) (hy : y ∈ V(G)) (hxy : x ≠ y) : ∃ e z, G.IsLink e x z := by
  obtain ⟨e, a, b, hl, ha, -⟩ := h.exists_exit (W := {x}) hx rfl hy (Ne.symm hxy)
  rw [Set.mem_singleton_iff] at ha
  exact ⟨e, b, ha ▸ hl⟩

theorem IsNonseparable.conn (h : IsNonseparable G) : IsConn G := h.1

/-- Every vertex of a nonseparable graph has an edge. -/
theorem IsNonseparable.exists_link (h : IsNonseparable G) (hx : x ∈ V(G)) :
    ∃ e y, G.IsLink e x y := by
  obtain ⟨e, he⟩ := h.2.1
  obtain ⟨a, b, hab⟩ := Graph.exists_isLink_of_mem_edgeSet he
  by_cases hxa : x = a
  · exact ⟨e, b, hxa ▸ hab⟩
  · exact exists_link_of_conn h.1 hx hab.left_mem hxa

theorem IsNonseparable.of_le (h : IsNonseparable H) (hle : H ≤ G) (hV : V(G) = V(H)) : IsNonseparable G := by
  refine ⟨h.1.mono hle hV.le, h.2.1.mono hle.edgeSet_mono, fun v hv => ?_⟩
  refine (h.2.2 v (hV ▸ hv)).mono (deleteVerts_mono hle) fun x hx => ?_
  rw [mem_deleteVerts] at *; exact ⟨hV ▸ hx.1, hx.2⟩

/-! ### Splits -/

/-- `G` is the union of the smaller subgraphs `G₁` and `G₂`, which have no common vertex except possibly `c`. -/
structure Split (G G₁ G₂ : Graph α β) (c : α) : Prop where
  le₁ : G₁ ≤ G
  le₂ : G₂ ≤ G
  cover : ∀ e x y, G.IsLink e x y → G₁.IsLink e x y ∨ G₂.IsLink e x y
  verts : ∀ x ∈ V(G), x ∈ V(G₁) ∨ x ∈ V(G₂)
  inter : ∀ x ∈ V(G₁), x ∈ V(G₂) → x = c
  lt₁ : V(G₁).ncard < V(G).ncard
  lt₂ : V(G₂).ncard < V(G).ncard

theorem Split.symm (h : Split G G₁ G₂ c) : Split G G₂ G₁ c :=
  ⟨h.le₂, h.le₁, fun e x y hl => (h.cover e x y hl).symm, fun x hx => (h.verts x hx).symm, fun x h1 h2 => h.inter x h2 h1,
    h.lt₂, h.lt₁⟩

/-- A union along a set `W` that is closed under adjacency outside `c`. -/
theorem split_of_closed (hG : IsFiniteLoopless G) {W : Set α} (hWG : W ⊆ V(G))
    (hW : ∀ e a b, G.IsLink e a b → a ∈ W → b ≠ c → b ∈ W) (hx : x ∈ W) (hy : y ∈ V(G)) (hyW : y ∉ W) (hyc : y ≠ c) :
    Split G (G.induce (W ∪ ({c} ∩ V(G)))) (G.induce (V(G) \ W)) c := by
  have h1 : W ∪ ({c} ∩ V(G)) ⊆ V(G) := Set.union_subset hWG Set.inter_subset_right
  refine ⟨induce_le_of h1, induce_le_of Set.sdiff_subset, fun e a b hl => ?_, fun a ha => ?_, ?_, ?_, ?_⟩
  · simp only [induce_link, Set.mem_union, Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_sdiff]
    have h2 := hW e a b hl
    have h3 := hW e b a hl.symm
    have := hl.left_mem
    have := hl.right_mem
    by_cases ha : a ∈ W
    · by_cases hb : b = c <;> tauto
    · by_cases hb : b ∈ W
      · by_cases hac : a = c <;> tauto
      · tauto
  · by_cases h : a ∈ W
    · exact Or.inl (Or.inl h)
    · exact Or.inr ⟨ha, h⟩
  · rintro a (ha | ha) hb
    · exact absurd ha hb.2
    · exact ha.1
  · refine Set.ncard_lt_ncard ⟨h1, fun h => ?_⟩ hG.1
    rcases h hy with h | h
    · exact hyW h
    · exact hyc h.1
  · exact Set.ncard_lt_ncard ⟨Set.sdiff_subset, fun h => (h (hWG hx)).2 hx⟩ hG.1

/-- In a connected graph every vertex of a set `W` whose links leave `W` only to `c` reaches `c` inside `W` and `c`. -/
theorem reach_cut (hc : IsConn G) (hcG : c ∈ V(G)) {W : Set α} (hW : ∀ e a b, G.IsLink e a b → a ∈ W → b ≠ c → b ∈ W)
    (hx : x ∈ W) (hxG : x ∈ V(G)) : Reach (G.induce (W ∪ {c})) x c := by
  by_contra h
  refine h ((hc.reach hxG hcG).closed (W := {u | Reach (G.induce (W ∪ {c})) x u}) (fun e a b hl ha => ?_) (.refl (Or.inl hx)))
  have h1 : a ∈ W := by
    rcases Reach.right_mem ha with h1 | h1
    · exact h1
    · rw [Set.mem_singleton_iff] at h1; exact absurd (h1 ▸ ha) h
  refine Reach.trans ha (.of_link (e := e) ⟨hl, Or.inl h1, ?_⟩)
  by_cases hb : b = c
  · exact Or.inr hb
  · exact Or.inl (hW e a b hl h1 hb)

/-- A graph with an edge that is not nonseparable has a split; for a connected graph both sides are connected and share the
vertex `c`. -/
theorem exists_split (hG : IsFiniteLoopless G) (hE : E(G).Nonempty) (h : ¬ IsNonseparable G) :
    ∃ G₁ G₂ c, Split G G₁ G₂ c ∧ (IsConn G → c ∈ V(G₁) ∧ c ∈ V(G₂) ∧ IsConn G₁ ∧ IsConn G₂) := by
  obtain ⟨e, he⟩ := hE
  obtain ⟨a, b, hab⟩ := Graph.exists_isLink_of_mem_edgeSet he
  by_cases hc : IsConn G
  · -- a cut vertex
    have h1 : ∃ v ∈ V(G), ¬ IsConn (G.deleteVerts {v}) := by
      by_contra h1; push Not at h1; exact h ⟨hc, ⟨e, he⟩, h1⟩
    obtain ⟨v, hv, h2⟩ := h1
    obtain ⟨x, hx⟩ : ∃ x, x ∈ V(G.deleteVerts {v}) := by
      by_cases hav : a = v
      · exact ⟨b, mem_deleteVerts.2 ⟨hab.right_mem, fun h => hG.ne hab (hav.trans h.symm)⟩⟩
      · exact ⟨a, mem_deleteVerts.2 ⟨hab.left_mem, hav⟩⟩
    have h3 : ∃ y ∈ V(G.deleteVerts {v}), ¬ Reach (G.deleteVerts {v}) y x := by
      by_contra h3; push Not at h3; exact h2 (isConn_of_center x hx h3)
    obtain ⟨y, hy, hyx⟩ := h3
    have hW : ∀ e a b, G.IsLink e a b → a ∈ {u | Reach (G.deleteVerts {v}) x u} → b ≠ v →
        b ∈ {u | Reach (G.deleteVerts {v}) x u} := fun e a b hl ha hb =>
      Reach.trans ha (.of_link (deleteVerts_link.2 ⟨hl, (mem_deleteVerts.1 (Reach.right_mem ha)).2, hb⟩))
    have hWG : {u | Reach (G.deleteVerts {v}) x u} ⊆ V(G) := fun u hu => (mem_deleteVerts.1 (Reach.right_mem hu)).1
    have hvW : v ∉ {u | Reach (G.deleteVerts {v}) x u} := fun hu => (mem_deleteVerts.1 (Reach.right_mem hu)).2 rfl
    refine ⟨_, _, v, split_of_closed hG hWG hW (.refl hx) (mem_deleteVerts.1 hy).1 (fun h => hyx (Reach.symm h))
      (mem_deleteVerts.1 hy).2, fun _ => ⟨Or.inr ⟨rfl, hv⟩, ⟨hv, hvW⟩, ?_, ?_⟩⟩
    · refine isConn_of_center v (Or.inr ⟨rfl, hv⟩) fun u hu => ?_
      rcases hu with hu | hu
      · exact (reach_cut hc hv hW hu (hWG hu)).mono (induce_mono fun w hw => hw.imp id fun h => ⟨h, h ▸ hv⟩)
      · exact hu.1 ▸ .refl (Or.inr ⟨rfl, hu.1 ▸ hv⟩)
    · refine isConn_of_center v ⟨hv, hvW⟩ fun u hu => ?_
      by_cases huv : u = v
      · rw [huv]; exact .refl ⟨hv, hvW⟩
      · refine (reach_cut (W := {w | w ∈ V(G) ∧ w ∉ {u | Reach (G.deleteVerts {v}) x u} ∧ w ≠ v}) hc hv ?_ ⟨hu.1, hu.2, huv⟩ hu.1).mono
          (induce_mono fun w hw => ?_)
        · rintro e a b hl ⟨-, h4, h5⟩ hb
          exact ⟨hl.right_mem, fun h6 => h4 (hW e b a hl.symm h6 h5), hb⟩
        · rcases hw with hw | hw
          · exact ⟨hw.1, hw.2.1⟩
          · rw [Set.mem_singleton_iff] at hw; rw [hw]; exact ⟨hv, hvW⟩
  · have h3 : ∃ y ∈ V(G), ¬ Reach G y a := by
      by_contra h3; push Not at h3; exact hc (isConn_of_center a hab.left_mem h3)
    obtain ⟨y, hy, hya⟩ := h3
    exact ⟨_, _, a, split_of_closed hG (W := {u | Reach G a u}) (fun _ h => Reach.right_mem h)
      (fun e a b hl ha _ => Reach.trans ha (.of_link hl)) (.refl hab.left_mem) hy (fun h => hya (Reach.symm h))
      (fun h => hya (by rw [h]; exact .refl hab.left_mem)), fun h => absurd h hc⟩

/-- A nonseparable subgraph lies on one side of a split. -/
theorem Split.side (hG : IsFiniteLoopless G) (h : Split G G₁ G₂ c) (hK : IsNonseparable K) (hKG : K ≤ G) : K ≤ G₁ ∨ K ≤ G₂ := by
  -- it is enough to have the vertices on one side
  have key : ∀ G₁ G₂, Split G G₁ G₂ c → V(K) ⊆ V(G₁) → K ≤ G₁ := fun G₁ G₂ h hV => ⟨hV, fun e x y hl => by
    rcases h.cover e x y (hl.mono hKG) with h1 | h1
    · exact h1
    · exact absurd ((h.inter x (hV hl.left_mem) h1.left_mem).trans (h.inter y (hV hl.right_mem) h1.right_mem).symm)
        (hG.ne (hl.mono hKG))⟩
  by_cases h1 : V(K) ⊆ V(G₁)
  · exact Or.inl (key _ _ h h1)
  by_cases h2 : V(K) ⊆ V(G₂)
  · exact Or.inr (key _ _ h.symm h2)
  exfalso
  obtain ⟨x, hx, hx1⟩ := Set.not_subset.1 h1
  obtain ⟨y, hy, hy2⟩ := Set.not_subset.1 h2
  have hx2 := (h.verts x (hKG.vertexSet_mono hx)).resolve_left hx1
  have hy1 := (h.verts y (hKG.vertexSet_mono hy)).resolve_right hy2
  have hex : ∀ K', K' ≤ K → IsConn K' → x ∈ V(K') → y ∈ V(K') → c ∈ V(K') := by
    intro K' hK' hc hx' hy'
    obtain ⟨e, a, b, hl, ha, hb⟩ := hc.exists_exit (W := V(G₁)) hy' hy1 hx' hx1
    have h3 := (h.cover e a b ((hl.mono hK').mono hKG)).resolve_left fun h3 => hb h3.right_mem
    exact h.inter a ha h3.left_mem ▸ hl.left_mem
  have hcK := hex K le_rfl hK.1 hx hy
  have hdel := hK.2.2 c hcK
  have h3 := hex _ Graph.deleteVerts_le hdel
    (mem_deleteVerts.2 ⟨hx, fun h' => ?_⟩) (mem_deleteVerts.2 ⟨hy, fun h' => ?_⟩)
  · exact (mem_deleteVerts.1 h3).2 rfl
  · -- `c` is on both sides or the exit of `K` was not there
    rw [Set.mem_singleton_iff] at h'
    obtain ⟨e, a, b, hl, ha, hb⟩ := hK.1.exists_exit (W := V(G₁)) hy hy1 hx hx1
    have h4 := (h.cover e a b (hl.mono hKG)).resolve_left fun h3 => hb h3.right_mem
    exact hx1 (h' ▸ h.inter a ha h4.left_mem ▸ ha)
  · rw [Set.mem_singleton_iff] at h'
    obtain ⟨e, a, b, hl, ha, hb⟩ := hK.1.exists_exit (W := V(G₁)) hy hy1 hx hx1
    have h4 := (h.cover e a b (hl.mono hKG)).resolve_left fun h3 => hb h3.right_mem
    exact hy2 (h' ▸ h.inter a ha h4.left_mem ▸ h4.left_mem)

/-! ### Blocks -/

theorem IsBlock.le (h : IsBlock K G) : K ≤ G := h.prop.1

theorem IsBlock.nonsep (h : IsBlock K G) : IsNonseparable K := h.prop.2

theorem isBlock_self (h : IsNonseparable G) : IsBlock G G := ⟨⟨le_rfl, h⟩, fun _ hK _ => hK.1⟩

theorem IsBlock.eq_self (h : IsNonseparable G) (hK : IsBlock K G) : K = G :=
  le_antisymm hK.le (hK.le_of_ge ⟨le_rfl, h⟩ hK.le)

/-- A block of one side is a block of the whole graph. -/
theorem Split.isBlock (hG : IsFiniteLoopless G) (h : Split G G₁ G₂ c) (hK : IsBlock K G₁) : IsBlock K G := by
  refine ⟨⟨hK.le.trans h.le₁, hK.nonsep⟩, fun K' hK' hle => ?_⟩
  rcases h.side hG hK'.2 hK'.1 with h1 | h1
  · exact hK.le_of_ge ⟨h1, hK'.2⟩ hle
  · exfalso
    obtain ⟨e, he⟩ := hK.nonsep.2.1
    obtain ⟨a, b, hab⟩ := Graph.exists_isLink_of_mem_edgeSet he
    have h2 := hab.mono hK.le
    have h3 := (hab.mono hle).mono h1
    exact hG.ne (hab.mono (hK.le.trans h.le₁))
      ((h.inter a h2.left_mem h3.left_mem).trans (h.inter b h2.right_mem h3.right_mem).symm)

/-- Every nonseparable subgraph lies in a block. -/
theorem exists_block (hG : IsFiniteLoopless G) (hK : IsNonseparable K) (hKG : K ≤ G) : ∃ B, IsBlock B G ∧ K ≤ B := by
  induction hn : V(G).ncard using Nat.strong_induction_on generalizing G with
  | _ n ih =>
    by_cases h : IsNonseparable G
    · exact ⟨G, isBlock_self h, hKG⟩
    · obtain ⟨G₁, G₂, c, hs, -⟩ := exists_split hG (hK.2.1.mono hKG.edgeSet_mono) h
      rcases hs.side hG hK hKG with h1 | h1
      · obtain ⟨B, hB, hKB⟩ := ih _ (hn ▸ hs.lt₁) (hG.mono hs.le₁) h1 rfl
        exact ⟨B, hs.isBlock hG hB, hKB⟩
      · obtain ⟨B, hB, hKB⟩ := ih _ (hn ▸ hs.lt₂) (hG.mono hs.le₂) h1 rfl
        exact ⟨B, hs.symm.isBlock hG hB, hKB⟩

/-- A graph with one vertex. -/
theorem tree_of_vertex (hG : IsFiniteLoopless G) (hc : IsConn G) (hE : ¬ E(G).Nonempty) : IsSpanningTree G G := by
  have h1 := Set.not_nonempty_iff_eq_empty.1 hE
  refine ⟨le_rfl, rfl, hc, ?_⟩
  have h2 : V(G).ncard ≤ 1 := by
    rw [Set.ncard_le_one hG.1]
    intro a ha b hb
    by_contra hab
    obtain ⟨e, z, hl⟩ := exists_link_of_conn hc ha hb hab
    exact hE ⟨e, hl.edge_mem⟩
  have h3 := (Set.ncard_pos hG.1).2 hc.1
  rw [h1, Set.ncard_empty]; omega

/-- Random spanning trees of the two sides are combined to one of the whole graph. -/
theorem Str.of_split (hG : IsFiniteLoopless G) (hℓ : ∀ e ∈ E(G), 0 < ℓ e) (h : Split G G₁ G₂ c) (h1 : c ∈ V(G₁))
    (h2 : c ∈ V(G₂)) {M : ℝ} (hM₁ : Str G₁ ℓ M) (hM₂ : Str G₂ ℓ M) : Str G ℓ M := by
  obtain ⟨μ, hμ, hμ'⟩ := hM₁
  obtain ⟨ν, hν, hν'⟩ := hM₂
  have hle₁ : ∀ F F' : Set β, G₁.restrict F ≤ G.restrict ((E(G₁) ∩ F) ∪ (E(G₂) ∩ F')) := fun F F' =>
    ⟨h.le₁.vertexSet_mono, fun e x y hl => ⟨Or.inl ⟨hl.2.edge_mem, hl.1⟩, hl.2.mono h.le₁⟩⟩
  have hle₂ : ∀ F F' : Set β, G₂.restrict F' ≤ G.restrict ((E(G₁) ∩ F) ∪ (E(G₂) ∩ F')) := fun F F' =>
    ⟨h.le₂.vertexSet_mono, fun e x y hl => ⟨Or.inr ⟨hl.2.edge_mem, hl.1⟩, hl.2.mono h.le₂⟩⟩
  refine ⟨(μ.prod ν).map fun a => (E(G₁) ∩ a.1) ∪ (E(G₂) ∩ a.2), (hμ.prod hν).map fun a ha => ?_, fun e x y hl => ?_⟩
  · rw [isSpanningTree_restrict_iff]
    constructor
    · refine isConn_of_center c (h.le₁.vertexSet_mono h1) fun x hx => ?_
      rcases h.verts x hx with hx | hx
      · exact (ha.1.2.2.1.reach hx h1).mono (hle₁ a.1 a.2)
      · exact (ha.2.2.2.1.reach hx h2).mono (hle₂ a.1 a.2)
    · have h3 := ha.1.2.2.2
      have h4 := ha.2.2.2.2
      rw [Graph.edgeSet_restrict] at h3 h4
      change _ = V(G₁).ncard at h3
      change _ = V(G₂).ncard at h4
      have h5 : E(G) ∩ ((E(G₁) ∩ a.1) ∪ (E(G₂) ∩ a.2)) = (E(G₁) ∩ a.1) ∪ (E(G₂) ∩ a.2) :=
        Set.inter_eq_right.2 (Set.union_subset (fun _ h' => h.le₁.edgeSet_mono h'.1) fun _ h' => h.le₂.edgeSet_mono h'.1)
      have hf₁ := hG.mono h.le₁
      have hf₂ := hG.mono h.le₂
      have h6 : V(G) = V(G₁) ∪ V(G₂) := by
        ext x; exact ⟨h.verts x, fun h' => h'.elim (fun h' => h.le₁.vertexSet_mono h') fun h' => h.le₂.vertexSet_mono h'⟩
      have h7 : V(G₁) ∩ V(G₂) = {c} := by
        ext x; exact ⟨fun h' => h.inter x h'.1 h'.2, fun h' => by rw [Set.mem_singleton_iff] at h'; exact h' ▸ ⟨h1, h2⟩⟩
      have h8 := Set.ncard_union_add_ncard_inter V(G₁) V(G₂) hf₁.1 hf₂.1
      rw [h7, Set.ncard_singleton, ← h6] at h8
      rw [h5, Set.ncard_union_eq _ (hf₁.2.1.subset Set.inter_subset_left) (hf₂.2.1.subset Set.inter_subset_left)]
      · omega
      · rw [Set.disjoint_left]
        rintro e ⟨he, -⟩ ⟨he', -⟩
        obtain ⟨a, b, hab⟩ := Graph.exists_isLink_of_mem_edgeSet he
        obtain ⟨a', b', hab'⟩ := Graph.exists_isLink_of_mem_edgeSet he'
        have h9 : a ∈ V(G₂) ∧ b ∈ V(G₂) := by
          rcases (hab.mono h.le₁).eq_and_eq_or_eq_and_eq (hab'.mono h.le₂) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hab'.left_mem, hab'.right_mem⟩
          · exact ⟨hab'.right_mem, hab'.left_mem⟩
        exact hG.ne (hab.mono h.le₁) ((h.inter a hab.left_mem h9.1).trans (h.inter b hab.right_mem h9.2).symm)
  · rw [Law.E_map, Law.E_prod]
    rcases h.cover e x y hl with hl | hl
    · refine le_trans (Law.E_mono hμ fun F hF => Law.E_le_const (c := pathDist (G₁.restrict F) ℓ x y) ν.all_true
        fun F' _ => ?_) (hμ' e x y hl)
      exact pathDist_mono (pos_restrict hℓ) (hle₁ F F') (hF.2.2.1.reach hl.left_mem hl.right_mem)
    · refine Law.E_le_const μ.all_true fun F _ => le_trans (Law.E_mono hν fun F' hF' => ?_) (hν' e x y hl)
      exact pathDist_mono (pos_restrict hℓ) (hle₂ F F') (hF'.2.2.1.reach hl.left_mem hl.right_mem)

/-- The part of the lemma on one-vertex sums that is needed: a bound for all blocks is a bound for the graph. -/
theorem str_of_blocks {M : ℝ} (hM : 1 ≤ M) (hG : IsFiniteLoopless G) (hc : IsConn G) (hℓ : ∀ e ∈ E(G), 0 < ℓ e)
    (h : ∀ B, IsBlock B G → Str B ℓ M) : Str G ℓ M := by
  induction hn : V(G).ncard using Nat.strong_induction_on generalizing G with
  | _ n ih =>
    by_cases hE : E(G).Nonempty
    · by_cases hns : IsNonseparable G
      · exact h G (isBlock_self hns)
      · obtain ⟨G₁, G₂, c, hs, h1⟩ := exists_split hG hE hns
        obtain ⟨h1, h2, h3, h4⟩ := h1 hc
        exact Str.of_split hG hℓ hs h1 h2
          (ih _ (hn ▸ hs.lt₁) (hG.mono hs.le₁) h3 (fun e he => hℓ e (hs.le₁.edgeSet_mono he))
            (fun B hB => h B (hs.isBlock hG hB)) rfl)
          (ih _ (hn ▸ hs.lt₂) (hG.mono hs.le₂) h4 (fun e he => hℓ e (hs.le₂.edgeSet_mono he))
            (fun B hB => h B (hs.symm.isBlock hG hB)) rfl)
    · exact (Str.of_tree hℓ (tree_of_vertex hG hc hE)).mono hℓ hM

end SpanningTreesIsometricSubgraphsNetwork
