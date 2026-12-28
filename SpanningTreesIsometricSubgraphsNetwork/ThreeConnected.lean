/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import SpanningTreesIsometricSubgraphsNetwork.Adhesion

/-!
# Three-connected members of the classes, and layered graphs

The direction of Lemma 5.6 that is used to show that a graph is outside a class. Let a finite connected simple graph with at
least one edge stay connected when any one or two vertices are deleted, and let it be in the class of level `k + 1`. Then it is in the
class of level `k`, or it has two different vertices `x` and `y` such that deleting the vertices of any path between them that
does not use the edge `x y` leaves a graph in the class of level `k` (`three_conn`). Moreover a finite loopless graph whose
vertices are arranged in layers of at most `n + 1` vertices, with edges only inside a layer and between consecutive layers, is
in `𝒰_n` (`classU_layered`, where the layers are numbered from `1`).
-/

@[expose] public section

open scoped Graph

noncomputable section

namespace SpanningTreesIsometricSubgraphsNetwork

variable {α β α' β' : Type} {G Z : Graph α β} {b : Bool} {k : ℕ}

/-- An injective map of the vertices of a simple graph `Z` to vertices of `G` that preserves adjacency makes `Z` a minor of `G` with
one-element branch sets. -/
theorem mnr_one {Z : Graph α' β'} (hZ : Z.Simple) {ψ : α' → α} (h1 : ∀ z ∈ V(Z), ψ z ∈ V(G))
    (h2 : Set.InjOn ψ V(Z)) (h3 : ∀ e a b, Z.IsLink e a b → ∃ f, G.IsLink f (ψ a) (ψ b)) : Mnr 1 Z G := by
  have h5 : ∀ e : E(Z), ∃ f, ∃ a b, Z.IsLink e a b ∧ G.IsLink f (ψ a) (ψ b) := fun e => by
    obtain ⟨a, b, hl⟩ := Graph.exists_isLink_of_mem_edgeSet e.2
    obtain ⟨f, hf⟩ := h3 e a b hl
    exact ⟨f, a, b, hl, hf⟩
  choose φ hφ using h5
  refine ⟨hZ.toLoopless, fun z => {ψ z}, φ, ⟨fun z hz => Set.singleton_subset_iff.2 (h1 z hz), fun z _ => conn_singleton,
    fun z hz w hw hzw => Set.disjoint_singleton.2 fun h => hzw (h2 hz hw h), fun e f hef => ?_, fun e z w hl => ?_⟩,
    fun _ z _ => Set.subsingleton_singleton⟩
  · obtain ⟨a, b, hl, hg⟩ := hφ e
    obtain ⟨a', b', hl', hg'⟩ := hφ f
    rw [← hef] at hg'
    refine Subtype.ext ?_
    rcases hg.eq_and_eq_or_eq_and_eq hg' with ⟨h, h'⟩ | ⟨h, h'⟩
    · have e1 := h2 hl.left_mem hl'.left_mem h
      have e2 := h2 hl.right_mem hl'.right_mem h'
      subst e1 e2; exact hZ.eq_of_isLink hl hl'
    · have e1 := h2 hl.left_mem hl'.right_mem h
      have e2 := h2 hl.right_mem hl'.left_mem h'
      subst e1 e2; exact hZ.eq_of_isLink hl hl'.symm
  · obtain ⟨a, b, hl', hg⟩ := hφ e
    rcases hl.eq_and_eq_or_eq_and_eq hl' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, rfl, _, rfl, hg⟩
    · exact ⟨_, rfl, _, rfl, hg.symm⟩

/-- Minors with one-element branch sets stay in the class. -/
theorem cls_mnr_one {Z : Graph α' β'} (h : cls b k G) (hm : Mnr 1 Z G) : cls b k Z := by
  have := minor_level (Or.inl rfl) k b G Z h hm
  rwa [one_mul] at this

/-- Lemma 5.6, "only if". -/
theorem three_conn (hZ : IsFiniteLoopless Z) (hs : Z.Simple) (hc : IsConn Z) (hE : E(Z).Nonempty)
    (h3 : ∀ a c, IsConn (Z.deleteVerts {a, c})) (h : cls b (k + 1) Z) :
    cls b k Z ∨ ∃ x ∈ V(Z), ∃ y ∈ V(Z), x ≠ y ∧ ∀ p, IsPath (Z.deleteEdges {f | Z.IsLink f x y}) x p y →
      cls b k (Z.deleteVerts {v | v ∈ walkSupport x p}) := by
  have hns : IsNonseparable Z := ⟨hc, hE, fun v _ => by simpa using h3 v v⟩
  rcases (cls_succ.1 h).2 Z (isBlock_self hns) with h | ⟨i, j, b₁, b₂, hij, hr, γ, Q, R, s, t, hQf, hQc, hQ, hX, had⟩
  · exact Or.inl h
  by_cases hint : ∃ e ∈ E(Q), ∃ c ∈ V(R e), c ≠ s e ∧ c ≠ t e
  · obtain ⟨e, he, c, hcR, hcs, hct⟩ := hint
    right
    have hle := hX.net_le he
    have hnet := hX.network e he
    -- the network contains all vertices
    have hV : ∀ d ∈ V(Z), d ∈ V(R e) := by
      intro d hd
      by_contra hdR
      have hds : d ≠ s e := fun h => hdR (h ▸ hnet.2.2.1)
      have hdt : d ≠ t e := fun h => hdR (h ▸ hnet.2.2.2.1)
      obtain ⟨f, a, a', hl, ha, ha'⟩ := (h3 (s e) (t e)).exists_exit (W := V(R e))
        (mem_deleteVerts.2 ⟨hle.vertexSet_mono hcR, by simp [hcs, hct]⟩) hcR (mem_deleteVerts.2 ⟨hd, by simp [hds, hdt]⟩) hdR
      obtain ⟨hl, h1, -⟩ := deleteVerts_link.1 hl
      have hf : f ∉ E(R e) := fun hf => ha' (hX.link_of_mem he hl hf).right_mem
      rcases hX.boundary he hl ha hf with rfl | rfl <;> simp at h1
    -- the other edges join the terminals
    have hother : ∀ f x y, Z.IsLink f x y → f ∉ E(R e) → Z.IsLink f (s e) (t e) := by
      intro f x y hl hf
      have hx := hX.boundary he hl (hV x hl.left_mem) hf
      have hy := hX.boundary he hl.symm (hV y hl.right_mem) hf
      have hxy := hZ.ne hl
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · exact hl
      · exact hl.symm
      · exact absurd rfl hxy
    refine ⟨s e, hle.vertexSet_mono hnet.2.2.1, t e, hle.vertexSet_mono hnet.2.2.2.1, hnet.2.2.2.2, fun p hp => ?_⟩
    have hpR : IsPath (R e) (s e) p (t e) := by
      refine ⟨hp.1.transfer hnet.2.2.1 fun f a a' _ _ _ hl => ?_, hp.2⟩
      rw [Graph.deleteEdges_isLink] at hl
      by_contra hn
      exact hl.2 (hother f a a' hl.1 fun hf => hn (hX.link_of_mem he hl.1 hf))
    refine cls_sub (cls_mono (by omega) (hr.net_le (had e he p hpR))) ⟨fun v hv => ?_, fun f x y hl => ?_⟩
    · obtain ⟨hv, hv'⟩ := mem_deleteVerts.1 hv
      exact mem_deleteVerts.2 ⟨hV v hv, hv'⟩
    · obtain ⟨hl, hx, hy⟩ := deleteVerts_link.1 hl
      refine deleteVerts_link.2 ⟨?_, hx, hy⟩
      by_contra hn
      have hl' := hother f x y hl fun hf => hn (hX.link_of_mem he hl hf)
      rcases hl.eq_and_eq_or_eq_and_eq hl' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hx start_mem_walkSupport
      · exact hy start_mem_walkSupport
  · left
    push Not at hint
    have hV : ∀ z ∈ V(Z), z ∈ V(Q) := by
      intro z hz
      rw [hX.vertexSet_eq] at hz
      rcases hz with hz | hz
      · exact hz
      · obtain ⟨e, he, hz⟩ := Set.mem_iUnion₂.1 hz
        by_cases h1 : z = s e
        · exact h1 ▸ hX.start_mem he
        · exact hint e he z hz h1 ▸ hX.stop_mem he
    have hm : Mnr 1 Z Q := by
      refine mnr_one hs (ψ := id) hV (fun _ _ _ _ h => h) fun f x y hl => ?_
      obtain ⟨e, he, hl'⟩ := (hX.isLink_iff f x y).1 hl
      have hxy := hZ.ne hl
      have h1 := hint e he x hl'.left_mem
      have h2 := hint e he y hl'.right_mem
      have h3 := hX.ends e he
      by_cases hx : x = s e
      · have hy : y ≠ s e := fun h => hxy (hx.trans h.symm)
        rw [hx, h2 hy]; exact ⟨e, h3⟩
      · by_cases hy : y = s e
        · rw [hy, h1 hx]; exact ⟨e, h3.symm⟩
        · exact absurd ((h1 hx).trans (h2 hy).symm) hxy
    exact cls_mono (by omega) (hr.core_le (cls_mnr_one hQ hm))

/-- The path decomposition of a layered graph into pairs of consecutive layers. -/
theorem dec_layers {L : α → ℕ} (hG : IsFiniteLoopless G)
    (hl : ∀ e x y, G.IsLink e x y → L x ≤ L y + 1) : Dec G fun j => {v ∈ V(G) | L v = j ∨ L v = j + 1} where
  subset j v hv := hv.1
  vertex v hv := ⟨L v, hv, Or.inl rfl⟩
  edge e x y h := by
    have h2 := hl e x y h
    have h3 := hl e y x h.symm
    rcases le_total (L x) (L y) with h4 | h4
    · exact ⟨L x, ⟨h.left_mem, Or.inl rfl⟩, h.right_mem, by omega⟩
    · exact ⟨L y, ⟨h.left_mem, by omega⟩, h.right_mem, Or.inl rfl⟩
  interval i j k hij hjk v hi hk := ⟨hi.1, by have := hi.2; have := hk.2; omega⟩
  bound := by
    obtain ⟨m, hm⟩ := (hG.1.image L).bddAbove
    refine ⟨m, fun j hj => Set.eq_empty_of_forall_notMem fun v hv => ?_⟩
    have := hm ⟨v, hv.1, rfl⟩
    have := hv.2
    omega

/-- The bound for `𝒰` in Lemma 5.7(ii), that is, the class `𝒰_(w-1)` for layers of at most `w = n + 1` vertices, for all layered
graphs. -/
theorem classU_layered : ∀ (n : ℕ) {G : Graph α β} {L : α → ℕ}, IsFiniteLoopless G → (∀ v ∈ V(G), 1 ≤ L v) →
    (∀ e x y, G.IsLink e x y → L x ≤ L y + 1) → (∀ j, {v ∈ V(G) | L v = j}.ncard ≤ n + 1) → cls false n G
  | 0, G, L, hG, h1, hl, hn => by
    refine classU_of_bags 0 hG (dec_layers hG hl) fun j => ?_
    have h2 : {v ∈ V(G) | L v = j ∨ L v = j + 1} = {v ∈ V(G) | L v = j} ∪ {v ∈ V(G) | L v = j + 1} := by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_union]; tauto
    rw [h2]
    have := Set.ncard_union_le {v ∈ V(G) | L v = j} {v ∈ V(G) | L v = j + 1}
    have := hn j
    have := hn (j + 1)
    omega
  | n + 1, G, L, hG, h1, hl, hn => by
    refine cls_of_blocks hG fun B hB => ?_
    have hBf := hG.mono hB.le
    obtain ⟨s, hs, t, ht, hst, hP⟩ := (dec_layers hG hl).terminals hB.nonsep hBf hB.le
    refine one_edge_core' hBf hB.nonsep hs ht hst fun p hp => ?_
    have hle : B.deleteVerts {v | v ∈ walkSupport s p} ≤ G := Graph.deleteVerts_le.trans hB.le
    refine classU_layered n (hG.mono hle) (fun v hv => h1 v (hle.vertexSet_mono hv)) (fun e x y h => hl e x y (hle.isLink_mono h)) fun j => ?_
    refine ncard_drop (A := {v ∈ V(G) | L v = j} ∩ V(B)) (P := {v | v ∈ walkSupport s p}) (hBf.1.subset Set.inter_subset_right)
        ((Set.ncard_le_ncard Set.inter_subset_left (hG.1.subset fun v hv => hv.1)).trans (hn j)) (fun hne => ?_) ?_ ?_
    · obtain ⟨x, hx, hxB⟩ := hne
      have hj := h1 x hx.1
      have hxj : L x = j - 1 + 1 := by have := hx.2; omega
      obtain ⟨v, hv, hv', hv''⟩ := (hP p hp).1 (j - 1) ⟨x, ⟨⟨hx.1, Or.inr hxj⟩, hx.1, Or.inl hxj⟩, hxB⟩
      have h2 := hv'.2
      have h3 := hv''.2
      have h4 := hx.2
      exact ⟨v, hv, ⟨hv'.1, show L v = j by omega⟩, hp.1.support_mem hv⟩
    · exact fun v hv => ⟨⟨hle.vertexSet_mono hv.1, hv.2⟩, (mem_deleteVerts.1 hv.1).1⟩
    · exact fun v hv => (mem_deleteVerts.1 hv.1).2

end SpanningTreesIsometricSubgraphsNetwork
