/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import SpanningTreesIsometricSubgraphsNetwork.StretchMinor

/-!
# Path decompositions and apex classes

Proofs of Proposition 6.1 (bounded adhesion), Corollary 6.2 (pathwidth) and Proposition 6.3 (apex classes). A path
decomposition is written here as a sequence of bags indexed by all natural numbers, of which all but finitely many are
empty. So no bag has to be dropped when the decomposition is restricted to a subgraph.
-/

@[expose] public section

open scoped Graph

noncomputable section

namespace SpanningTreesIsometricSubgraphsNetwork

variable {α β : Type} {G B H : Graph α β} {X : ℕ → Set α} {b : Bool}

/-- The cycle made of a path and one more edge between its ends lies in one block. -/
theorem nonsep_of_cycle {e : β} {x y : α} {p : List (β × α)} (hG : IsFiniteLoopless G) (hp : IsPath G x p y)
    (he : G.IsLink e x y) : IsNonseparable (G.induce {v | v ∈ walkSupport x p}) := by
  have hx : x ∈ walkSupport x p := start_mem_walkSupport
  have hy : y ∈ walkSupport x p := hp.1.end_mem_walkSupport
  have hW : IsWalk (G.induce {v | v ∈ walkSupport x p}) x p y := hp.1.induce fun v hv => hv
  refine ⟨isConn_of_center x hx fun v hv => ?_, ⟨e, Graph.IsLink.edge_mem (⟨he, hx, hy⟩ : (G.induce _).IsLink e x y)⟩, fun c hc => ?_⟩
  · obtain ⟨p₁, p₂, -, h1, -⟩ := hW.split hv
    exact Reach.symm ⟨_, h1⟩
  have hxy : x ≠ y := fun h => (hG.2.2.not_isLoopAt e x) (h ▸ he)
  -- every vertex other than `c` is joined to `x` or to `y` without `c`
  have key : ∀ v ∈ walkSupport x p, v ≠ c → (x ≠ c ∧ Reach ((G.induce {v | v ∈ walkSupport x p}).deleteVerts {c}) v x) ∨
      (y ≠ c ∧ Reach ((G.induce {v | v ∈ walkSupport x p}).deleteVerts {c}) v y) := by
    intro v hv hvc
    obtain ⟨p₁, p₂, rfl, h1, h2⟩ := hW.split hv
    by_cases hc1 : c ∈ walkSupport x p₁
    · right
      have hc2 : c ∉ walkSupport v p₂ := by
        intro hc2
        have hnd := hp.2
        have h3 : c ∈ p₂.map Prod.snd := by
          rcases List.mem_cons.1 hc2 with h | h
          · exact absurd h.symm hvc
          · exact h
        have h4 : (walkSupport x p₁ ++ p₂.map Prod.snd).Nodup := by simpa [walkSupport] using hnd
        exact (List.nodup_append.1 h4).2.2 c hc1 c h3 rfl
      exact ⟨fun h => hc2 (h ▸ h2.end_mem_walkSupport), ⟨_, h2.deleteVerts fun w hw h => hc2 (h ▸ hw)⟩⟩
    · exact Or.inl ⟨fun h => hc1 (h ▸ start_mem_walkSupport), Reach.symm ⟨_, h1.deleteVerts fun w hw h => hc1 (h ▸ hw)⟩⟩
  have hl : x ≠ c → y ≠ c → Reach ((G.induce {v | v ∈ walkSupport x p}).deleteVerts {c}) y x := fun h1 h2 =>
    Reach.symm (Reach.of_link (deleteVerts_link.2 ⟨⟨he, hx, hy⟩, h1, h2⟩))
  by_cases hxc : x = c
  · have hyc : y ≠ c := fun h => hxy (hxc.trans h.symm)
    refine isConn_of_center y (mem_deleteVerts.2 ⟨hy, hyc⟩) fun v hv => ?_
    obtain ⟨hv, hvc⟩ := mem_deleteVerts.1 hv
    exact ((key v hv hvc).resolve_left fun h => h.1 hxc).2
  · refine isConn_of_center x (mem_deleteVerts.2 ⟨hx, hxc⟩) fun v hv => ?_
    obtain ⟨hv, hvc⟩ := mem_deleteVerts.1 hv
    rcases key v hv hvc with h | h
    · exact h.2
    · exact h.2.trans (hl hxc h.1)

theorem classU_zero_iff : classU 0 G ↔ IsFiniteLoopless G ∧ G.toSimpleGraph.IsAcyclic := by rw [classU]

theorem classV_zero_iff : classV 0 G ↔
    IsFiniteLoopless G ∧ ¬ IsMinor (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))) G := by rw [classV]

/-- A complete graph with at least two vertices has no cut vertex. -/
theorem nonsep_top {n : ℕ} (hn : 2 ≤ n) : IsNonseparable (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin n))) := by
  have hl : ∀ x y : Fin n, x ≠ y → (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin n))).IsLink s(x, y) x y :=
    fun x y h => ⟨rfl, h⟩
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
  refine ⟨isConn_of_center ⟨0, by omega⟩ trivial fun x _ => ?_, ⟨_, (hl _ _ h01).edge_mem⟩, fun v _ => ?_⟩
  · by_cases h : x = ⟨0, by omega⟩
    · exact h ▸ Reach.refl trivial
    · exact .of_link (hl _ _ h)
  · obtain ⟨c, hc⟩ : ∃ c, c ≠ v := by
      by_cases h : v = ⟨0, by omega⟩
      · exact ⟨_, h ▸ h01.symm⟩
      · exact ⟨_, Ne.symm h⟩
    refine isConn_of_center c (mem_deleteVerts.2 ⟨trivial, hc⟩) fun x hx => ?_
    by_cases h : x = c
    · exact h ▸ Reach.refl hx
    · exact .of_link (deleteVerts_link.2 ⟨hl _ _ h, (mem_deleteVerts.1 hx).2, hc⟩)

/-- Level zero of `cls_of_blocks`: a cycle and the graph `K_4` are nonseparable, so they lie in a block. -/
theorem cls_of_blocks' (hG : IsFiniteLoopless G) : ∀ k, (∀ B, IsBlock B G → cls b k B) → cls b k G
  | k + 1, h => cls_of_blocks hG h
  | 0, h => by
    cases b
    · refine classU_zero_iff.2 ⟨hG, (acyclic_iff hG).2 fun e x y he hr => ?_⟩
      obtain ⟨p, hp⟩ := hr
      obtain ⟨p, hp, -⟩ := hp.toPath
      have hle := Graph.deleteEdges_le (G := G) (F := {f | G.IsLink f x y})
      have hpG : IsPath G x p y := ⟨hp.1.mono hle, hp.2⟩
      obtain ⟨B, hB, hle'⟩ := exists_block hG (nonsep_of_cycle hG hpG he) (induce_le_of fun v hv => hpG.1.support_mem hv)
      have hBf : IsFiniteLoopless B := cls_fin (h B hB)
      have hWB : IsWalk B x p y := (hpG.1.induce fun v hv => hv).mono hle'
      have hxB := hWB.left_mem
      have hyB := hWB.right_mem
      have heB : B.IsLink e x y := hle'.isLink_mono (⟨he, start_mem_walkSupport, hpG.1.end_mem_walkSupport⟩ : (G.induce _).IsLink e x y)
      refine (acyclic_iff hBf).1 (classU_zero_iff.1 (h B hB)).2 e x y heB ⟨p, hWB.deleteEdges fun a ha hl => ?_⟩
      obtain ⟨u, v, huv⟩ := Graph.exists_isLink_of_mem_edgeSet (hp.1.edge_mem ha)
      rw [Graph.deleteEdges_isLink] at huv
      exact huv.2 (hB.le.isLink_mono hl)
    · refine classV_zero_iff.2 ⟨hG, fun hm => ?_⟩
      obtain ⟨B, hB, hm'⟩ := exists_block_minor hG (nonsep_top (by norm_num)) (isMinor_iff.1 hm)
      exact (classV_zero_iff.1 (h B hB)).2 hm'.isMinor

/-- Path decompositions with a bag for every natural number, all but finitely many of them empty. -/
structure Dec (G : Graph α β) (X : ℕ → Set α) : Prop where
  subset : ∀ j, X j ⊆ V(G)
  vertex : ∀ v ∈ V(G), ∃ j, v ∈ X j
  edge : ∀ e x y, G.IsLink e x y → ∃ j, x ∈ X j ∧ y ∈ X j
  interval : ∀ i j k, i ≤ j → j ≤ k → ∀ v ∈ X i, v ∈ X k → v ∈ X j
  bound : ∃ m, ∀ j, m < j → X j = ∅

theorem Dec.sub (h : Dec G X) (hle : H ≤ G) : Dec H fun j => X j ∩ V(H) where
  subset _ := Set.inter_subset_right
  vertex v hv := by obtain ⟨j, hj⟩ := h.vertex v (hle.vertexSet_mono hv); exact ⟨j, hj, hv⟩
  edge e x y hl := by
    obtain ⟨j, hx, hy⟩ := h.edge e x y (hle.isLink_mono hl); exact ⟨j, ⟨hx, hl.left_mem⟩, hy, hl.right_mem⟩
  interval i j k hij hjk v hi hk := ⟨h.interval i j k hij hjk v hi.1 hk.1, hi.2⟩
  bound := by obtain ⟨m, hm⟩ := h.bound; exact ⟨m, fun j hj => by rw [hm j hj, Set.empty_inter]⟩

/-- Consecutive bags separate the two sides of a path decomposition. -/
theorem Dec.sep (h : Dec G X) {s t : α} {p : List (β × α)} (hp : IsWalk G s p t) {lo j hi : ℕ} (h1 : lo ≤ j) (h2 : j < hi)
    (hs : s ∈ X lo) (ht : t ∈ X hi) : ∃ v ∈ walkSupport s p, v ∈ X j ∩ X (j + 1) := by
  by_cases htW : ∃ i ≤ j, t ∈ X i
  · obtain ⟨i, hij, hti⟩ := htW
    exact ⟨t, hp.end_mem_walkSupport, h.interval i j hi (by omega) (by omega) t hti ht, h.interval i (j + 1) hi (by omega) (by omega) t hti ht⟩
  · have hr : Reach (G.induce {v | v ∈ walkSupport s p}) s t := ⟨p, hp.induce fun v hv => hv⟩
    obtain ⟨e, a, c, hl, ⟨i, hi, ha⟩, hc⟩ := hr.exists_exit (W := {v | ∃ i ≤ j, v ∈ X i}) ⟨lo, h1, hs⟩ htW
    obtain ⟨k, hak, hck⟩ := h.edge e a c hl.1
    have hk : j < k := by by_contra hk; exact hc ⟨k, by omega, hck⟩
    exact ⟨a, hl.2.1, h.interval i j k hi hk.le a ha hak, h.interval i (j + 1) k (by omega) hk a ha hak⟩

/-- The case `a = 1` in the proof of Proposition 6.1, in a form that also serves bags with two vertices. -/
theorem Dec.single_bag (h : Dec G X) (hG : IsFiniteLoopless G) (hB : IsNonseparable B) (hle : B ≤ G)
    (hone : ∀ j, ∀ u ∈ X (j + 1), u ∉ X j → (X j ∩ X (j + 1)).ncard ≤ 1) : ∃ j, V(B) ⊆ X j := by
  classical
  have hex : ∃ j, ∀ v ∈ V(B), ∃ i ≤ j, v ∈ X i := by
    obtain ⟨m, hm⟩ := h.bound
    refine ⟨m, fun v hv => ?_⟩
    obtain ⟨i, hi⟩ := h.vertex v (hle.vertexSet_mono hv)
    refine ⟨i, ?_, hi⟩
    by_contra hlt
    rw [hm i (by omega)] at hi
    exact hi
  refine ⟨Nat.find hex, fun v hv => ?_⟩
  by_contra hvj
  obtain ⟨i, hi, hvi⟩ := Nat.find_spec hex v hv
  have hij : i < Nat.find hex := lt_of_le_of_ne hi fun h => hvj (h ▸ hvi)
  obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hmin := Nat.find_min hex (m := j) (by omega)
  push Not at hmin
  obtain ⟨u, hu, hu'⟩ := hmin
  obtain ⟨i', hi', hui'⟩ := Nat.find_spec hex u hu
  have huj : u ∈ X (j + 1) := by
    have : i' = j + 1 := by
      by_contra hne; exact hu' i' (by omega) hui'
    exact this ▸ hui'
  rw [hj] at hvj hij
  have hfin : (X j ∩ X (j + 1)).Finite := hG.1.subset (Set.inter_subset_left.trans (h.subset j))
  -- a walk from `v` to `u` that avoids the common vertices of the two bags
  have hwalk : ∃ p, IsWalk B v p u ∧ ∀ w ∈ walkSupport v p, w ∉ X j ∩ X (j + 1) := by
    have hcard := hone j u huj (hu' j le_rfl)
    rcases (X j ∩ X (j + 1)).eq_empty_or_nonempty with h0 | ⟨c, hc⟩
    · obtain ⟨p, hp⟩ := hB.conn.reach hv hu
      exact ⟨p, hp, fun w _ => by rw [h0]; exact id⟩
    · have hsub : ∀ w ∈ X j ∩ X (j + 1), w = c := fun w hw => (Set.ncard_le_one hfin).1 hcard w hw c hc
      have hvc : v ≠ c := fun h => hvj (h ▸ hc.2)
      have huc : u ≠ c := fun h => hu' j le_rfl (h ▸ hc.1)
      have hcon : IsConn (B.deleteVerts {c}) := by
        by_cases hcB : c ∈ V(B)
        · exact hB.2.2 c hcB
        · refine hB.conn.mono ⟨?_, ?_⟩ ?_ 
          · exact fun w hw => mem_deleteVerts.2 ⟨hw, fun h => hcB (h ▸ hw)⟩
          · exact fun e x y hl => deleteVerts_link.2 ⟨hl, fun h => hcB (h ▸ hl.left_mem), fun h => hcB (h ▸ hl.right_mem)⟩
          · exact fun w hw => (mem_deleteVerts.1 hw).1
      obtain ⟨p, hp⟩ := hcon.reach (mem_deleteVerts.2 ⟨hv, hvc⟩) (mem_deleteVerts.2 ⟨hu, huc⟩)
      exact ⟨p, hp.mono Graph.deleteVerts_le, fun w hw hw' => (mem_deleteVerts.1 (hp.support_mem hw)).2 (hsub w hw')⟩
  obtain ⟨p, hp, hav⟩ := hwalk
  obtain ⟨w, hw, hw'⟩ := h.sep (hp.mono hle) (lo := i) (j := j) (hi := j + 1) (by omega) (by omega) hvi huj
  exact hav w hw hw'

/-- The choice of the terminals in the proofs of Proposition 6.1 and Corollary 6.2. -/
theorem Dec.terminals (h : Dec G X) (hB : IsNonseparable B) (hBf : IsFiniteLoopless B) (hle : B ≤ G) :
    ∃ s ∈ V(B), ∃ t ∈ V(B), s ≠ t ∧ ∀ p, IsPath B s p t →
      (∀ j, (X j ∩ X (j + 1) ∩ V(B)).Nonempty → ∃ v ∈ walkSupport s p, v ∈ X j ∩ X (j + 1)) ∧
      ∀ j, (X j ∩ V(B)).Nonempty → ∃ v ∈ walkSupport s p, v ∈ X j := by
  classical
  obtain ⟨m, hm⟩ := h.bound
  have hne : ∃ j, (X j ∩ V(B)).Nonempty := by
    obtain ⟨x, hx⟩ := hB.conn.1
    obtain ⟨j, hj⟩ := h.vertex x (hle.vertexSet_mono hx)
    exact ⟨j, x, hj, hx⟩
  have hle' : ∀ j, (X j ∩ V(B)).Nonempty → j ≤ m := fun j ⟨x, hx, _⟩ => by
    by_contra hj; rw [hm j (by omega)] at hx; exact hx
  let lo := Nat.find hne
  let hi := Nat.findGreatest (fun j => (X j ∩ V(B)).Nonempty) m
  have hlo : (X lo ∩ V(B)).Nonempty := Nat.find_spec hne
  have hhi : (X hi ∩ V(B)).Nonempty := Nat.findGreatest_spec (P := fun j => (X j ∩ V(B)).Nonempty) (hle' lo hlo) hlo
  have h1 : ∀ j, (X j ∩ V(B)).Nonempty → lo ≤ j ∧ j ≤ hi := fun j hj =>
    ⟨Nat.find_min' hne hj, Nat.le_findGreatest (hle' j hj) hj⟩
  obtain ⟨s, hs, hsB⟩ := hlo
  obtain ⟨t, ht, htB⟩ := hhi
  by_cases hst : s = t
  · subst hst
    obtain ⟨e, y, hl⟩ := hB.exists_link hsB
    refine ⟨s, hsB, y, hl.right_mem, fun h => hBf.2.2.not_isLoopAt e s (h ▸ hl), fun p _ => ⟨fun j ⟨x, hx, hxB⟩ => ?_, fun j hj => ?_⟩⟩
    · have h2 := h1 j ⟨x, hx.1, hxB⟩
      have h3 := h1 (j + 1) ⟨x, hx.2, hxB⟩
      exact ⟨s, start_mem_walkSupport, h.interval lo j hi h2.1 h2.2 s hs ht, h.interval lo (j + 1) hi h3.1 h3.2 s hs ht⟩
    · have h2 := h1 j hj
      exact ⟨s, start_mem_walkSupport, h.interval lo j hi h2.1 h2.2 s hs ht⟩
  · refine ⟨s, hsB, t, htB, hst, fun p hp => ⟨fun j ⟨x, hx, hxB⟩ => ?_, fun j hj => ?_⟩⟩
    · have h2 := h1 j ⟨x, hx.1, hxB⟩
      have h3 := h1 (j + 1) ⟨x, hx.2, hxB⟩
      exact h.sep (hp.1.mono hle) h2.1 (by omega) hs ht
    · have h2 := h1 j hj
      rcases h2.2.lt_or_eq with h3 | h3
      · obtain ⟨v, hv, hv'⟩ := h.sep (hp.1.mono hle) h2.1 h3 hs ht
        exact ⟨v, hv, hv'.1⟩
      · exact ⟨t, hp.1.end_mem_walkSupport, h3 ▸ ht⟩

theorem ncard_drop {A P : Set α} {n : ℕ} (hA : A.Finite) (h : A.ncard ≤ n + 1) (hP : A.Nonempty → ∃ v ∈ P, v ∈ A) {A' : Set α}
    (hA' : A' ⊆ A) (hd : ∀ v ∈ A', v ∉ P) : A'.ncard ≤ n := by
  rcases A.eq_empty_or_nonempty with h0 | h0
  · have : A' = ∅ := Set.subset_empty_iff.1 (h0 ▸ hA')
    simp [this]
  · obtain ⟨v, hv, hvA⟩ := hP h0
    have : A' ⊂ A := ⟨hA', fun h => hd v (h hvA) hv⟩
    have := Set.ncard_lt_ncard this hA
    omega

/-- Proposition 6.1 for both kinds of classes. -/
theorem cls_adhesion {i : ℕ} : ∀ (n : ℕ) {G : Graph α β} {X : ℕ → Set α}, IsFiniteLoopless G → Dec G X →
    (∀ j, (X j ∩ X (j + 1)).ncard ≤ n + 1) → (∀ j, cls b i (G.induce (X j))) → cls b (i + n) G
  | 0, G, X, hG, hX, had, hb => by
    refine cls_of_blocks' hG i fun B hB => ?_
    obtain ⟨j, hj⟩ := hX.single_bag hG hB.nonsep hB.le fun j _ _ _ => had j
    exact cls_sub (hb j) ⟨hj, fun e x y hl => ⟨hB.le.isLink_mono hl, hj hl.left_mem, hj hl.right_mem⟩⟩
  | n + 1, G, X, hG, hX, had, hb => by
    refine cls_of_blocks hG fun B hB => ?_
    have hBf := hG.mono hB.le
    obtain ⟨s, hs, t, ht, hst, hP⟩ := hX.terminals hB.nonsep hBf hB.le
    refine one_edge_core' hBf hB.nonsep hs ht hst fun p hp => ?_
    have hle : B.deleteVerts {v | v ∈ walkSupport s p} ≤ G := Graph.deleteVerts_le.trans hB.le
    refine cls_adhesion n (hG.mono hle) (hX.sub hle) (fun j => ?_) fun j => ?_
    · refine ncard_drop (A := X j ∩ X (j + 1) ∩ V(B)) (P := {v | v ∈ walkSupport s p}) (hBf.1.subset Set.inter_subset_right)
        ((Set.ncard_le_ncard Set.inter_subset_left (hG.1.subset (Set.inter_subset_left.trans (hX.subset j)))).trans (had j)) (fun hne => ?_) ?_ ?_
      · obtain ⟨v, hv, hv'⟩ := (hP p hp).1 j hne
        exact ⟨v, hv, hv', hp.1.support_mem hv⟩
      · exact fun v hv => ⟨⟨hv.1.1, hv.2.1⟩, (mem_deleteVerts.1 hv.1.2).1⟩
      · exact fun v hv => (mem_deleteVerts.1 hv.1.2).2
    · exact cls_sub (hb j) ⟨fun v hv => hv.1, fun e x y hl => ⟨hle.isLink_mono hl.1, hl.2.1.1, hl.2.2.1⟩⟩

/-- Corollary 6.2 for the bags themselves: `n + 2` is the number `p + 1` of the text. -/
theorem classU_of_bags : ∀ (n : ℕ) {G : Graph α β} {X : ℕ → Set α}, IsFiniteLoopless G → Dec G X →
    (∀ j, (X j).ncard ≤ n + 2) → cls false n G
  | 0, G, X, hG, hX, hb => by
    have hfin : ∀ j, (X j).Finite := fun j => hG.1.subset (hX.subset j)
    refine cls_of_blocks' hG 0 fun B hB => ?_
    obtain ⟨j, hj⟩ := hX.single_bag hG hB.nonsep hB.le fun j u hu hu' => by
      have : X j ∩ X (j + 1) ⊂ X (j + 1) := ⟨Set.inter_subset_right, fun h => hu' (h hu).1⟩
      have := Set.ncard_lt_ncard this (hfin _)
      have := hb (j + 1)
      omega
    obtain ⟨x, hx⟩ := hB.nonsep.conn.1
    obtain ⟨e, y, hl⟩ := hB.nonsep.exists_link hx
    have hBf := hG.mono hB.le
    have hxy : x ≠ y := fun h => hBf.2.2.not_isLoopAt e x (h ▸ hl)
    refine classU_zero_bundle hBf (x := x) (y := y) ?_
    have h2 : ({x, y} : Set α).ncard = 2 := Set.ncard_pair hxy
    have h3 : ({x, y} : Set α) ⊆ V(B) := by rintro _ (rfl | rfl); exacts [hx, hl.right_mem]
    have h4 : V(B).ncard ≤ 2 := (Set.ncard_le_ncard hj (hfin j)).trans (hb j)
    exact (Set.eq_of_subset_of_ncard_le h3 (by omega) hBf.1).symm.subset
  | n + 1, G, X, hG, hX, hb => by
    refine cls_of_blocks hG fun B hB => ?_
    have hBf := hG.mono hB.le
    obtain ⟨s, hs, t, ht, hst, hP⟩ := hX.terminals hB.nonsep hBf hB.le
    refine one_edge_core' hBf hB.nonsep hs ht hst fun p hp => ?_
    have hle : B.deleteVerts {v | v ∈ walkSupport s p} ≤ G := Graph.deleteVerts_le.trans hB.le
    refine classU_of_bags n (hG.mono hle) (hX.sub hle) fun j => ?_
    refine ncard_drop (A := X j ∩ V(B)) (P := {v | v ∈ walkSupport s p}) (hBf.1.subset Set.inter_subset_right)
        ((Set.ncard_le_ncard Set.inter_subset_left (hG.1.subset (hX.subset j))).trans (hb j)) (fun hne => ?_) ?_ ?_
    · obtain ⟨v, hv, hv'⟩ := (hP p hp).2 j hne
      exact ⟨v, hv, hv', hp.1.support_mem hv⟩
    · exact fun v hv => ⟨hv.1, (mem_deleteVerts.1 hv.2).1⟩
    · exact fun v hv => (mem_deleteVerts.1 hv.2).2

/-- The bags of a path decomposition, continued by empty bags. -/
def extendBags {m : ℕ} (X : Fin m → Set α) (j : ℕ) : Set α := if h : j < m then X ⟨j, h⟩ else ∅

theorem extendBags_of_lt {m : ℕ} (X : Fin m → Set α) {j : ℕ} (h : j < m) : extendBags X j = X ⟨j, h⟩ := dite_eq_left h

theorem extendBags_of_ge {m : ℕ} (X : Fin m → Set α) {j : ℕ} (h : ¬ j < m) : extendBags X j = ∅ := dite_eq_right h

theorem lt_of_mem_extendBags {m : ℕ} {X : Fin m → Set α} {j : ℕ} {v : α} (h : v ∈ extendBags X j) : j < m := by
  by_contra hj; rw [extendBags_of_ge X hj] at h; exact h

theorem dec_of_decomposition {m : ℕ} {X : Fin m → Set α} (h : IsPathDecomposition G X) : Dec G (extendBags X) where
  subset j v hv := by
    have hj := lt_of_mem_extendBags hv
    rw [extendBags_of_lt X hj] at hv; exact h.subset _ hv
  vertex v hv := by
    obtain ⟨j, hj⟩ := h.vertex v hv
    exact ⟨j, by rw [extendBags_of_lt X j.2]; exact hj⟩
  edge e x y hl := by
    obtain ⟨j, hx, hy⟩ := h.edge e x y hl
    exact ⟨j, by rw [extendBags_of_lt X j.2]; exact ⟨hx, hy⟩⟩
  interval i j k hij hjk v hi hk := by
    have hk' := lt_of_mem_extendBags hk
    rw [extendBags_of_lt X hk'] at hk
    rw [extendBags_of_lt X (by omega)] at hi ⊢
    exact (h.interval v (h.subset _ hi)).out hi hk ⟨hij, hjk⟩
  bound := ⟨m, fun j hj => extendBags_of_ge X (by omega)⟩

theorem cls_of_decomposition {a i m : ℕ} {X : Fin m → Set α} (hG : IsFiniteLoopless G) (ha : 1 ≤ a)
    (hX : IsPathDecomposition G X) (had : adhesion X ≤ a) (h : ∀ j, cls b i (G.induce (X j))) : cls b (i + a - 1) G := by
  obtain ⟨n, rfl⟩ : ∃ n, a = n + 1 := ⟨a - 1, by omega⟩
  refine cls_adhesion n hG (dec_of_decomposition hX) (fun j => ?_) fun j => ?_
  · by_cases hj : j + 1 < m
    · rw [extendBags_of_lt X hj, extendBags_of_lt X (by omega : j < m)]
      have h1 := Finset.le_sup (f := fun j : Fin m => if h : (j : ℕ) + 1 < m then (X j ∩ X ⟨j + 1, h⟩).ncard else 0)
        (Finset.mem_univ ⟨j, by omega⟩)
      rw [dite_eq_left (show ((⟨j, by omega⟩ : Fin m) : ℕ) + 1 < m from hj)] at h1
      exact h1.trans had
    · rw [extendBags_of_ge X hj]; simp
  · by_cases hj : j < m
    · rw [extendBags_of_lt X hj]; exact h _
    · rw [extendBags_of_ge X hj]; exact cls_empty rfl

/-- Part (III), first sentence. Let `a ≥ 1` and `i ≥ 0` be integers, and let `X 0, …, X (m - 1)`, `m ≥ 0`, be a path decomposition
of `G` of adhesion at most `a`. If all induced bag graphs are in `𝒰_i`, then `G` is in `𝒰_(i+a-1)`. If all of them are in `𝒱_i`,
then `G` is in `𝒱_(i+a-1)`. -/
theorem bounded_adhesion
    (a i m : ℕ) {α β : Type} (G : Graph α β) (X : Fin m → Set α) (hG : IsFiniteLoopless G) (ha : 1 ≤ a)
    (hX : IsPathDecomposition G X) (had : adhesion X ≤ a) :
    ((∀ j, classU i (G.induce (X j))) → classU (i + a - 1) G) ∧
    ((∀ j, classV i (G.induce (X j))) → classV (i + a - 1) G) :=
  ⟨cls_of_decomposition (b := false) hG ha hX had, cls_of_decomposition (b := true) hG ha hX had⟩

theorem exists_bags (G : Graph α β) {p : ℕ} (hp : pathwidth G ≤ p) :
    ∃ X, Dec G X ∧ ∀ j, (X j).ncard ≤ p + 1 := by
  have hne : {w : ℕ | ∃ (m : ℕ) (X : Fin m → Set α), IsPathDecomposition G X ∧
      w = (Finset.univ.sup fun j => (X j).ncard) - 1}.Nonempty :=
    ⟨_, 1, fun _ => V(G), ⟨fun _ => subset_rfl, fun v hv => ⟨0, hv⟩, fun e x y hl => ⟨0, hl.left_mem, hl.right_mem⟩,
      fun v hv => ⟨fun _ _ _ _ _ _ => hv⟩⟩, rfl⟩
  obtain ⟨m, X, hX, hw⟩ := Nat.sInf_mem hne
  refine ⟨extendBags X, dec_of_decomposition hX, fun j => ?_⟩
  by_cases hj : j < m
  · rw [extendBags_of_lt X hj]
    have h1 := Finset.le_sup (f := fun j => (X j).ncard) (Finset.mem_univ (⟨j, hj⟩ : Fin m))
    have h2 : pathwidth G = (Finset.univ.sup fun j => (X j).ncard) - 1 := hw
    omega
  · rw [extendBags_of_ge X hj]; simp

/-- Part (III), second sentence. A graph of pathwidth `0` is in `𝒰_0`. For every integer `p ≥ 1` every graph in `𝒰_(p-1)` is in
`𝒰_p`, whatever its pathwidth. A graph of pathwidth at most `p`, `p ≥ 1`, is in `𝒰_(p-1)` and in `𝒰_p`, and if it is connected and
has at least one edge, then `τ*(G) ≤ 24003^(p-1) ≤ (10^5)^p`. -/
theorem bounded_pathwidth
    {α β : Type} (G : Graph α β) (hG : IsFiniteLoopless G) :
    (pathwidth G = 0 → classU 0 G) ∧
    (∀ p : ℕ, 1 ≤ p → classU (p - 1) G → classU p G) ∧
    ∀ p : ℕ, 1 ≤ p → pathwidth G ≤ p →
      classU (p - 1) G ∧ classU p G ∧
        (IsConn G → E(G).Nonempty →
          treeStretchSup G ≤ 24003 ^ (p - 1) ∧ (24003 : EReal) ^ (p - 1) ≤ (10 ^ 5) ^ p) := by
  have hmono : ∀ p : ℕ, 1 ≤ p → classU (p - 1) G → classU p G := fun p _ h => cls_mono (b := false) (Nat.sub_le p 1) h
  refine ⟨fun h => ?_, hmono, fun p hp hw => ?_⟩
  · obtain ⟨X, hX, hc⟩ := exists_bags G h.le
    exact classU_of_bags 0 hG hX fun j => (hc j).trans (by omega)
  · obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
    obtain ⟨X, hX, hc⟩ := exists_bags G hw
    have h : classU n G := classU_of_bags n hG hX hc
    refine ⟨h, hmono _ hp h, fun hGc he => ⟨((class_stretch_bounds n G hGc he).1 h).1, ?_⟩⟩
    refine ((class_stretch_bounds n G hGc he).1 h).2.trans ?_
    have : ((10 : ℝ) ^ 5) ^ n ≤ (10 ^ 5) ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have e2 : (10 ^ 5 : EReal) = ((10 ^ 5 : ℝ) : EReal) := by rw [coe_pow']; rfl
    rw [e2, ← coe_pow', ← coe_pow']
    exact EReal.coe_le_coe_iff.2 this

/-- Part (III): `𝒢_k ⊆ 𝒱_k` for every `k ≥ 0`. -/
theorem apex_subset_classV
    (k : ℕ) {α β : Type} (G : Graph α β) (h : apexClass k G) :
    classV k G := by
  induction k generalizing G with
  | zero => exact h
  | succ k ih =>
    refine cls_of_blocks (b := true) h.1 fun B hB => ?_
    obtain ⟨v, hv, hB'⟩ := h.2 B hB
    have hBf := h.1.mono hB.le
    obtain ⟨e, y, hl⟩ := hB.nonsep.exists_link hv
    refine one_edge_core' hBf hB.nonsep hv hl.right_mem (fun h => hBf.2.2.not_isLoopAt e v (h ▸ hl)) fun p _ => ?_
    exact cls_sub (b := true) (ih _ hB') (deleteVerts_anti (Set.singleton_subset_iff.2 start_mem_walkSupport))

end SpanningTreesIsometricSubgraphsNetwork
