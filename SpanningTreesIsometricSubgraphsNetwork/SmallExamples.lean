/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import SpanningTreesIsometricSubgraphsNetwork.Contraction
public import SpanningTreesIsometricSubgraphsNetwork.TwoSum

/-!
# The smallest graphs that leave the classes of level one

Proof of Proposition 5.13. The graphs `G_7` and `G_8` of the text are `smallGraph 2` and `smallGraph 3`: the vertex `0` is
`s`, the vertex `1` is `t`, the vertex `2` is `o`, the vertices `3` and `4` are `a_1` and `a_2`, and the vertices from `5` on
are `b_1, …, b_m`. Facts about pairs of vertices are checked by the kernel. Conversely every finite loopless graph
with at most five vertices is in `𝒰_1`, and every finite loopless graph with at most six vertices is in `𝒱_1`
(`small_class_mem`).
-/

@[expose] public section

open scoped Graph

noncomputable section

namespace SpanningTreesIsometricSubgraphsNetwork

variable {α β α' β' : Type} {G : Graph α β} {Z : Graph α' β'} {b : Bool}

/-! ### Small graphs belong to the classes -/

theorem dec_single : Dec G fun j => if j = 0 then V(G) else ∅ where
  subset j v hv := by
                       split_ifs at hv
                       · exact hv
                       · exact hv.elim
  vertex v hv := ⟨0, hv⟩
  edge e x y h := ⟨0, h.left_mem, h.right_mem⟩
  interval i j k hij hjk v hi hk := by
    split_ifs at hk with h
    · rw [ite_eq_left (by omega)]; exact hk
    · exact hk.elim
  bound := ⟨0, fun j hj => by rw [ite_eq_right (by omega)]⟩

theorem cls_zero_small (hG : IsFiniteLoopless G) (hn : V(G).ncard ≤ 2 + b.toNat) : cls b 0 G := by
  classical
  cases b
  · refine classU_of_bags 0 hG dec_single fun j => ?_
    split_ifs
    · exact hn
    · simp
  · refine classV_zero_of_not hG (not_hasK4_of_card (F := hG.1.toFinset) ?_ fun a c ⟨e, he⟩ => by simpa using he.left_mem)
    rw [← Set.ncard_eq_toFinset_card _ hG.1]; exact hn

/-- Proposition 5.13(iii), first sentence. -/
theorem small_class_mem (hG : IsFiniteLoopless G) (hn : V(G).ncard ≤ 5 + b.toNat) : cls b 1 G := by
  refine cls_of_blocks hG fun B hB => ?_
  have hBf := hG.mono hB.le
  have hBn : V(B).ncard ≤ 5 + b.toNat := (Set.ncard_le_ncard hB.le.vertexSet_mono hG.1).trans hn
  obtain ⟨x, hx⟩ := hB.nonsep.conn.1
  obtain ⟨e, y, hl⟩ := hB.nonsep.exists_link hx
  have hxy := hBf.ne hl
  by_cases hz : ∃ z ∈ V(B), z ≠ x ∧ z ≠ y
  swap
  · push Not at hz
    refine cls_mono (Nat.zero_le 1) (cls_zero_small hBf ?_)
    have h1 : V(B) ⊆ {x, y} := fun z hzB => by
      by_cases h : z = x
      · exact Or.inl h
      · exact Or.inr (hz z hzB h)
    have h2 := Set.ncard_le_ncard h1 (Set.toFinite _)
    rw [Set.ncard_pair hxy] at h2
    omega
  obtain ⟨z, hzB, hzx, hzy⟩ := hz
  -- a neighbour of `x` other than `y`
  obtain ⟨e', c, hl'⟩ := exists_link_of_conn (hB.nonsep.2.2 y hl.right_mem) (mem_deleteVerts.2 ⟨hx, hxy⟩) (mem_deleteVerts.2 ⟨hzB, hzy⟩) hzx.symm
  obtain ⟨hl', -, hcy⟩ := deleteVerts_link.1 hl'
  have hcx := (hBf.ne hl').symm
  refine one_edge_core (F := {f | B.IsLink f x y}) hBf hB.nonsep hx hl.right_mem hxy (fun f hf => hf) ?_ fun p hp => ?_
  · refine isConn_of_center c hl'.right_mem fun v hv => ?_
    by_cases hvx : v = x
    · subst hvx
      refine .of_link (e := e') ?_
      rw [Graph.deleteEdges_isLink]
      refine ⟨hl', fun h => ?_⟩
      rcases hl'.eq_and_eq_or_eq_and_eq h with h | h
      · exact hcy h.2
      · exact hxy h.1
    · refine ((hB.nonsep.2.2 x hx).reach (mem_deleteVerts.2 ⟨hv, hvx⟩) (mem_deleteVerts.2 ⟨hl'.right_mem, hcx⟩)).mono
        ⟨fun w hw => (mem_deleteVerts.1 hw).1, fun f u w huw => ?_⟩
      obtain ⟨huw, hu, hw⟩ := deleteVerts_link.1 huw
      rw [Graph.deleteEdges_isLink]
      refine ⟨huw, fun h => ?_⟩
      rcases huw.eq_and_eq_or_eq_and_eq h with h | h
      · exact hu h.1
      · exact hw h.2
  · -- the path has at least three vertices
    refine cls_zero_small (hBf.mono Graph.deleteVerts_le) ?_
    obtain ⟨u, hu, hux, huy⟩ : ∃ u ∈ walkSupport x p, u ≠ x ∧ u ≠ y := by
      match p, hp with
      | [], hp => exact absurd hp.1.2 hxy
      | [a], hp =>
        have h1 := hp.1.1
        rw [Graph.deleteEdges_isLink] at h1
        exact absurd (hp.1.2.2 ▸ h1.1) h1.2
      | a :: a' :: q, hp =>
        have h1 := hp.2
        simp only [walkSupport, List.map_cons, List.nodup_cons, List.mem_cons, not_or] at h1
        refine ⟨a.2, by simp [walkSupport], fun h => h1.1.1 h.symm, fun h => ?_⟩
        have h2 := hp.tail.tail.1.end_mem_walkSupport
        rw [← h] at h2
        exact (List.nodup_cons.1 hp.tail.2).1 h2
    have hW : IsWalk B x p y := hp.1.mono Graph.deleteEdges_le
    have h1 : V(B.deleteVerts {v | v ∈ walkSupport x p}) ⊆ V(B) \ {x, u, y} := fun v hv => by
      obtain ⟨hv, hv'⟩ := mem_deleteVerts.1 hv
      refine ⟨hv, ?_⟩
      rintro (rfl | rfl | rfl)
      · exact hv' start_mem_walkSupport
      · exact hv' hu
      · exact hv' hp.1.end_mem_walkSupport
    have h2 := Set.ncard_le_ncard h1 (hBf.1.subset Set.sdiff_subset)
    have h3 : ({x, u, y} : Set α) ⊆ V(B) := by
      rintro _ (rfl | rfl | rfl)
      exacts [hx, hW.support_mem hu, hl.right_mem]
    have h4 : ({x, u, y} : Set α).ncard = 3 := Set.ncard_eq_three.2 ⟨x, u, y, hux.symm, hxy, huy, rfl⟩
    rw [Set.ncard_sdiff h3 (Set.toFinite _), h4] at h2
    omega

/-- A minor with at least as many vertices is a subgraph up to isomorphism. -/
theorem mnr_one_of_card (hG : IsFiniteLoopless G) (h : Mnr 2 Z G) (hn : V(G).ncard ≤ V(Z).ncard) : Mnr 1 Z G := by
  classical
  have hZ := h.finite hG
  obtain ⟨hL, S, φ, hS, -⟩ := h
  refine ⟨hL, S, φ, hS, fun _ z hz u hu v hv => ?_⟩
  by_contra huv
  have hr : ∀ w ∈ V(Z), ∃ a, a ∈ S w := fun w hw => hS.nonempty hw
  have : Nonempty α := ⟨u⟩
  choose! r hr using hr
  let r' : α' → α := Function.update r z u
  have hr' : ∀ w ∈ V(Z), r' w ∈ S w := fun w hw => by
    by_cases h : w = z
    · subst h; simpa [r'] using hu
    · simpa [r', h] using hr w hw
  have hinj : Set.InjOn r' V(Z) := fun a ha c hc hac => hS.uniq ha hc (hr' a ha) (hac ▸ hr' c hc)
  have hvn : v ∉ r' '' V(Z) := by
    rintro ⟨w, hw, hwv⟩
    have h1 := hS.uniq hw hz (hwv ▸ hr' w hw) hv
    subst h1
    exact huv (by simpa [r'] using hwv)
  have h1 : insert v (r' '' V(Z)) ⊆ V(G) := by
    rintro _ (rfl | ⟨w, hw, rfl⟩)
    · exact hS.sub z hz hv
    · exact hS.sub w hw (hr' w hw)
  have h2 := Set.ncard_le_ncard h1 hG.1
  rw [Set.ncard_insert_of_notMem hvn (hZ.1.image _), hinj.ncard_image] at h2
  omega

/-- Proposition 5.13(iii), second sentence. -/
theorem minor_card (hG : cls b 1 G) (hm : Mnr 2 Z G) (hZ : ¬ cls b 1 Z) : 7 + b.toNat ≤ V(G).ncard := by
  by_contra hn
  have hGf := cls_fin hG
  by_cases h : V(Z).ncard ≤ 5 + b.toNat
  · exact hZ (small_class_mem (hm.finite hGf) h)
  · exact hZ (cls_mnr_one hG (mnr_one_of_card hGf hm (by omega)))

/-! ### The two graphs -/

/-- Two different vertices `i` and `j` of the graph `G_7` or `G_8` are adjacent if and only if `Half i j` or `Half j i` holds. Both
can hold. -/
def Half (i j : ℕ) : Prop := (3 ≤ i ∧ 3 ≤ j) ∨ (i = 0 ∧ (j = 1 ∨ j = 3 ∨ j = 4)) ∨ (i = 1 ∧ (j = 2 ∨ 5 ≤ j)) ∨ (i = 2 ∧ 5 ≤ j)

/-- The graph `G^(m)` of the text on the vertices `0, …, 4 + m`. -/
def smallGraph (m : ℕ) : Graph ℕ (Sym2 ℕ) := (Graph.ofSimpleGraph (SimpleGraph.fromRel Half)).induce {i | i < 5 + m}

/-- A simple graph on the vertices of `smallGraph m` other than `1`: only the pairs `2, 3` and `2, 4` are not adjacent. By
`smallMinor_minor` the graph `smallGraph m` with the edge between `0` and `1` contracted contains a copy of it. -/
def smallMinor (m : ℕ) : Graph ℕ (Sym2 ℕ) :=
  (Graph.ofSimpleGraph (SimpleGraph.fromRel fun i j => ¬ (i = 2 ∧ (j = 3 ∨ j = 4)) ∧ ¬ (j = 2 ∧ (i = 3 ∨ i = 4)))).induce {i | i < 5 + m ∧ i ≠ 1}

theorem small_link {m : ℕ} {e : Sym2 ℕ} {i j : ℕ} : (smallGraph m).IsLink e i j ↔
    (e = s(i, j) ∧ i ≠ j ∧ (Half i j ∨ Half j i)) ∧ i < 5 + m ∧ j < 5 + m := by
  refine and_congr_left fun _ => and_congr_right fun he => ?_
  subst he
  rw [SimpleGraph.mem_edgeSet, SimpleGraph.fromRel_adj]

theorem smallMinor_link {m : ℕ} {e : Sym2 ℕ} {i j : ℕ} : (smallMinor m).IsLink e i j ↔
    (e = s(i, j) ∧ i ≠ j ∧ ¬ (i = 2 ∧ (j = 3 ∨ j = 4)) ∧ ¬ (j = 2 ∧ (i = 3 ∨ i = 4))) ∧ (i < 5 + m ∧ i ≠ 1) ∧ j < 5 + m ∧ j ≠ 1 := by
  refine and_congr_left fun _ => and_congr_right fun he => ?_
  subst he
  rw [SimpleGraph.mem_edgeSet, SimpleGraph.fromRel_adj]
  exact and_congr_right fun _ => ⟨fun h => h.elim id fun h => ⟨h.2, h.1⟩, Or.inl⟩

theorem simple_induce {Γ : SimpleGraph ℕ} {A : Set ℕ} : ((Graph.ofSimpleGraph Γ).induce A).Simple where
  not_isLoopAt _ _ h := (ofSimpleGraph_simple Γ).toLoopless.not_isLoopAt _ _ h.1
  eq_of_isLink _ _ _ _ h h' := (ofSimpleGraph_simple Γ).eq_of_isLink h.1 h'.1

theorem finite_induce {Γ : SimpleGraph ℕ} {A : Set ℕ} (hA : A.Finite) : IsFiniteLoopless ((Graph.ofSimpleGraph Γ).induce A) := by
  refine ⟨hA, ((hA.prod hA).image fun q : ℕ × ℕ => s(q.1, q.2)).subset fun e he => ?_, simple_induce.toLoopless⟩
  obtain ⟨x, y, hl⟩ := Graph.exists_isLink_of_mem_edgeSet he
  exact ⟨(x, y), ⟨hl.2.1, hl.2.2⟩, hl.1.1.symm⟩

theorem small_finite (m : ℕ) : IsFiniteLoopless (smallGraph m) := finite_induce (Set.finite_Iio _)

theorem small_conn {m : ℕ} {H : Graph ℕ (Sym2 ℕ)} {a c : ℕ} (ha : a = 3 ∨ a = 4) (hc : 5 ≤ c) (haH : a ∈ V(H)) (hcH : c ∈ V(H))
    (hH : ∀ v ∈ V(H), v < 5 + m)
    (h : ∀ i ∈ V(H), ∀ j ∈ V(H), i ≠ j → Half i j ∨ Half j i → ¬ (i = 0 ∧ j = 1) → ¬ (i = 1 ∧ j = 0) → Reach H i j) : IsConn H := by
  have _ := hH
  refine isConn_of_center c hcH fun v hv => ?_
  by_cases hvc : v = c
  · exact hvc ▸ .refl hv
  by_cases hv0 : v = 0
  · refine (h v hv a haH (by omega) (by unfold Half; omega) (by omega) (by omega)).trans
      (h a haH c hcH (by omega) (by unfold Half; omega) (by omega) (by omega))
  · exact h v hv c hcH hvc (by unfold Half; omega) (by omega) (by omega)

/-- Proposition 5.13(i), (ii), the membership. -/
theorem small_mem_one : cls b 1 (smallGraph (2 + b.toNat)) := by
  classical
  generalize hm : 2 + b.toNat = m
  have hm2 : 2 ≤ m := by omega
  have hG := small_finite m
  have hl01 : (smallGraph m).IsLink s(0, 1) 0 1 := small_link.2 ⟨⟨rfl, by omega, by unfold Half; omega⟩, by omega, by omega⟩
  have hof : ∀ i j, i ≠ j → Half i j ∨ Half j i → i < 5 + m → j < 5 + m → (smallGraph m).IsLink s(i, j) i j := fun i j h h' hi hj =>
    small_link.2 ⟨⟨rfl, h, h'⟩, hi, hj⟩
  have hc : IsConn ((smallGraph m).deleteEdges {f | (smallGraph m).IsLink f 0 1}) := by
    refine small_conn (m := m) (a := 3) (c := 5) (Or.inl rfl) le_rfl (show 3 < 5 + m by omega) (show 5 < 5 + m by omega) (fun v hv => hv)
      fun i hi j hj hij h h1 h2 => .of_link (e := s(i, j)) ?_
    rw [Graph.deleteEdges_isLink]
    refine ⟨hof i j hij h hi hj, fun h' => ?_⟩
    rcases (hof i j hij h hi hj).eq_and_eq_or_eq_and_eq h' with h' | h'
    · exact h1 h'
    · exact h2 h'
  have hns : IsNonseparable (smallGraph m) := by
    refine ⟨hc.mono Graph.deleteEdges_le subset_rfl, ⟨_, hl01.edge_mem⟩, fun v _ => ?_⟩
    obtain ⟨a, ha, hav⟩ : ∃ a, (a = 3 ∨ a = 4) ∧ a ≠ v := by
      by_cases h : v = 3
      · exact ⟨4, by omega, by omega⟩
      · exact ⟨3, by omega, fun h' => h h'.symm⟩
    obtain ⟨c, hc5, hc', hcv⟩ : ∃ c, 5 ≤ c ∧ c < 7 ∧ c ≠ v := by
      by_cases h : v = 5
      · exact ⟨6, by omega, by omega, by omega⟩
      · exact ⟨5, by omega, by omega, fun h' => h h'.symm⟩
    refine small_conn (m := m) ha hc5 (mem_deleteVerts.2 ⟨show a < 5 + m by omega, hav⟩) (mem_deleteVerts.2 ⟨show c < 5 + m by omega, hcv⟩)
      (fun v hv => (mem_deleteVerts.1 hv).1) fun i hi j hj hij h _ _ => ?_
    obtain ⟨hi, hi'⟩ := mem_deleteVerts.1 hi
    obtain ⟨hj, hj'⟩ := mem_deleteVerts.1 hj
    exact .of_link (deleteVerts_link.2 ⟨hof i j hij h hi hj, hi', hj'⟩)
  refine one_edge_core (F := {f | (smallGraph m).IsLink f 0 1}) hG hns hl01.left_mem hl01.right_mem (by omega) (fun f hf => hf) hc fun p hp => ?_
  -- the path contains one of `3`, `4` and one of the vertices from `5` on
  have hr : Reach (((smallGraph m).deleteEdges {f | (smallGraph m).IsLink f 0 1}).induce {v | v ∈ walkSupport 0 p}) 0 1 := ⟨p, hp.1.induce fun v hv => hv⟩
  obtain ⟨e, a, c, hl, haW, hcW⟩ := hr.exists_exit (W := {0, 3, 4}) (by simp) (by simp)
  obtain ⟨hl, ha, hc'⟩ := hl
  rw [Graph.deleteEdges_isLink] at hl
  obtain ⟨hl, hnl⟩ := hl
  obtain ⟨⟨-, hac, hH⟩, ha5, hc5⟩ := small_link.1 hl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at haW hcW
  have hn01 : ¬ (a = 0 ∧ c = 1) := by rintro ⟨rfl, rfl⟩; exact hnl hl
  have ha34 : a = 3 ∨ a = 4 := by unfold Half at hH; omega
  have hc5' : 5 ≤ c := by unfold Half at hH; omega
  have hrest : ∀ v ∈ V((smallGraph m).deleteVerts {v | v ∈ walkSupport 0 p}), v < 5 + m ∧ v ≠ 0 ∧ v ≠ 1 ∧ v ≠ a ∧ v ≠ c := by
    intro v hv
    obtain ⟨hv, hv'⟩ := mem_deleteVerts.1 hv
    exact ⟨hv, fun h => hv' (h ▸ start_mem_walkSupport), fun h => hv' (h ▸ hp.1.end_mem_walkSupport), fun h => hv' (h ▸ ha), fun h => hv' (h ▸ hc')⟩
  have hGf := hG.mono (Graph.deleteVerts_le (G := smallGraph m) (X := {v | v ∈ walkSupport 0 p}))
  cases b
  · have hm' : m = 2 := by simpa using hm.symm
    refine classU_layered 0 (L := fun v => if v = 2 then 1 else if 5 ≤ v then 2 else 3) hGf (fun v _ => by split_ifs <;> omega)
      (fun e x y hxy => ?_) fun j => ?_
    · have h1 := hrest x hxy.left_mem
      have h2 := hrest y hxy.right_mem
      have h3 := (small_link.1 (deleteVerts_link.1 hxy).1).1.2.2
      unfold Half at h3
      split_ifs <;> omega
    · refine (Set.ncard_le_one (hGf.1.subset fun v hv => hv.1)).2 fun x hx y hy => ?_
      have h1 := hrest x hx.1
      have h2 := hrest y hy.1
      have h3 := hx.2.trans hy.2.symm
      split_ifs at h3 <;> omega
  · have hm' : m = 3 := by simpa using hm.symm
    subst hm'
    refine classV_zero_of_not hGf (not_hasK4_of_nonadj (F := (((Finset.range 8).erase 0).erase 1 |>.erase a).erase c) (u := 2) (v := 7 - a) ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem, Finset.card_erase_of_mem, Finset.card_erase_of_mem] <;> simp <;> omega
    · rintro i j ⟨f, hf⟩
      have := hrest i hf.left_mem
      simp; omega
    · rintro i j ⟨f, hf⟩; exact ⟨f, hf.symm⟩
    · simp; omega
    · simp; omega
    · omega
    · rintro ⟨f, hf⟩
      have h3 := (small_link.1 (deleteVerts_link.1 hf).1).1.2.2
      unfold Half at h3
      omega

/-- A graph with a clique of three, resp. four, vertices is outside the class of level zero. -/
theorem not_zero_of_clique {H : Graph ℕ (Sym2 ℕ)} {R : Finset ℕ} (hR : R.card = 3 + b.toNat) (h : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → H.IsLink s(i, j) i j) :
    ¬ cls b 0 H := by
  intro hH
  cases b
  · obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 hR
    refine (acyclic_iff (cls_fin hH)).1 (classU_zero_iff.1 hH).2 s(x, y) x y (h x (by simp) y (by simp) hxy) ?_
    have h1 := h x (by simp) z (by simp) hxz
    have h2 := h z (by simp) y (by simp) hyz.symm
    have h3 := h x (by simp) y (by simp) hxy
    refine Reach.trans (y := z) (.of_link (e := s(x, z)) ?_) (.of_link (e := s(z, y)) ?_) <;> rw [Graph.deleteEdges_isLink]
    · refine ⟨h1, fun h' => ?_⟩
      rcases h1.eq_and_eq_or_eq_and_eq h' with h' | h'
      · exact hyz h'.2.symm
      · exact hxz h'.2.symm
    · refine ⟨h2, fun h' => ?_⟩
      rcases h2.eq_and_eq_or_eq_and_eq h' with h' | h'
      · exact hxz h'.1.symm
      · exact hyz h'.1.symm
  · have hR' : R.card = 4 := hR
    have hm : Mnr 1 (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))) H := by
      refine mnr_one (ofSimpleGraph_simple _) (ψ := R.orderEmbOfFin hR') (fun i _ => ?_) (fun i _ j _ hij => (R.orderEmbOfFin hR').injective hij) fun e i j hl => ?_
      · have hne : i ≠ i + 1 := fin4_ne i
        exact (h _ (R.orderEmbOfFin_mem hR' i) _ (R.orderEmbOfFin_mem hR' (i + 1)) fun h => hne ((R.orderEmbOfFin hR').injective h)).left_mem
      · refine ⟨_, h _ (R.orderEmbOfFin_mem hR' i) _ (R.orderEmbOfFin_mem hR' j) fun h => ?_⟩
        have := (R.orderEmbOfFin hR').injective h
        subst this
        exact (ofSimpleGraph_simple _).toLoopless.not_isLoopAt e i hl
    exact (classV_zero_iff.1 hH).2 hm.isMinor

/-- The step of Proposition 5.13(i), (ii) for the graph `smallMinor`; `small_least` carries it over to the contraction. -/
theorem smallMinor_not_mem : ¬ cls b 1 (smallMinor (2 + b.toNat)) := by
  classical
  generalize hm : 2 + b.toNat = m
  intro h
  have hof : ∀ i j, i ≠ j → ¬ (i = 2 ∧ (j = 3 ∨ j = 4)) ∧ ¬ (j = 2 ∧ (i = 3 ∨ i = 4)) → i < 5 + m ∧ i ≠ 1 → j < 5 + m ∧ j ≠ 1 →
      (smallMinor m).IsLink s(i, j) i j := fun i j h h' hi hj => smallMinor_link.2 ⟨⟨rfl, h, h'⟩, hi, hj⟩
  have hdel : ∀ D : Set ℕ, (∃ c, (c = 0 ∨ c = 5 ∨ c = 6) ∧ c ∉ D) → IsConn ((smallMinor m).deleteVerts D) := by
    rintro D ⟨c, hc, hcD⟩
    refine isConn_of_center c (mem_deleteVerts.2 ⟨show c < 5 + m ∧ c ≠ 1 by omega, hcD⟩) fun v hv => ?_
    by_cases hvc : v = c
    · exact hvc ▸ .refl hv
    · obtain ⟨hv, hv'⟩ := mem_deleteVerts.1 hv
      exact .of_link (deleteVerts_link.2 ⟨hof v c hvc (by omega) hv (by omega), hv', hcD⟩)
  have hcon : IsConn (smallMinor m) := (hdel ∅ ⟨0, by omega, id⟩).mono Graph.deleteVerts_le fun v hv => mem_deleteVerts.2 ⟨hv, id⟩
  have h3 : ∀ a c, IsConn ((smallMinor m).deleteVerts {a, c}) := fun a c => by
    refine hdel _ ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases h0 : 0 ≠ a ∧ 0 ≠ c
    · exact ⟨0, by omega, by omega⟩
    by_cases h5 : 5 ≠ a ∧ 5 ≠ c
    · exact ⟨5, by omega, by omega⟩
    · exact ⟨6, by omega, by omega⟩
  rcases three_conn (finite_induce ((Set.finite_Iio (5 + m)).subset fun v hv => hv.1)) simple_induce hcon
    ⟨_, (hof 0 5 (by omega) (by omega) (by omega) (by omega)).edge_mem⟩ h3 h with h | ⟨x, hx, y, hy, hxy, h⟩
  · refine not_zero_of_clique (R := (((Finset.range (5 + m)).erase 1 |>.erase 2).erase 3).erase 4) ?_ (fun i hi j hj hij => ?_) h
    · rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem, Finset.card_erase_of_mem, Finset.card_erase_of_mem] <;> simp <;> omega
    · simp at hi hj
      exact hof i j hij (by omega) (by omega) (by omega)
  · have hx' : x < 5 + m ∧ x ≠ 1 := hx
    have hy' : y < 5 + m ∧ y ≠ 1 := hy
    obtain ⟨u, hu, hux, huy, h1, h2, h4⟩ : ∃ u, (u < 5 + m ∧ u ≠ 1) ∧ u ≠ x ∧ u ≠ y ∧ (¬ (x = 2 ∧ (u = 3 ∨ u = 4)) ∧ ¬ (u = 2 ∧ (x = 3 ∨ x = 4))) ∧
        (¬ (u = 2 ∧ (y = 3 ∨ y = 4)) ∧ ¬ (y = 2 ∧ (u = 3 ∨ u = 4))) ∧ ((x = 2 ∨ u = 2 ∨ y = 2) ∨ ((x = 3 ∨ u = 3 ∨ y = 3) ∧ (x = 4 ∨ u = 4 ∨ y = 4))) := by
      by_cases h2 : x = 2 ∨ y = 2
      · by_cases h0 : x = 0 ∨ y = 0
        · exact ⟨5, by omega⟩
        · exact ⟨0, by omega⟩
      by_cases hxa : x = 3 ∨ x = 4
      · by_cases hya : y = 3 ∨ y = 4
        · exact ⟨0, by omega⟩
        · exact ⟨7 - x, by omega⟩
      · by_cases hya : y = 3 ∨ y = 4
        · exact ⟨7 - y, by omega⟩
        · exact ⟨2, by omega⟩
    have hr := reach_two (hof x u hux.symm h1 hx' hu) (hof u y huy h2 hu hy') hux huy
    obtain ⟨p, hp, hpS⟩ := path_in (N := (smallMinor m).deleteEdges _) hx hr
    refine not_zero_of_clique (R := (((Finset.range (5 + m)).erase 1 |>.erase x).erase u).erase y) ?_ (fun i hi j hj hij => ?_) (h p hp)
    · rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem, Finset.card_erase_of_mem, Finset.card_erase_of_mem] <;> simp <;> omega
    · simp only [Finset.mem_erase, Finset.mem_range] at hi hj
      have hnp : ∀ w, w ≠ x → w ≠ u → w ≠ y → w ∉ walkSupport x p := fun w h1 h2 h3 hw => by
        rcases hpS w hw with h | h | h
        · exact h1 h
        · exact h2 h
        · exact h3 h
      exact deleteVerts_link.2 ⟨hof i j hij (by omega) (by omega) (by omega), hnp i (by omega) (by omega) (by omega), hnp j (by omega) (by omega) (by omega)⟩

/-- After contraction of the edge between the vertices `0` and `1` the graph contains a copy of `smallMinor m` as a subgraph. -/
theorem smallMinor_minor (m : ℕ) : Mnr 1 (smallMinor m) (contractEdge (smallGraph m) 0 1) := by
  refine mnr_one simple_induce (ψ := id) (fun v hv => mem_contract.2 ⟨v, hv.1, Or.inl ⟨hv.2, rfl⟩⟩) (fun _ _ _ _ h => h) fun e i j hl => ?_
  obtain ⟨⟨-, hij, h1⟩, hi, hj⟩ := smallMinor_link.1 hl
  have key : ∀ i j, i ≠ j → ¬ (i = 2 ∧ (j = 3 ∨ j = 4)) ∧ ¬ (j = 2 ∧ (i = 3 ∨ i = 4)) → i < 5 + m ∧ i ≠ 1 → j < 5 + m ∧ j ≠ 1 → i < j →
      ∃ f, (contractEdge (smallGraph m) 0 1).IsLink f i j := by
    intro i j hij h1 hi hj hlt
    by_cases h : i = 0 ∧ ¬ (j = 3 ∨ j = 4)
    · exact ⟨s(1, j), contract_link.2 ⟨hij, 1, j, small_link.2 ⟨⟨rfl, by omega, by unfold Half; omega⟩, by omega, by omega⟩,
        Or.inr ⟨rfl, h.1.symm⟩, Or.inl ⟨hj.2, rfl⟩⟩⟩
    · exact ⟨s(i, j), contract_link.2 ⟨hij, i, j, small_link.2 ⟨⟨rfl, by omega, by unfold Half; omega⟩, by omega, by omega⟩,
        Or.inl ⟨hi.2, rfl⟩, Or.inl ⟨hj.2, rfl⟩⟩⟩
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j hij h1 hi hj h
  · obtain ⟨f, hf⟩ := key j i hij.symm ⟨h1.2, h1.1⟩ hj hi h
    exact ⟨f, hf.symm⟩

theorem small_ncard (m : ℕ) : V(smallGraph m).ncard = 5 + m := by
  change (Set.Iio (5 + m)).ncard = 5 + m
  rw [← Finset.coe_Iio, Set.ncard_coe_finset, Nat.card_Iio]

theorem small_least (b : Bool) :
    IsLeast {m : ℕ | ∃ (α β : Type) (G : Graph α β) (e : β) (x y : α), V(G).ncard = m ∧ G.IsLink e x y ∧
      cls b 1 G ∧ ¬ cls b 1 (contractEdge G x y)} (7 + b.toNat) ∧
    IsLeast {m : ℕ | ∃ (α β α' β' : Type) (G : Graph α β) (Z : Graph α' β'), V(G).ncard = m ∧ IsMinor Z G ∧
      cls b 1 G ∧ ¬ cls b 1 Z} (7 + b.toNat) := by
  have hl : (smallGraph (2 + b.toNat)).IsLink s(0, 1) 0 1 := small_link.2 ⟨⟨rfl, by omega, by unfold Half; omega⟩, by omega, by omega⟩
  have hn : V(smallGraph (2 + b.toNat)).ncard = 7 + b.toNat := by rw [small_ncard]; omega
  have hnm : ¬ cls b 1 (contractEdge (smallGraph (2 + b.toNat)) 0 1) := fun h => smallMinor_not_mem (cls_mnr_one h (smallMinor_minor _))
  refine ⟨⟨⟨_, _, _, _, _, _, hn, hl, small_mem_one, hnm⟩, ?_⟩, ⟨_, _, _, _, _, _, hn, contract_minor hl (by omega), small_mem_one, hnm⟩, ?_⟩
  · rintro _ ⟨α, β, G, e, x, y, rfl, hl, hG, hc⟩
    exact minor_card hG (isMinor_iff.1 (contract_minor hl ((cls_fin hG).ne hl))) hc
  · rintro _ ⟨α, β, α', β', G, Z, rfl, hm, hG, hc⟩
    exact minor_card hG (isMinor_iff.1 hm) hc

/-- Part (II)(a), the case `k = 1`. The least number of vertices of a graph in `𝒰_1` that leaves `𝒰_1` when some edge is
contracted is `7`, and the least number of vertices of a graph in `𝒰_1` that has any minor outside `𝒰_1` is also `7`. For
`𝒱_1` both numbers are `8`. -/
theorem smallest_contraction_failures :
    IsLeast {m : ℕ | ∃ (α β : Type) (G : Graph α β) (e : β) (x y : α), V(G).ncard = m ∧ G.IsLink e x y ∧
      classU 1 G ∧ ¬ classU 1 (contractEdge G x y)} 7 ∧
    IsLeast {m : ℕ | ∃ (α β α' β' : Type) (G : Graph α β) (Z : Graph α' β'), V(G).ncard = m ∧ IsMinor Z G ∧
      classU 1 G ∧ ¬ classU 1 Z} 7 ∧
    IsLeast {m : ℕ | ∃ (α β : Type) (G : Graph α β) (e : β) (x y : α), V(G).ncard = m ∧ G.IsLink e x y ∧
      classV 1 G ∧ ¬ classV 1 (contractEdge G x y)} 8 ∧
    IsLeast {m : ℕ | ∃ (α β α' β' : Type) (G : Graph α β) (Z : Graph α' β'), V(G).ncard = m ∧ IsMinor Z G ∧
      classV 1 G ∧ ¬ classV 1 Z} 8 :=
  ⟨(small_least false).1, (small_least false).2, (small_least true).1, (small_least true).2⟩

end SpanningTreesIsometricSubgraphsNetwork
