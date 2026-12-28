/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import SpanningTreesIsometricSubgraphsNetwork.Minors

/-!
# The two hierarchies of classes, treated together

`cls false k` is `𝒰_k` and `cls true k` is `𝒱_k`. This file has the formal properties of the levels: `cls b k` is contained
in `cls b (k + 1)`, and `cls false k` is contained in `cls true k`. It also has the lemma on the one-edge core: if the
deletion of every path between two fixed vertices of a finite loopless nonseparable graph leaves a graph of level `j`, then the graph has
level `j + 1`.
-/

@[expose] public section

open scoped Graph

noncomputable section

namespace SpanningTreesIsometricSubgraphsNetwork

variable {α β α' β' : Type} {G R Z : Graph α β} {b : Bool} {k : ℕ}

/-- The classes `𝒰_k` for `false` and `𝒱_k` for `true`. -/
def cls : Bool → ℕ → GraphClass
  | false => classU
  | true => classV

/-- The kinds of the core and of the networks that are allowed in an expansion of kind `b`. -/
def Rule (b b₁ b₂ : Bool) : Prop := (b₁ || b₂) = b ∧ (b₁ && b₂) = false

theorem cls_fin (h : cls b k G) : IsFiniteLoopless G := by
  cases b <;> cases k <;> simp only [cls] at h
  · rw [classU] at h; exact h.1
  · rw [classU] at h; exact h.1
  · rw [classV] at h; exact h.1
  · rw [classV] at h; exact h.1

theorem cls_succ : cls b (k + 1) G ↔ IsFiniteLoopless G ∧ ∀ B, IsBlock B G → cls b k B ∨
    ∃ i j b₁ b₂, i + j + 1 ≤ k + 1 ∧ Rule b b₁ b₂ ∧ IsExpansionOver (cls b₁ i) (cls b₂ j) B := by
  cases b
  · simp only [cls]
    rw [classU]
    refine and_congr_right fun _ => forall_congr' fun B => forall_congr' fun _ => or_congr_right ⟨?_, ?_⟩
    · rintro ⟨i, j, h, h'⟩; exact ⟨i, j, false, false, h, ⟨rfl, rfl⟩, h'⟩
    · rintro ⟨i, j, b₁, b₂, h, ⟨h1, -⟩, h'⟩
      rw [Bool.or_eq_false_iff] at h1
      obtain ⟨rfl, rfl⟩ := h1
      exact ⟨i, j, h, h'⟩
  · simp only [cls]
    rw [classV]
    refine and_congr_right fun _ => forall_congr' fun B => forall_congr' fun _ => or_congr_right ⟨?_, ?_⟩
    · rintro ⟨i, j, h, h' | h'⟩
      · exact ⟨i, j, true, false, h, ⟨rfl, rfl⟩, h'⟩
      · exact ⟨i, j, false, true, h, ⟨rfl, rfl⟩, h'⟩
    · rintro ⟨i, j, b₁, b₂, h, h1, h'⟩
      cases b₁ <;> cases b₂ <;> simp [Rule] at h1
      · exact ⟨i, j, h, Or.inr h'⟩
      · exact ⟨i, j, h, Or.inl h'⟩

/-- A block has the level of the graph. -/
theorem cls_block {B : Graph α β} (h : cls b (k + 1) G) (hB : IsBlock B G) : cls b (k + 1) B := by
  rw [cls_succ] at h ⊢
  refine ⟨h.1.mono hB.le, fun B' hB' => ?_⟩
  rw [hB'.eq_self hB.nonsep]; exact h.2 B hB

theorem cls_of_blocks (hG : IsFiniteLoopless G) (h : ∀ B, IsBlock B G → cls b (k + 1) B) : cls b (k + 1) G := by
  rw [cls_succ]
  refine ⟨hG, fun B hB => ?_⟩
  have h1 := h B hB
  rw [cls_succ] at h1
  exact h1.2 B (isBlock_self hB.nonsep)

theorem classU_zero_block {B : Graph α β} (h : classU 0 G) (hB : IsBlock B G) : classU 0 B := by
  have : G.Loopless := by rw [classU] at h; exact h.1.2.2
  exact classU_zero_minor (w := 2) h (Mnr.of_le hB.le)

theorem cls_zero_minor {w : ℕ} {Z : Graph α' β'} (h : cls b 0 G) (hm : Mnr w Z G) : cls b 0 Z := by
  cases b
  · exact classU_zero_minor h hm
  · exact classV_zero_minor h hm

theorem cls_mono_succ (h : cls b k G) : cls b (k + 1) G := by
  have hG := cls_fin h
  rw [cls_succ]
  refine ⟨hG, fun B hB => Or.inl ?_⟩
  cases k with
  | zero =>
    have := hG.2.2
    exact cls_zero_minor (w := 2) h (Mnr.of_le hB.le)
  | succ k => exact cls_block h hB

theorem cls_mono {k' : ℕ} (hk : k ≤ k') (h : cls b k G) : cls b k' G := by
  induction hk with
  | refl => exact h
  | step _ ih => exact cls_mono_succ ih

/-- The complete graph on four vertices is not a forest. -/
theorem not_classU_K4 : ¬ classU 0 (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))) := by
  intro h
  rw [classU] at h
  refine (acyclic_iff h.1).1 h.2 s(0, 1) 0 1 (by simp [Graph.ofSimpleGraph_isLink]) ?_
  refine Reach.trans (y := 2) (.of_link (e := s(0, 2)) ?_) (.of_link (e := s(2, 1)) ?_) <;>
    rw [Graph.deleteEdges_isLink] <;> simp [Graph.ofSimpleGraph_isLink]

theorem classU_zero_le (h : classU 0 G) : classV 0 G := by
  rw [classV]
  refine ⟨cls_fin (b := false) h, fun h1 => not_classU_K4 (classU_zero_minor h (isMinor_iff.1 h1))⟩

theorem cls_kind (h : cls false k G) : cls b k G := by
  cases b
  · exact h
  induction k using Nat.strong_induction_on generalizing α β with
  | _ k ih =>
    cases k with
    | zero => exact classU_zero_le h
    | succ k =>
      rw [cls_succ] at h ⊢
      refine ⟨h.1, fun B hB => ?_⟩
      rcases h.2 B hB with h1 | ⟨i, j, b₁, b₂, hij, ⟨h1, -⟩, γ, Q, R, s, t, h2, h3, h4, h5⟩
      · exact Or.inl (ih k (Nat.lt_succ_self k) h1)
      · rw [Bool.or_eq_false_iff] at h1
        obtain ⟨rfl, rfl⟩ := h1
        exact Or.inr ⟨i, j, true, false, hij, ⟨rfl, rfl⟩, γ, Q, R, s, t, h2, h3, ih i (by omega) h4, h5⟩

theorem Rule.core_le {b₁ b₂ : Bool} (h : Rule b b₁ b₂) (hG : cls b₁ k G) : cls b k G := by
  cases b <;> cases b₁ <;> cases b₂ <;> simp_all [Rule]; exact cls_kind hG

theorem Rule.net_le {b₁ b₂ : Bool} (h : Rule b b₁ b₂) (hG : cls b₂ k G) : cls b k G := by
  cases b <;> cases b₁ <;> cases b₂ <;> simp_all [Rule]; exact cls_kind hG

/-- The graph without vertices is in every class. -/
theorem cls_empty (h : V(G) = ∅) : cls b k G := by
  have hE : ∀ e x y, ¬ G.IsLink e x y := fun e x y hl => by have := hl.left_mem; rw [h] at this; exact this
  have hEe : E(G) = ∅ := Set.eq_empty_of_forall_notMem fun e he => by
    obtain ⟨x, y, hl⟩ := Graph.exists_isLink_of_mem_edgeSet he; exact hE e x y hl
  have hf : IsFiniteLoopless G := by
    refine ⟨h ▸ Set.finite_empty, hEe ▸ Set.finite_empty, ⟨fun e x hl => hE e x x hl⟩⟩
  refine cls_mono (Nat.zero_le k) (cls_kind ?_)
  simp only [cls]; rw [classU]
  exact ⟨hf, (acyclic_iff hf).2 fun e x y hl => absurd hl (hE e x y)⟩

/-- A graph with at most two vertices. -/
theorem classU_zero_bundle (hG : IsFiniteLoopless G) {x y : α} (hV : V(G) ⊆ {x, y}) : classU 0 G := by
  rw [classU]
  refine ⟨hG, (acyclic_iff hG).2 fun e u v hl hr => ?_⟩
  refine hG.ne hl (Eq.symm (hr.closed (W := {u}) (fun f a c hf ha => ?_) rfl))
  rw [Graph.deleteEdges_isLink] at hf
  rw [Set.mem_singleton_iff] at ha
  subst ha
  have h1 := hV hl.left_mem
  have h2 := hV hl.right_mem
  have h3 := hV hf.1.right_mem
  have h4 := hG.ne hl
  have h5 := hG.ne hf.1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2 h3
  have h6 : c = v := by
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;> simp_all
  subst h6
  exact absurd hf.1 hf.2

/-! ### The one-edge core -/

theorem deleteVerts_support_eq {x y : α} {F : Set β} (hF : ∀ f ∈ F, Z.IsLink f x y) {p : List (β × α)}
    (hp : IsWalk (Z.deleteEdges F) x p y) : (Z.deleteEdges F).deleteVerts {v | v ∈ walkSupport x p} =
      Z.deleteVerts {v | v ∈ walkSupport x p} := by
  refine Graph.ext ?_ fun e u v => ?_
  · ext u; rw [mem_deleteVerts, mem_deleteVerts]; rfl
  · rw [deleteVerts_link, deleteVerts_link, Graph.deleteEdges_isLink]
    refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun he => ?_⟩, h.2⟩⟩
    rcases h.1.left_eq_or_eq (hF e he) with h1 | h1
    · exact h.2.1 (h1 ▸ start_mem_walkSupport)
    · exact h.2.1 (h1 ▸ hp.end_mem_walkSupport)

/-- One-edge core. The set `F` of edges between `x` and `y` is split off from the network; it may be empty. -/
theorem one_edge_core {x y : α} {F : Set β} (hZ : IsFiniteLoopless Z) (hns : IsNonseparable Z) (hx : x ∈ V(Z)) (hy : y ∈ V(Z))
    (hxy : x ≠ y) (hF : ∀ f ∈ F, Z.IsLink f x y) (hc : IsConn (Z.deleteEdges F))
    (h : ∀ p, IsPath (Z.deleteEdges F) x p y → cls b k (Z.deleteVerts {v | v ∈ walkSupport x p})) : cls b (k + 1) Z := by
  classical
  rw [cls_succ]
  refine ⟨hZ, fun B hB => Or.inr ⟨0, k, false, b, by omega, by cases b <;> exact ⟨rfl, rfl⟩, ?_⟩⟩
  rw [hB.eq_self hns]
  let R : Option β → Graph α β := fun o => match o with
    | none => Z.deleteEdges F
    | some f => (Z.restrict {f}).induce {x, y}
  have hRs : ∀ f e u v, (R (some f)).IsLink e u v ↔ (e = f ∧ Z.IsLink e u v) ∧ (u = x ∨ u = y) ∧ (v = x ∨ v = y) :=
    fun f e u v => Iff.rfl
  have hle : ∀ o, R o ≤ Z := by
    intro o
    cases o with
    | none => exact Graph.deleteEdges_le
    | some f =>
      refine ⟨?_, fun e u v hl => hl.1.2⟩
      rintro u (rfl | hu)
      · exact hx
      · rw [Set.mem_singleton_iff] at hu; exact hu ▸ hy
  have hQ : IsFiniteLoopless (Graph.banana x y (insert none (some '' F))) := by
    refine ⟨Set.toFinite {x, y}, ((hZ.2.1.subset fun f hf => (hF f hf).edge_mem).image _).insert _, ⟨fun e u hl => ?_⟩⟩
    rw [Graph.isLink_self_iff.symm] at hl
    rcases hl.2 with h1 | h1
    · exact hxy (h1.1.symm.trans h1.2)
    · exact hxy (h1.2.symm.trans h1.1)
  have hQl : (Graph.banana x y (insert none (some '' F))).IsLink none x y := ⟨Set.mem_insert _ _, Or.inl ⟨rfl, rfl⟩⟩
  have hEq : ∀ o, o ∈ E(Graph.banana x y (insert none (some '' F))) ↔ o = none ∨ ∃ f ∈ F, some f = o := fun o => Iff.rfl
  refine ⟨Option β, Graph.banana x y (insert none (some '' F)), R, fun _ => x, fun _ => y, hQ, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · refine isConn_of_center x (Or.inl rfl) ?_
    rintro u (rfl | hu)
    · exact .refl (Or.inl rfl)
    · rw [Set.mem_singleton_iff] at hu; exact hu ▸ (Reach.of_link hQl).symm
  · exact classU_zero_bundle hQ subset_rfl
  · exact fun e he => ⟨he, Or.inl ⟨rfl, rfl⟩⟩
  · intro o ho
    refine ⟨hZ.mono (hle o), ?_, ?_, ?_, hxy⟩
    · cases o with
      | none => exact hc
      | some f =>
        obtain ⟨f', hf', h1⟩ := ((hEq _).1 ho).resolve_left (by simp)
        obtain rfl := Option.some.inj h1
        have hl : (R (some f')).IsLink f' x y := (hRs _ _ _ _).2 ⟨⟨rfl, hF f' hf'⟩, Or.inl rfl, Or.inr rfl⟩
        refine isConn_of_center x hl.left_mem ?_
        rintro u (rfl | hu)
        · exact .refl hl.left_mem
        · rw [Set.mem_singleton_iff] at hu; exact hu ▸ (Reach.of_link hl).symm
    · cases o
      · exact hx
      · exact Or.inl rfl
    · cases o
      · exact hy
      · exact Or.inr rfl
  · intro e _
    rw [Set.disjoint_left]
    exact fun u hu hu' => hu.2 hu'
  · have hint : ∀ f, V(R (some f)) \ {x, y} = ∅ := fun f => Set.sdiff_self
    intro e he e' he' hne
    cases e with
    | none =>
      cases e' with
      | none => exact absurd rfl hne
      | some f => rw [hint]; exact Set.disjoint_empty _
    | some f => rw [hint]; exact Set.empty_disjoint _
  · have h1 : ∀ f, ∀ e ∈ E(R (some f)), e = f := fun f e he => by
      obtain ⟨u, v, hl⟩ := Graph.exists_isLink_of_mem_edgeSet he; exact hl.1.1
    have h2 : ∀ f, some f ∈ E(Graph.banana x y (insert none (some '' F))) → f ∉ E(R none) := by
      intro f hf he
      obtain ⟨f', hf', h1⟩ := ((hEq _).1 hf).resolve_left (by simp)
      obtain rfl := Option.some.inj h1
      obtain ⟨u, v, hl⟩ := Graph.exists_isLink_of_mem_edgeSet he
      have hl' : (Z.deleteEdges F).IsLink f' u v := hl
      rw [Graph.deleteEdges_isLink] at hl'
      exact hl'.2 hf'
    intro e he e' he' hne
    rw [Set.disjoint_left]
    intro a ha ha'
    cases e with
    | none =>
      cases e' with
      | none => exact hne rfl
      | some f => exact h2 f he' (h1 f a ha' ▸ ha)
    | some f =>
      cases e' with
      | none => exact h2 f he (h1 f a ha ▸ ha')
      | some f' => exact hne (by rw [← h1 f a ha, ← h1 f' a ha'])
  · ext u
    refine ⟨fun hu => Or.inr (Set.mem_biUnion ((hEq none).2 (Or.inl rfl)) hu), ?_⟩
    rintro (hu | hu)
    · rcases hu with rfl | hu
      · exact hx
      · rw [Set.mem_singleton_iff] at hu; exact hu ▸ hy
    · obtain ⟨o, -, hu⟩ := Set.mem_iUnion₂.1 hu
      exact (hle o).vertexSet_mono hu
  · intro f u v
    constructor
    · intro hl
      by_cases hf : f ∈ F
      · refine ⟨some f, (hEq _).2 (Or.inr ⟨f, hf, rfl⟩), (hRs _ _ _ _).2 ⟨⟨rfl, hl⟩, hl.left_eq_or_eq (hF f hf), ?_⟩⟩
        exact hl.symm.left_eq_or_eq (hF f hf)
      · refine ⟨none, (hEq _).2 (Or.inl rfl), ?_⟩
        change (Z.deleteEdges F).IsLink f u v
        rw [Graph.deleteEdges_isLink]; exact ⟨hl, hf⟩
    · rintro ⟨o, -, hl⟩; exact hl.mono (hle o)
  · intro o ho p hp
    cases o with
    | none =>
      have hp' : IsPath (Z.deleteEdges F) x p y := hp
      change cls b k ((Z.deleteEdges F).deleteVerts _)
      rw [deleteVerts_support_eq hF hp'.1]; exact h p hp'
    | some f =>
      refine cls_empty (Set.eq_empty_of_forall_notMem fun u hu => ?_)
      rw [mem_deleteVerts] at hu
      rcases hu.1 with h1 | h1
      · exact hu.2 (h1 ▸ start_mem_walkSupport)
      · rw [Set.mem_singleton_iff] at h1; exact hu.2 (h1 ▸ hp.1.end_mem_walkSupport)

/-- One-edge core without split edges. -/
theorem one_edge_core' {x y : α} (hZ : IsFiniteLoopless Z) (hns : IsNonseparable Z) (hx : x ∈ V(Z)) (hy : y ∈ V(Z))
    (hxy : x ≠ y) (h : ∀ p, IsPath Z x p y → cls b k (Z.deleteVerts {v | v ∈ walkSupport x p})) : cls b (k + 1) Z := by
  refine one_edge_core (F := ∅) hZ hns hx hy hxy (by simp) ?_ fun p hp => ?_
  · rw [Graph.deleteEdges_empty]; exact hns.1
  · rw [Graph.deleteEdges_empty] at hp; exact h p hp

end SpanningTreesIsometricSubgraphsNetwork
