/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import SpanningTreesIsometricSubgraphsNetwork.Levels

/-!
# Expansions, and terminal paths through a model

The first part has the elementary facts on an expansion `B` of `Q` by networks `R e`: two networks meet only in common
terminals, and a connected vertex set of `B` that meets `R e` and contains at most one terminal of `R e` has a connected
intersection with `R e`. The
second part is the lemma on terminal paths through a model: a model of `Y` in a network turns a path of `Y` between two
suitable vertices into a terminal path of the network that meets only the branch sets of the vertices of that path.
-/

@[expose] public section

open scoped Graph

noncomputable section

namespace SpanningTreesIsometricSubgraphsNetwork

variable {α β γ α' β' : Type} {B : Graph α β} {Q : Graph α γ} {R : γ → Graph α β} {s t : γ → α} {Y : Graph α' β'}

section Expansion

variable (hE : IsExpansion B Q R s t)
include hE

theorem IsExpansion.net_le {e : γ} (he : e ∈ E(Q)) : R e ≤ B :=
  ⟨fun _ hx => hE.vertexSet_eq ▸ Or.inr (Set.mem_biUnion he hx), fun f x y hl => (hE.isLink_iff f x y).2 ⟨e, he, hl⟩⟩

theorem IsExpansion.start_mem {e : γ} (he : e ∈ E(Q)) : s e ∈ V(Q) := (hE.ends e he).left_mem

theorem IsExpansion.stop_mem {e : γ} (he : e ∈ E(Q)) : t e ∈ V(Q) := (hE.ends e he).right_mem

theorem IsExpansion.core_mem {e : γ} (he : e ∈ E(Q)) {x : α} (hx : x ∈ V(R e)) (hxQ : x ∈ V(Q)) : x = s e ∨ x = t e := by
  by_contra h
  exact Set.disjoint_left.1 (hE.interior_core e he) ⟨hx, h⟩ hxQ

theorem IsExpansion.common {e f : γ} (he : e ∈ E(Q)) (hf : f ∈ E(Q)) (hne : e ≠ f) {x : α} (hx : x ∈ V(R e)) (hxf : x ∈ V(R f)) :
    x = s e ∨ x = t e := by
  by_contra h
  by_cases h1 : x ∈ V(Q)
  · exact h (hE.core_mem he hx h1)
  · refine Set.disjoint_left.1 (hE.interiors e he f hf hne) ⟨hx, h⟩ ⟨hxf, ?_⟩
    rintro (h2 | h2)
    · exact h1 (h2 ▸ hE.start_mem hf)
    · rw [Set.mem_singleton_iff] at h2; exact h1 (h2 ▸ hE.stop_mem hf)

theorem IsExpansion.link_of_mem {e : γ} (he : e ∈ E(Q)) {f : β} {x y : α} (hl : B.IsLink f x y) (hf : f ∈ E(R e)) :
    (R e).IsLink f x y := by
  obtain ⟨e', he', hl'⟩ := (hE.isLink_iff f x y).1 hl
  by_cases h : e = e'
  · exact h ▸ hl'
  · exact absurd hl'.edge_mem (Set.disjoint_left.1 (hE.edges e he e' he' h) hf)

theorem IsExpansion.boundary {e : γ} (he : e ∈ E(Q)) {f : β} {x y : α} (hl : B.IsLink f x y) (hx : x ∈ V(R e))
    (hf : f ∉ E(R e)) : x = s e ∨ x = t e := by
  obtain ⟨e', he', hl'⟩ := (hE.isLink_iff f x y).1 hl
  refine hE.common he he' ?_ hx hl'.left_mem
  rintro rfl; exact hf hl'.edge_mem

/-- A connected vertex set that meets a network and contains at most one of its terminals has a connected intersection with it. -/
theorem IsExpansion.conn_net (hB : IsFiniteLoopless B) {e : γ} (he : e ∈ E(Q)) {S : Set α} (hS : IsConn (B.induce S))
    (hst : ¬ (s e ∈ S ∧ t e ∈ S)) (hne : (S ∩ V(R e)).Nonempty) : IsConn ((R e).induce (S ∩ V(R e))) := by
  refine ⟨hne, fun x hx y hy => ?_⟩
  have key := (hS.reach hx.1 hy.1).closed (W := {v | (v ∈ V(R e) → Reach ((R e).induce (S ∩ V(R e))) x v) ∧
    (v ∉ V(R e) → ∃ c ∈ S, (c = s e ∨ c = t e) ∧ Reach ((R e).induce (S ∩ V(R e))) x c)}) ?_
    ⟨fun _ => .refl hx, fun h => absurd hx.2 h⟩
  · exact key.1 hy.2
  · rintro f u v hl ⟨h1, h2⟩
    have hone : ∀ c ∈ S, ∀ c' ∈ S, (c = s e ∨ c = t e) → (c' = s e ∨ c' = t e) → c = c' := by
      rintro c hc c' hc' (rfl | rfl) (rfl | rfl)
      · rfl
      · exact absurd ⟨hc, hc'⟩ hst
      · exact absurd ⟨hc', hc⟩ hst
      · rfl
    by_cases hf : f ∈ E(R e)
    · have hl' := hE.link_of_mem he hl.1 hf
      exact ⟨fun _ => (h1 hl'.left_mem).trans (.of_link ⟨hl', ⟨hl.2.1, hl'.left_mem⟩, hl.2.2, hl'.right_mem⟩),
        fun h => absurd hl'.right_mem h⟩
    · by_cases hu : u ∈ V(R e)
      · have hu' := hE.boundary he hl.1 hu hf
        refine ⟨fun hv => ?_, fun hv => ⟨u, hl.2.1, hu', h1 hu⟩⟩
        exact absurd (hone u hl.2.1 v hl.2.2 hu' (hE.boundary he hl.1.symm hv hf)) (hB.ne hl.1)
      · refine ⟨fun hv => ?_, fun hv => h2 hu⟩
        obtain ⟨c, hc, hc', h3⟩ := h2 hu
        rw [← hone c hc v hl.2.2 hc' (hE.boundary he hl.1.symm hv hf)]; exact h3

/-- A connected set that meets the core stays connected in the core. -/
theorem IsExpansion.conn_core {S : Set α} (hS : IsConn (B.induce S)) (hne : (S ∩ V(Q)).Nonempty) :
    IsConn (Q.induce (S ∩ V(Q))) := by
  refine ⟨hne, fun x hx y hy => ?_⟩
  have key := (hS.reach hx.1 hy.1).closed (W := {v | (v ∈ V(Q) → Reach (Q.induce (S ∩ V(Q))) x v) ∧
    (v ∉ V(Q) → ∀ e ∈ E(Q), v ∈ V(R e) → ∃ c ∈ S, (c = s e ∨ c = t e) ∧ Reach (Q.induce (S ∩ V(Q))) x c)}) ?_
    ⟨fun _ => .refl hx, fun h => absurd hx.2 h⟩
  · exact key.1 hy.2
  · rintro f u v hl ⟨h1, h2⟩
    obtain ⟨e, he, hl'⟩ := (hE.isLink_iff f u v).1 hl.1
    -- some terminal of the network of the edge is reached
    obtain ⟨c, hc, hc', h3⟩ : ∃ c ∈ S, (c = s e ∨ c = t e) ∧ Reach (Q.induce (S ∩ V(Q))) x c := by
      by_cases hu : u ∈ V(Q)
      · exact ⟨u, hl.2.1, hE.core_mem he hl'.left_mem hu, h1 hu⟩
      · exact h2 hu e he hl'.left_mem
    refine ⟨fun hv => ?_, fun hv e' he' hv' => ?_⟩
    · have hsQ := hE.start_mem he
      have htQ := hE.stop_mem he
      have hlQ := hE.ends e he
      have hvS := hl.2.2
      rcases hE.core_mem he hl'.right_mem hv with rfl | rfl <;> rcases hc' with rfl | rfl
      · exact h3
      · exact h3.trans (.of_link ⟨hlQ.symm, ⟨hc, htQ⟩, hvS, hsQ⟩)
      · exact h3.trans (.of_link ⟨hlQ, ⟨hc, hsQ⟩, hvS, htQ⟩)
      · exact h3
    · by_cases h : e' = e
      · exact h ▸ ⟨c, hc, h ▸ hc', h3⟩
      · exfalso
        rcases hE.common he' he h hv' hl'.right_mem with h4 | h4
        · exact hv (h4 ▸ hE.start_mem he')
        · exact hv (h4 ▸ hE.stop_mem he')

end Expansion

/-! ### Terminal paths through a model -/

variable {N : Graph α β} {a b : α} {S : α' → Set α} {φ : E(Y) → β} {w : ℕ}

/-- Deleting vertices of `Y` and, in `N`, vertices outside the branch sets of the remaining ones. -/
theorem IsModel.avoid (h : IsModel Y N S φ) (hL : Y.Loopless) (hw : w = 1 → ∀ z ∈ V(Y), (S z).Subsingleton) {W : Set α'}
    {P : Set α} (hP : ∀ z ∈ V(Y), z ∉ W → ∀ x ∈ S z, x ∉ P) : Mnr w (Y.deleteVerts W) (N.deleteVerts P) := by
  have hle : Y.deleteVerts W ≤ Y := Graph.deleteVerts_le
  refine ⟨Graph.Loopless.anti hle, S, _, h.restrict hle (fun _ _ => subset_rfl) (fun z hz x hx => ?_) (fun z hz => ?_)
    (fun e he z z' hl => ?_), fun h1 z hz => hw h1 z (hle.vertexSet_mono hz)⟩
  · rw [mem_deleteVerts] at hz ⊢; exact ⟨h.sub z hz.1 hx, hP z hz.1 hz.2 x hx⟩
  · rw [mem_deleteVerts] at hz
    exact (h.conn z hz.1).mono ⟨subset_rfl, fun e u v hl => ⟨deleteVerts_link.2 ⟨hl.1, hP z hz.1 hz.2 u hl.2.1,
      hP z hz.1 hz.2 v hl.2.2⟩, hl.2⟩⟩ subset_rfl
  · rw [deleteVerts_link] at hl
    obtain ⟨x, hx, y, hy, hxy⟩ := h.link ⟨e, he⟩ z z' hl.1
    exact ⟨x, hx, y, hy, deleteVerts_link.2 ⟨hxy, hP z hl.1.left_mem hl.2.1 x hx, hP z' hl.1.right_mem hl.2.2 y hy⟩⟩

theorem path_in {A : Set α} (ha : a ∈ V(N)) (h : Reach (N.induce A) a b) : ∃ q, IsPath N a q b ∧ ∀ v ∈ walkSupport a q, v ∈ A := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq, -⟩ := hp.toPath
  exact ⟨q, ⟨hq.1.transfer ha fun _ _ _ _ _ _ hl => hl.1, hq.2⟩, fun v hv => hq.1.support_mem hv⟩

/-- Terminal paths through a model, first part: the terminals lie in the branch sets of `x` and `y`. -/
theorem IsModel.terminal₁ (h : IsModel Y N S φ) (hL : Y.Loopless) (hw : w = 1 → ∀ z ∈ V(Y), (S z).Subsingleton) {x y : α'}
    (hx : x ∈ V(Y)) (ha : a ∈ S x) (hb : b ∈ S y) {p : List (β' × α')} (hp : IsWalk Y x p y) :
    ∃ q, IsPath N a q b ∧ Mnr w (Y.deleteVerts {v | v ∈ walkSupport x p}) (N.deleteVerts {v | v ∈ walkSupport a q}) := by
  obtain ⟨q, hq, hq'⟩ := path_in (h.sub x hx ha) (h.lift hp ha hb)
  refine ⟨q, hq, h.avoid hL hw fun z hz hzW u hu huq => ?_⟩
  obtain ⟨v, hv, huv⟩ := Set.mem_iUnion₂.1 (hq' u huq)
  exact Set.disjoint_left.1 (h.disj z hz v (hp.support_mem hv) fun h => hzW (h ▸ hv)) hu huv

/-- Terminal paths through a model, second part: the terminals are arbitrary vertices of the network. -/
theorem IsModel.terminal₂ (h : IsModel Y N S φ) (hL : Y.Loopless) (hw : w = 1 → ∀ z ∈ V(Y), (S z).Subsingleton)
    (hN : IsConn N) (ha : a ∈ V(N)) (hb : b ∈ V(N)) (hV : ∀ x ∈ V(Y), ∃ y ∈ V(Y), y ≠ x) (hVn : V(Y).Nonempty) :
    ∃ x ∈ V(Y), ∃ y ∈ V(Y), x ≠ y ∧ ∀ p, IsWalk Y x p y →
      ∃ q, IsPath N a q b ∧ Mnr w (Y.deleteVerts {v | v ∈ walkSupport x p}) (N.deleteVerts {v | v ∈ walkSupport a q}) := by
  obtain ⟨p₀, hp₀⟩ := hN.reach ha hb
  by_cases hU : ∃ v ∈ walkSupport a p₀, v ∈ ⋃ z ∈ V(Y), S z
  swap
  · -- the path meets no branch set
    push Not at hU
    obtain ⟨x, hx⟩ := hVn
    obtain ⟨y, hy, hyx⟩ := hV x hx
    refine ⟨x, hx, y, hy, hyx.symm, fun p hp => ?_⟩
    obtain ⟨q, hq, hq'⟩ := hp₀.toPath
    exact ⟨q, hq, h.avoid hL hw fun z hz _ u hu huq => hU u (walkSupport_subset_of_sublist hq' huq) (Set.mem_biUnion hz hu)⟩
  -- the first vertex `c` in a branch set, and the last one `d`
  obtain ⟨c, hc, p₁, p₂, -, h1, h2, h3⟩ := hp₀.first_hit hU
  obtain ⟨p₂', h4, -, -, h5⟩ := h2.reverse
  obtain ⟨d, hd, p₃, p₄, -, h6, -, h7⟩ := h4.first_hit ⟨c, h4.end_mem_walkSupport, hc⟩
  obtain ⟨x, hx, hcx⟩ := Set.mem_iUnion₂.1 hc
  obtain ⟨y, hy, hdy⟩ := Set.mem_iUnion₂.1 hd
  -- the two end pieces and a connected set in between give a terminal path
  have key : ∀ (W : Set α') (A : Set α), x ∈ W → y ∈ W → (∀ z ∈ V(Y), z ∉ W → ∀ u ∈ S z, u ∉ A) → Reach (N.induce A) c d →
      ∃ q, IsPath N a q b ∧ Mnr w (Y.deleteVerts W) (N.deleteVerts {v | v ∈ walkSupport a q}) := by
    intro W A hxW hyW hA hr
    obtain ⟨q, hq, hq'⟩ := path_in (A := {v | v ∈ walkSupport a p₁} ∪ A ∪ {v | v ∈ walkSupport b p₃}) ha
      (Reach.trans (⟨p₁, h1.induce fun v hv => Or.inl (Or.inl hv)⟩) ((hr.mono (induce_mono fun v hv => Or.inl (Or.inr hv))).trans
        (Reach.symm ⟨p₃, h6.induce fun v hv => Or.inr hv⟩)))
    refine ⟨q, hq, h.avoid hL hw fun z hz hzW u hu huq => ?_⟩
    have hzU : u ∈ ⋃ z ∈ V(Y), S z := Set.mem_biUnion hz hu
    rcases hq' u huq with (h8 | h8) | h8
    · have h9 : u = c := h3 u h8 hzU
      exact Set.disjoint_left.1 (h.disj z hz x hx fun h => hzW (h ▸ hxW)) hu (h9 ▸ hcx)
    · exact hA z hz hzW u hu h8
    · have h9 : u = d := h7 u h8 hzU
      exact Set.disjoint_left.1 (h.disj z hz y hy fun h => hzW (h ▸ hyW)) hu (h9 ▸ hdy)
  by_cases hxy : x = y
  · subst hxy
    obtain ⟨y', hy', hne⟩ := hV x hx
    refine ⟨x, hx, y', hy', hne.symm, fun p hp => ?_⟩
    refine key _ (S x) start_mem_walkSupport start_mem_walkSupport (fun z hz hzW u hu huA => ?_) ((h.conn x hx).reach hcx hdy)
    exact Set.disjoint_left.1 (h.disj z hz x hx fun h => hzW (h ▸ start_mem_walkSupport)) hu huA
  · refine ⟨x, hx, y, hy, hxy, fun p hp => ?_⟩
    refine key _ _ start_mem_walkSupport hp.end_mem_walkSupport (fun z hz hzW u hu huA => ?_) (h.lift hp hcx hdy)
    obtain ⟨v, hv, huv⟩ := Set.mem_iUnion₂.1 huA
    exact Set.disjoint_left.1 (h.disj z hz v (hp.support_mem hv) fun h => hzW (h ▸ hv)) hu huv

end SpanningTreesIsometricSubgraphsNetwork
