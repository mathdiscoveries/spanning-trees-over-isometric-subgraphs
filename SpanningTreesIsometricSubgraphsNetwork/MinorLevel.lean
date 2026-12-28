/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import SpanningTreesIsometricSubgraphsNetwork.Networks

/-!
# Subgraphs and minors of graphs of level `k`

A nonseparable graph `Y` has a model in an expansion `B` of `Q` by networks. The edges of `Y` are distributed over the
networks. If they all lie in one network, `Y` is handled by terminal paths of that network. If two networks occur, then `Y`
is itself an expansion: its core is a minor of `Q`, and its networks are modelled in the networks of `B`. The theorem
`minor_level` treats subgraphs (`w = 1`) and minors (`w = 2`) of graphs of both kinds at once: a graph with a model of type
`w` in a graph of level `k` has level `w * k`.
-/

@[expose] public section

open scoped Graph

noncomputable section

namespace SpanningTreesIsometricSubgraphsNetwork

variable {α β γ α' β' : Type} {B : Graph α β} {Q : Graph α γ} {R : γ → Graph α β} {s t : γ → α} {Y : Graph α' β'}
  {S : α' → Set α} {φ : E(Y) → β} {w : ℕ}

/-- The edges of `Y` that are represented in `R e`. -/
def part (R : γ → Graph α β) (φ : E(Y) → β) (e : γ) : Set β' := {f | ∃ h : f ∈ E(Y), φ ⟨f, h⟩ ∈ E(R e)}

/-- The vertices of `Y` whose branch sets lie in the interior of `R e`. -/
def inner (Y : Graph α' β') (R : γ → Graph α β) (s t : γ → α) (S : α' → Set α) (e : γ) : Set α' :=
  {z | z ∈ V(Y) ∧ ∀ x ∈ S z, x ∈ V(R e) ∧ x ≠ s e ∧ x ≠ t e}

section

variable (hE : IsExpansion B Q R s t) (hm : IsModel Y B S φ)
include hE hm

theorem part_link {e : γ} (he : e ∈ E(Q)) {f : β'} {z z' : α'} (hf : f ∈ part R φ e) (hl : Y.IsLink f z z') :
    ∃ x ∈ S z ∩ V(R e), ∃ y ∈ S z' ∩ V(R e), (R e).IsLink (φ ⟨f, hl.edge_mem⟩) x y := by
  obtain ⟨h, hf⟩ := hf
  obtain ⟨x, hx, y, hy, hxy⟩ := hm.link ⟨f, h⟩ z z' hl
  have := hE.link_of_mem he hxy hf
  exact ⟨x, ⟨hx, this.left_mem⟩, y, ⟨hy, this.right_mem⟩, this⟩

theorem inner_link {e : γ} (he : e ∈ E(Q)) {f : β'} {z z' : α'} (hz : z ∈ inner Y R s t S e) (hl : Y.IsLink f z z') :
    f ∈ part R φ e := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hm.link ⟨f, hl.edge_mem⟩ z z' hl
  refine ⟨hl.edge_mem, ?_⟩
  by_contra hf
  obtain ⟨h1, h2, h3⟩ := hz.2 x hx
  rcases hE.boundary he hxy h1 hf with h | h
  · exact h2 h
  · exact h3 h

theorem inner_of_meets {e : γ} (he : e ∈ E(Q)) {z : α'} (hz : z ∈ V(Y)) (hs : s e ∉ S z) (ht : t e ∉ S z)
    (hmeet : (S z ∩ V(R e)).Nonempty) : z ∈ inner Y R s t S e := by
  obtain ⟨x, hx, hxR⟩ := hmeet
  have h1 : ∀ y ∈ S z, y ∈ V(R e) := by
    intro y hy
    by_contra hyR
    obtain ⟨f, u, v, hl, hu, hv⟩ := (hm.conn z hz).exists_exit (W := V(R e)) hx hxR hy hyR
    rcases hE.boundary he hl.1 hu (fun hf => hv (hE.link_of_mem he hl.1 hf).right_mem) with h | h
    · exact hs (h ▸ hl.2.1)
    · exact ht (h ▸ hl.2.1)
  exact ⟨hz, fun y hy => ⟨h1 y hy, fun h => hs (h ▸ hy), fun h => ht (h ▸ hy)⟩⟩

/-- If an edge of `Y` is represented in `R e` and another one is not, then the terminals of `R e` lie in two different
branch sets. -/
theorem terminals_split (hYf : IsFiniteLoopless Y) (hY : IsNonseparable Y) {e : γ} (he : e ∈ E(Q)) {f f' : β'}
    (hf : f ∈ part R φ e) (hf' : f' ∈ E(Y)) (hf'' : f' ∉ part R φ e) :
    ∃ x ∈ V(Y), ∃ y ∈ V(Y), x ≠ y ∧ s e ∈ S x ∧ t e ∈ S y := by
  by_contra hno
  push Not at hno
  -- one vertex of `Y` carries all terminals that occur
  obtain ⟨H, hHY, hHc, hH, hH'⟩ : ∃ H, H ≤ Y ∧ IsConn H ∧ (∀ z ∈ V(H), s e ∉ S z ∧ t e ∉ S z) ∧
      ∀ e z z', Y.IsLink e z z' → z ∈ V(H) ∨ z' ∈ V(H) := by
    by_cases hc : ∃ z ∈ V(Y), s e ∈ S z ∨ t e ∈ S z
    · obtain ⟨z, hz, hc⟩ := hc
      refine ⟨Y.deleteVerts {z}, Graph.deleteVerts_le, hY.2.2 z hz, fun z' hz' => ?_, fun e u v hl => ?_⟩
      · rw [mem_deleteVerts] at hz'
        have hne : z' ≠ z := hz'.2
        have hd := Set.disjoint_left.1 (hm.disj z hz z' hz'.1 hne.symm)
        rcases hc with hc | hc
        · exact ⟨hd hc, hno z hz z' hz'.1 hne.symm hc⟩
        · exact ⟨fun h => hno z' hz'.1 z hz hne h hc, hd hc⟩
      · by_cases hu : u = z
        · exact Or.inr (mem_deleteVerts.2 ⟨hl.right_mem, fun hv => hYf.ne hl (hu.trans hv.symm)⟩)
        · exact Or.inl (mem_deleteVerts.2 ⟨hl.left_mem, hu⟩)
    · push Not at hc
      exact ⟨Y, le_rfl, hY.1, hc, fun e u v hl => Or.inl hl.left_mem⟩
  have hin : ∀ z ∈ V(H), (S z ∩ V(R e)).Nonempty → z ∈ inner Y R s t S e := fun z hz h =>
    inner_of_meets hE hm he (hHY.vertexSet_mono hz) (hH z hz).1 (hH z hz).2 h
  have hpart : ∀ {g z z'}, Y.IsLink g z z' → g ∈ part R φ e → z ∈ V(H) → z ∈ inner Y R s t S e := by
    intro g z z' hl hg hz
    obtain ⟨x, hx, -⟩ := part_link hE hm he hg hl
    exact hin z hz ⟨x, hx⟩
  have hA : ∃ a ∈ V(H), a ∈ inner Y R s t S e := by
    obtain ⟨a, b, hab⟩ := Graph.exists_isLink_of_mem_edgeSet hf.1
    rcases hH' f a b hab with h | h
    · exact ⟨a, h, hpart hab hf h⟩
    · exact ⟨b, h, hpart hab.symm hf h⟩
  have hD : ∃ d ∈ V(H), d ∉ inner Y R s t S e := by
    obtain ⟨a, b, hab⟩ := Graph.exists_isLink_of_mem_edgeSet hf'
    rcases hH' f' a b hab with h | h
    · exact ⟨a, h, fun h1 => hf'' (inner_link hE hm he h1 hab)⟩
    · exact ⟨b, h, fun h1 => hf'' (inner_link hE hm he h1 hab.symm)⟩
  obtain ⟨a, ha, ha'⟩ := hA
  obtain ⟨d, hd, hd'⟩ := hD
  obtain ⟨g, p, q, hl, hp, hq⟩ := hHc.exists_exit (W := inner Y R s t S e) ha ha' hd hd'
  exact hq (hpart (hl.symm.mono hHY) (inner_link hE hm he hp (hl.mono hHY)) hl.right_mem)

end

/-- The part of `Y` that belongs to `R e`, when the terminals lie in the branch sets of `x` and `y`. -/
def subnet (Y : Graph α' β') (R : γ → Graph α β) (s t : γ → α) (S : α' → Set α) (φ : E(Y) → β) (e : γ) (x y : α') :
    Graph α' β' := (Y.restrict (part R φ e)).induce (inner Y R s t S e ∪ {x, y})

section

variable (hE : IsExpansion B Q R s t) (hm : IsModel Y B S φ) (hYf : IsFiniteLoopless Y) (hY : IsNonseparable Y)
  {e : γ} (he : e ∈ E(Q)) {x y : α'} (hx : x ∈ V(Y)) (hy : y ∈ V(Y)) (hxy : x ≠ y) (hsx : s e ∈ S x) (hty : t e ∈ S y)
include hE hm hYf hY he hx hy hxy hsx hty

omit hE hm hYf hY he hxy hsx hty in
theorem subnet_le : subnet Y R s t S φ e x y ≤ Y := by
  refine ⟨?_, fun f u v hl => hl.1.2⟩
  rintro z (hz | rfl | hz)
  · exact hz.1
  · exact hx
  · rw [Set.mem_singleton_iff] at hz; exact hz ▸ hy

omit hYf hY hxy in
theorem subnet_vertex {z : α'} (hz : z ∈ V(Y)) (hmeet : (S z ∩ V(R e)).Nonempty) : z ∈ inner Y R s t S e ∪ {x, y} := by
  by_cases h1 : s e ∈ S z
  · refine Or.inr (Or.inl ?_)
    by_contra hne; exact Set.disjoint_left.1 (hm.disj z hz x hx hne) h1 hsx
  by_cases h2 : t e ∈ S z
  · refine Or.inr (Or.inr ?_)
    by_contra hne; exact Set.disjoint_left.1 (hm.disj z hz y hy hne) h2 hty
  · exact Or.inl (inner_of_meets hE hm he hz h1 h2 hmeet)

omit hYf hY hxy in
theorem subnet_link {f : β'} {z z' : α'} (hf : f ∈ part R φ e) (hl : Y.IsLink f z z') :
    (subnet Y R s t S φ e x y).IsLink f z z' := by
  obtain ⟨u, hu, v, hv, -⟩ := part_link hE hm he hf hl
  exact ⟨⟨hf, hl⟩, subnet_vertex hE hm he hx hy hsx hty hl.left_mem ⟨u, hu⟩,
    subnet_vertex hE hm he hx hy hsx hty hl.right_mem ⟨v, hv⟩⟩

omit hYf hxy in
theorem subnet_reach_aux {a b c : α'} (hbc : b ≠ c) (hc : c ∈ V(Y)) (hset : ({x, y} : Set α') ⊆ {b, c}) (hb : b ∈ V(Y))
    (hbi : b ∉ inner Y R s t S e) (ha : a ∈ inner Y R s t S e) :
    Reach (subnet Y R s t S φ e x y) a c := by
  -- the vertices different from `b` that are reached form a closed set of `Y - b`
  by_contra hno
  have hab : a ≠ b := fun h => hbi (h ▸ ha)
  have h1 := ((hY.2.2 b hb).reach (mem_deleteVerts.2 ⟨ha.1, hab⟩) (mem_deleteVerts.2 ⟨hc, hbc.symm⟩)).closed
    (W := {u | Reach (subnet Y R s t S φ e x y) a u}) ?_ (.refl (Or.inl ha))
  · exact hno h1
  · intro f u v hl hu
    rw [deleteVerts_link] at hl
    have hu' : u ∈ inner Y R s t S e := by
      rcases Reach.right_mem hu with h2 | h2
      · exact h2
      · rcases hset h2 with h3 | h3
        · exact absurd h3 hl.2.1
        · rw [Set.mem_singleton_iff] at h3; exact absurd (h3 ▸ hu) hno
    exact Reach.trans hu (.of_link (subnet_link hE hm he hx hy hsx hty (inner_link hE hm he hu' hl.1) hl.1))

theorem subnet_conn (hf : (part R φ e).Nonempty) : IsConn (subnet Y R s t S φ e x y) := by
  have hxi : x ∉ inner Y R s t S e := fun h => (h.2 _ hsx).2.1 rfl
  have hyi : y ∉ inner Y R s t S e := fun h => (h.2 _ hty).2.2 rfl
  have h1 : ∀ a ∈ inner Y R s t S e, Reach (subnet Y R s t S φ e x y) a x ∧ Reach (subnet Y R s t S φ e x y) a y := fun a ha =>
    ⟨subnet_reach_aux hE hm hY he hx hy hsx hty hxy.symm hx (Set.pair_comm x y).le hy hyi ha,
      subnet_reach_aux hE hm hY he hx hy hsx hty hxy hy le_rfl hx hxi ha⟩
  have h2 : Reach (subnet Y R s t S φ e x y) x y := by
    obtain ⟨f, hf⟩ := hf
    obtain ⟨a, b, hab⟩ := Graph.exists_isLink_of_mem_edgeSet hf.1
    have hl := subnet_link hE hm he hx hy hsx hty hf hab
    rcases hl.left_mem with ha | ha
    · exact (h1 a ha).1.symm.trans (h1 a ha).2
    rcases hl.right_mem with hb | hb
    · exact (h1 b hb).1.symm.trans (h1 b hb).2
    have hne := hYf.ne hab
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hne
    · rw [Set.mem_singleton_iff] at hb; subst hb; exact .of_link hl
    · rw [Set.mem_singleton_iff] at ha; subst ha; exact (Reach.of_link hl).symm
    · rw [Set.mem_singleton_iff] at ha hb; exact absurd (ha.trans hb.symm) hne
  refine isConn_of_center x (Or.inr (Or.inl rfl)) ?_
  rintro z (hz | rfl | hz)
  · exact (h1 z hz).1
  · exact .refl (Or.inr (Or.inl rfl))
  · rw [Set.mem_singleton_iff] at hz; exact hz ▸ h2.symm

omit hYf hY in
/-- The part of `Y` that belongs to `R e` has a model in `R e`. -/
theorem subnet_model (hB : IsFiniteLoopless B) (hnet : s e ∈ V(R e) ∧ t e ∈ V(R e)) :
    ∃ ψ, IsModel (subnet Y R s t S φ e x y) (R e) (fun z => S z ∩ V(R e)) ψ := by
  have hle : subnet Y R s t S φ e x y ≤ Y := subnet_le hx hy
  refine ⟨_, hm.restrict hle (fun _ _ => Set.inter_subset_left) (fun _ _ => Set.inter_subset_right) (fun z hz => ?_)
    fun f hf z z' hl => ?_⟩
  · refine hE.conn_net hB he (hm.conn z (hle.vertexSet_mono hz)) ?_ ?_
    · rintro ⟨h1, h2⟩
      have h3 : z = x := by
        by_contra hne; exact Set.disjoint_left.1 (hm.disj z (hle.vertexSet_mono hz) x hx hne) h1 hsx
      have h4 : z = y := by
        by_contra hne; exact Set.disjoint_left.1 (hm.disj z (hle.vertexSet_mono hz) y hy hne) h2 hty
      exact hxy (h3.symm.trans h4)
    · rcases hz with hz | rfl | hz
      · obtain ⟨u, hu⟩ := hm.nonempty hz.1
        exact ⟨u, hu, (hz.2 u hu).1⟩
      · exact ⟨_, hsx, hnet.1⟩
      · rw [Set.mem_singleton_iff] at hz; exact ⟨_, hz ▸ hty, hnet.2⟩
  · exact part_link hE hm he hl.1.1 hl.1.2

end

/-! ### Case 1: one network -/

/-- If a network is admissible over level `j`, and the graphs with a model of type `w` in a graph of level `j` have level `j'`, then
every graph with a model of type `w` in the network has level `j' + 1`. -/
theorem net_minor {N : Graph α β} {a b : α} {κ : Bool} {j j' : ℕ} (hN : IsNetwork N a b) (had : IsAdmissible (cls κ j) N a b)
    (ih : ∀ {α β α' β' : Type} (G : Graph α β) (Z : Graph α' β'), cls κ j G → Mnr w Z G → cls κ j' Z)
    {Z : Graph α' β'} (hm : Mnr w Z N) : cls κ (j' + 1) Z := by
  have hZ := hm.finite hN.1
  refine cls_of_blocks hZ fun D hD => ?_
  obtain ⟨hL, S, φ, h1, h2⟩ := hm.sub hD.le
  have hDf := hZ.mono hD.le
  obtain ⟨x, hx, y, hy, hxy, h3⟩ := h1.terminal₂ hL h2 hN.2.1 hN.2.2.1 hN.2.2.2.1 (fun x hx => by
    obtain ⟨f, y, hl⟩ := hD.nonsep.exists_link hx
    exact ⟨y, hl.right_mem, (hDf.ne hl).symm⟩) hD.nonsep.1.1
  refine one_edge_core' hDf hD.nonsep hx hy hxy fun p hp => ?_
  obtain ⟨q, hq, h4⟩ := h3 p hp.1
  exact ih _ _ (had q hq) h4

/-! ### Case 2: at least two networks -/

/-- The core of `Y`: one edge between `X e` and `T e` for every `e` of a set `E`. -/
def smallCore (E : Set γ) (X T : γ → α') : Graph α' γ where
  vertexSet := {z | ∃ e ∈ E, z = X e ∨ z = T e}
  edgeSet := E
  IsLink e a b := e ∈ E ∧ ((a = X e ∧ b = T e) ∨ (a = T e ∧ b = X e))
  isLink_symm := fun e _ => ⟨fun a b h => ⟨h.1, h.2.elim (fun h => Or.inr ⟨h.2, h.1⟩) fun h => Or.inl ⟨h.2, h.1⟩⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro e a b c d ⟨-, h⟩ ⟨-, h'⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink := fun e => ⟨fun h => ⟨X e, T e, h, Or.inl ⟨rfl, rfl⟩⟩, fun ⟨_, _, h⟩ => h.1⟩
  left_mem_of_isLink := by
    rintro e a b ⟨he, h | h⟩
    · exact ⟨e, he, Or.inl h.1⟩
    · exact ⟨e, he, Or.inr h.1⟩

theorem expansion_of_two (hE : IsExpansion B Q R s t) (hB : IsFiniteLoopless B) (hQ : IsFiniteLoopless Q)
    (hm : IsModel Y B S φ) (hw : w = 1 → ∀ z ∈ V(Y), (S z).Subsingleton) (hYf : IsFiniteLoopless Y) (hY : IsNonseparable Y)
    (htwo : ∀ e ∈ E(Q), ∃ f ∈ E(Y), f ∉ part R φ e) {κ₁ κ₂ : Bool} {i j i' j' : ℕ} (hQi : cls κ₁ i Q)
    (had : ∀ e ∈ E(Q), IsAdmissible (cls κ₂ j) (R e) (s e) (t e))
    (ih₁ : ∀ {α β α' β' : Type} (G : Graph α β) (Z : Graph α' β'), cls κ₁ i G → Mnr w Z G → cls κ₁ i' Z)
    (ih₂ : ∀ {α β α' β' : Type} (G : Graph α β) (Z : Graph α' β'), cls κ₂ j G → Mnr w Z G → cls κ₂ j' Z) :
    IsExpansionOver (cls κ₁ i') (cls κ₂ j') Y := by
  classical
  obtain ⟨x₀, hx₀⟩ := hY.1.1
  -- the vertices of `Y` that carry the terminals
  have h1 : ∀ e, ∃ x y, e ∈ E(Q) → (part R φ e).Nonempty → x ∈ V(Y) ∧ y ∈ V(Y) ∧ x ≠ y ∧ s e ∈ S x ∧ t e ∈ S y := by
    intro e
    by_cases h : e ∈ E(Q) ∧ (part R φ e).Nonempty
    · obtain ⟨he, f, hf⟩ := h
      obtain ⟨f', hf', hf''⟩ := htwo e he
      obtain ⟨x, hx, y, hy, h2⟩ := terminals_split hE hm hYf hY he hf hf' hf''
      exact ⟨x, y, fun _ _ => ⟨hx, hy, h2⟩⟩
    · exact ⟨x₀, x₀, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose X T hXT using h1
  set E : Set γ := {e | e ∈ E(Q) ∧ (part R φ e).Nonempty} with hEdef
  have hXT' : ∀ e ∈ E, X e ∈ V(Y) ∧ T e ∈ V(Y) ∧ X e ≠ T e ∧ s e ∈ S (X e) ∧ t e ∈ S (T e) := fun e he => hXT e he.1 he.2
  -- every edge of `Y` belongs to some network
  have hpart : ∀ f ∈ E(Y), ∃ e ∈ E, f ∈ part R φ e := by
    intro f hf
    obtain ⟨a, b, hab⟩ := Graph.exists_isLink_of_mem_edgeSet hf
    obtain ⟨u, -, v, -, huv⟩ := hm.link ⟨f, hf⟩ a b hab
    obtain ⟨e, he, hl⟩ := (hE.isLink_iff _ _ _).1 huv
    exact ⟨e, ⟨he, f, hf, hl.edge_mem⟩, hf, hl.edge_mem⟩
  -- the terminals are not inner vertices of any network
  have hninner : ∀ e ∈ E, ∀ e' ∈ E(Q), X e ∉ inner Y R s t S e' ∧ T e ∉ inner Y R s t S e' := by
    intro e he e' he'
    obtain ⟨-, -, -, h2, h3⟩ := hXT' e he
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨h4, h5, h6⟩ := h.2 _ h2
      exact (hE.core_mem he' h4 (hE.start_mem he.1)).elim h5 h6
    · obtain ⟨h4, h5, h6⟩ := h.2 _ h3
      exact (hE.core_mem he' h4 (hE.stop_mem he.1)).elim h5 h6
  have hinner : ∀ e ∈ E(Q), ∀ e' ∈ E(Q), e ≠ e' → ∀ z ∈ inner Y R s t S e, z ∉ inner Y R s t S e' := by
    intro e he e' he' hne z hz hz'
    obtain ⟨u, hu⟩ := hm.nonempty hz.1
    obtain ⟨h4, h5, h6⟩ := hz.2 u hu
    exact (hE.common he he' hne h4 (hz'.2 u hu).1).elim h5 h6
  have hVint : ∀ e ∈ E, V(subnet Y R s t S φ e (X e) (T e)) \ {X e, T e} = inner Y R s t S e := by
    intro e he
    ext z
    refine ⟨fun h => h.1.resolve_right h.2, fun h => ⟨Or.inl h, ?_⟩⟩
    rintro (h1 | h1)
    · exact (hninner e he e he.1).1 (h1 ▸ h)
    · rw [Set.mem_singleton_iff] at h1; exact (hninner e he e he.1).2 (h1 ▸ h)
  have hle : ∀ e ∈ E, subnet Y R s t S φ e (X e) (T e) ≤ Y := fun e he => subnet_le (hXT' e he).1 (hXT' e he).2.1
  have hlink : ∀ e ∈ E, ∀ {f z z'}, f ∈ part R φ e → Y.IsLink f z z' → (subnet Y R s t S φ e (X e) (T e)).IsLink f z z' :=
    fun e he {f z z'} hf hl => subnet_link hE hm he.1 (hXT' e he).1 (hXT' e he).2.1 (hXT' e he).2.2.2.1 (hXT' e he).2.2.2.2 hf hl
  have hQ'conn : IsConn (smallCore E X T) := by
    obtain ⟨f₀, hf₀⟩ := hY.2.1
    obtain ⟨e₀, he₀, -⟩ := hpart f₀ hf₀
    refine isConn_of_center (X e₀) ⟨e₀, he₀, Or.inl rfl⟩ fun q hq => Reach.symm ?_
    have hqY : q ∈ V(Y) := by
      obtain ⟨e, he, rfl | rfl⟩ := hq
      · exact (hXT' e he).1
      · exact (hXT' e he).2.1
    refine ((hY.1.reach (hXT' e₀ he₀).1 hqY).closed (W := {z | (z ∈ V(smallCore E X T) → Reach (smallCore E X T) (X e₀) z) ∧
      ∀ e ∈ E, z ∈ inner Y R s t S e → Reach (smallCore E X T) (X e₀) (X e)}) ?_ ⟨fun _ => .refl ⟨e₀, he₀, Or.inl rfl⟩,
        fun e he h => absurd h (hninner e₀ he₀ e he.1).1⟩).1 hq
    rintro f z z' hl ⟨h2, h3⟩
    obtain ⟨e, he, hf⟩ := hpart f hl.edge_mem
    have hl' := hlink e he hf hl
    have hXTl : Reach (smallCore E X T) (X e) (T e) := .of_link (e := e) ⟨he, Or.inl ⟨rfl, rfl⟩⟩
    have h4 : Reach (smallCore E X T) (X e₀) (X e) := by
      rcases hl'.left_mem with h | rfl | h
      · exact h3 e he h
      · exact h2 ⟨e, he, Or.inl rfl⟩
      · rw [Set.mem_singleton_iff] at h; subst h
        exact (h2 ⟨e, he, Or.inr rfl⟩).trans hXTl.symm
    refine ⟨fun hz' => ?_, fun e' he' hz' => ?_⟩
    · rcases hl'.right_mem with h | rfl | h
      · obtain ⟨e', he', rfl | rfl⟩ := hz'
        · exact absurd h (hninner e' he' e he.1).1
        · exact absurd h (hninner e' he' e he.1).2
      · exact h4
      · rw [Set.mem_singleton_iff] at h; exact h ▸ h4.trans hXTl
    · by_cases hee : e' = e
      · exact hee ▸ h4
      · exfalso
        rcases hl'.right_mem with h | rfl | h
        · exact hinner e' he'.1 e he.1 hee z' hz' h
        · exact (hninner e he e' he'.1).1 hz'
        · rw [Set.mem_singleton_iff] at h; exact (hninner e he e' he'.1).2 (h ▸ hz')
  have hQ'm : Mnr w (smallCore E X T) Q := by
    have hVY : ∀ z ∈ V(smallCore E X T), z ∈ V(Y) ∧ (S z ∩ V(Q)).Nonempty := by
      rintro z ⟨e, he, rfl | rfl⟩
      · exact ⟨(hXT' e he).1, _, (hXT' e he).2.2.2.1, hE.start_mem he.1⟩
      · exact ⟨(hXT' e he).2.1, _, (hXT' e he).2.2.2.2, hE.stop_mem he.1⟩
    refine ⟨⟨fun e z hl => ?_⟩, fun z => S z ∩ V(Q), fun e => e, ⟨fun _ _ => Set.inter_subset_right, fun z hz => ?_,
      fun z hz z' hz' hne => ?_, Subtype.val_injective, fun e z z' hl => ?_⟩, fun h z hz => ?_⟩
    · rw [Graph.isLink_self_iff.symm] at hl
      obtain ⟨he, h | h⟩ := hl
      · exact (hXT' e he).2.2.1 (h.1.symm.trans h.2)
      · exact (hXT' e he).2.2.1 (h.2.symm.trans h.1)
    · exact hE.conn_core (hm.conn z (hVY z hz).1) (hVY z hz).2
    · exact (hm.disj z (hVY z hz).1 z' (hVY z' hz').1 hne).mono Set.inter_subset_left Set.inter_subset_left
    · obtain ⟨he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hl
      · exact ⟨_, ⟨(hXT' e he).2.2.2.1, hE.start_mem he.1⟩, _, ⟨(hXT' e he).2.2.2.2, hE.stop_mem he.1⟩, hE.ends e he.1⟩
      · exact ⟨_, ⟨(hXT' e he).2.2.2.2, hE.stop_mem he.1⟩, _, ⟨(hXT' e he).2.2.2.1, hE.start_mem he.1⟩, (hE.ends e he.1).symm⟩
    · exact (hw h z (hVY z hz).1).anti Set.inter_subset_left
  refine ⟨γ, smallCore E X T, fun e => subnet Y R s t S φ e (X e) (T e), X, T, hQ'm.finite hQ, hQ'conn, ih₁ _ _ hQi hQ'm,
    ⟨fun e he => ⟨he, Or.inl ⟨rfl, rfl⟩⟩, fun e he => ?_, fun e he => ?_, fun e he e' he' hne => ?_, fun e he e' he' hne => ?_, ?_,
      fun f z z' => ?_⟩, fun e he p hp => ?_⟩
  · obtain ⟨h2, h3, h4, h5, h6⟩ := hXT' e he
    exact ⟨hYf.mono (hle e he), subnet_conn hE hm hYf hY he.1 h2 h3 h4 h5 h6 he.2, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), h4⟩
  · rw [hVint e he, Set.disjoint_left]
    rintro z hz ⟨e', he', rfl | rfl⟩
    · exact (hninner e' he' e he.1).1 hz
    · exact (hninner e' he' e he.1).2 hz
  · rw [hVint e he, hVint e' he', Set.disjoint_left]
    exact hinner e he.1 e' he'.1 hne
  · rw [Set.disjoint_left]
    intro f hf hf'
    obtain ⟨_, _, hl⟩ := Graph.exists_isLink_of_mem_edgeSet hf
    obtain ⟨_, _, hl'⟩ := Graph.exists_isLink_of_mem_edgeSet hf'
    obtain ⟨h2, h3⟩ := hl.1.1
    obtain ⟨_, h4⟩ := hl'.1.1
    exact Set.disjoint_left.1 (hE.edges e he.1 e' he'.1 hne) h3 h4
  · ext z
    constructor
    · intro hz
      obtain ⟨f, z', hl⟩ := hY.exists_link hz
      obtain ⟨e, he, hf⟩ := hpart f hl.edge_mem
      exact Or.inr (Set.mem_biUnion (show e ∈ E(smallCore E X T) from he) (hlink e he hf hl).left_mem)
    · rintro (⟨e, he, rfl | rfl⟩ | hz)
      · exact (hXT' e he).1
      · exact (hXT' e he).2.1
      · obtain ⟨e, he, hz⟩ := Set.mem_iUnion₂.1 hz
        exact (hle e he).vertexSet_mono hz
  · constructor
    · intro hl
      obtain ⟨e, he, hf⟩ := hpart f hl.edge_mem
      exact ⟨e, he, hlink e he hf hl⟩
    · rintro ⟨e, he, hl⟩; exact hl.mono (hle e he)
  · obtain ⟨h2, h3, h4, h5, h6⟩ := hXT' e he
    have hnet := hE.network e he.1
    obtain ⟨ψ, hψ⟩ := subnet_model hE hm he.1 h2 h3 h4 h5 h6 hB ⟨hnet.2.2.1, hnet.2.2.2.1⟩
    have hLs : (subnet Y R s t S φ e (X e) (T e)).Loopless := (hYf.mono (hle e he)).2.2
    obtain ⟨q, hq, h7⟩ := hψ.terminal₁ (w := w) hLs (fun h z hz => (hw h z ((hle e he).vertexSet_mono hz)).anti Set.inter_subset_left)
      (Or.inr (Or.inl rfl)) ⟨h5, hnet.2.2.1⟩ ⟨h6, hnet.2.2.2.1⟩ hp.1
    exact ih₂ _ _ (had e he.1 q hq) h7

/-! ### The main statement -/

/-- A graph with a model of type `w` in a graph of level `k` has level `w * k`. -/
theorem minor_level (hw : w = 1 ∨ w = 2) : ∀ (k : ℕ) (b : Bool) {α β α' β' : Type} (G : Graph α β) (Z : Graph α' β'),
    cls b k G → Mnr w Z G → cls b (w * k) Z := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro b α β α' β' G Z hG hZm
    cases k with
    | zero => exact cls_zero_minor hG hZm
    | succ k =>
      have hZ := hZm.finite (cls_fin hG)
      obtain ⟨m, hm⟩ : ∃ m, w * (k + 1) = m + 1 := ⟨w * (k + 1) - 1, by rcases hw with rfl | rfl <;> omega⟩
      rw [hm]
      refine cls_of_blocks hZ fun Y hYb => ?_
      have hY := hYb.nonsep
      have hYf := hZ.mono hYb.le
      obtain ⟨B, hB, hYB⟩ := exists_block_minor (cls_fin hG) hY (hZm.sub hYb.le)
      have hBf := (cls_fin hG).mono hB.le
      have hYB' := hYB
      obtain ⟨hL, S, φ, h1, h2⟩ := hYB
      rw [cls_succ] at hG
      rcases hG.2 B hB with h3 | ⟨i, j, b₁, b₂, hij, hr, γ, Q, R, s, t, hQf, hQc, hQi, hE, had⟩
      · exact cls_mono (by rcases hw with rfl | rfl <;> omega) (ih k (by omega) b B Y h3 hYB')
      by_cases hone : ∃ e ∈ E(Q), ∀ f ∈ E(Y), f ∈ part R φ e
      · obtain ⟨e, he, hall⟩ := hone
        have hnet := hE.network e he
        have hmeet : ∀ z ∈ V(Y), (S z ∩ V(R e)).Nonempty := by
          intro z hz
          obtain ⟨f, z', hl⟩ := hY.exists_link hz
          obtain ⟨x, hx, -⟩ := part_link hE h1 he (hall f hl.edge_mem) hl
          exact ⟨x, hx⟩
        by_cases hboth : ∃ z ∈ V(Y), s e ∈ S z ∧ t e ∈ S z
        · -- one branch set contains both terminals
          obtain ⟨z, hz, hsz, htz⟩ := hboth
          have hw2 : w = 2 := hw.resolve_left fun h => hnet.2.2.2.2 (h2 h z hz hsz htz)
          obtain ⟨f, z', hl⟩ := hY.exists_link hz
          refine hr.net_le (cls_mono (k := w * j + 1 + 1) (by rw [← hm]; subst hw2; omega)
            (one_edge_core' hYf hY hz hl.right_mem (hYf.ne hl) fun p hp => ?_))
          refine net_minor (w := w) hnet (had e he) (fun G Z => ih j (by omega) b₂ G Z) ?_
          have hle : Y.deleteVerts {v | v ∈ walkSupport z p} ≤ Y := Graph.deleteVerts_le
          have hnz : ∀ u ∈ V(Y.deleteVerts {v | v ∈ walkSupport z p}), u ∈ V(Y) ∧ u ≠ z := fun u hu => by
            rw [mem_deleteVerts] at hu
            exact ⟨hu.1, fun h => hu.2 (h ▸ start_mem_walkSupport)⟩
          refine ⟨Graph.Loopless.anti hle, fun u => S u ∩ V(R e), _, h1.restrict hle (fun _ _ => Set.inter_subset_left)
            (fun _ _ => Set.inter_subset_right) (fun u hu => ?_) (fun f hf u v hl => ?_), fun h => absurd h (by omega)⟩
          · obtain ⟨hu1, hu2⟩ := hnz u hu
            exact hE.conn_net hBf he (h1.conn u hu1) (fun h => Set.disjoint_left.1 (h1.disj u hu1 z hz hu2) h.1 hsz) (hmeet u hu1)
          · exact part_link hE h1 he (hall f hf) (hl.mono hle)
        · push Not at hboth
          refine hr.net_le (cls_mono (k := w * j + 1) (by rw [← hm]; rcases hw with rfl | rfl <;> omega)
            (net_minor (w := w) hnet (had e he) (fun G Z => ih j (by omega) b₂ G Z) ?_))
          refine ⟨hL, fun u => S u ∩ V(R e), _, h1.restrict le_rfl (fun _ _ => Set.inter_subset_left)
            (fun _ _ => Set.inter_subset_right) (fun u hu => ?_) (fun f hf u v hl => ?_),
            fun h u hu => (h2 h u hu).anti Set.inter_subset_left⟩
          · exact hE.conn_net hBf he (h1.conn u hu) (fun h => hboth u hu h.1 h.2) (hmeet u hu)
          · exact part_link hE h1 he (hall f hf) hl
      · push Not at hone
        rw [cls_succ]
        refine ⟨hYf, fun D hD => Or.inr ⟨w * i, w * j, b₁, b₂, ?_, hr, ?_⟩⟩
        · rw [← hm]
          rcases hw with rfl | rfl <;> omega
        · rw [hD.eq_self hY]
          exact expansion_of_two hE hBf hQf h1 h2 hYf hY hone hQi had (fun G Z => ih i (by omega) b₁ G Z)
            (fun G Z => ih j (by omega) b₂ G Z)

/-- The classes contain the subgraphs of their members. -/
theorem cls_sub {b : Bool} {k : ℕ} {G H : Graph α β} (h : cls b k G) (hle : H ≤ G) : cls b k H := by
  have := (cls_fin h).2.2
  have h1 := minor_level (Or.inl rfl) k b G H h (Mnr.of_le hle)
  rwa [one_mul] at h1

/-- Part (II)(a), first sentence. For every `k ≥ 0` the classes `𝒰_k` and `𝒱_k` contain every subgraph of each of their members,
every minor of a graph in `𝒰_k` is in `𝒰_(2k)`, and every minor of a graph in `𝒱_k` is in `𝒱_(2k)`. -/
theorem classes_subgraphs_and_minors
    (k : ℕ) {α β : Type} (G : Graph α β) :
    (∀ H : Graph α β, H ≤ G → (classU k G → classU k H) ∧ (classV k G → classV k H)) ∧
      ∀ (α' β' : Type) (Z : Graph α' β'), IsMinor Z G →
        (classU k G → classU (2 * k) Z) ∧ (classV k G → classV (2 * k) Z) :=
  ⟨fun _ hle => ⟨fun h => cls_sub (b := false) h hle, fun h => cls_sub (b := true) h hle⟩,
    fun _ _ Z hZ => ⟨fun h => minor_level (Or.inr rfl) k false G Z h (isMinor_iff.1 hZ),
      fun h => minor_level (Or.inr rfl) k true G Z h (isMinor_iff.1 hZ)⟩⟩

end SpanningTreesIsometricSubgraphsNetwork
