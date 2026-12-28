/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import SpanningTreesIsometricSubgraphsNetwork.Blocks

/-!
# Minor models

`IsModel Z G S φ` says that the branch sets `S` and the edges `φ` represent `Z` inside `G`. The relation `Mnr w Z G` is
`IsMinor Z G` for `w ≠ 1`, and for `w = 1` the branch sets are single vertices, so that `Z` is isomorphic to a subgraph
of `G`. Both relations are treated together. If `G` is finite and loopless, a nonseparable minor of `G` is a minor of
a block of `G`, and the graphs whose simplification is a forest are closed under minors.
-/

@[expose] public section

open scoped Graph

noncomputable section

namespace SpanningTreesIsometricSubgraphsNetwork

variable {α β α' β' α'' β'' : Type} {G R : Graph α β} {Z Y : Graph α' β'} {X : Graph α'' β''} {w : ℕ}

/-- The sets `S z` and the edges `φ e` represent the graph `Z` in `G`. -/
structure IsModel (Z : Graph α' β') (G : Graph α β) (S : α' → Set α) (φ : E(Z) → β) : Prop where
  sub : ∀ z ∈ V(Z), S z ⊆ V(G)
  conn : ∀ z ∈ V(Z), IsConn (G.induce (S z))
  disj : ∀ z ∈ V(Z), ∀ z' ∈ V(Z), z ≠ z' → Disjoint (S z) (S z')
  inj : Function.Injective φ
  link : ∀ (e : E(Z)) (z z' : α'), Z.IsLink e z z' → ∃ x ∈ S z, ∃ y ∈ S z', G.IsLink (φ e) x y

/-- `Z` has a model in `G`, and for `w = 1` one whose branch sets have at most one element. -/
def Mnr (w : ℕ) (Z : Graph α' β') (G : Graph α β) : Prop :=
  Z.Loopless ∧ ∃ (S : α' → Set α) (φ : E(Z) → β), IsModel Z G S φ ∧ (w = 1 → ∀ z ∈ V(Z), (S z).Subsingleton)

theorem isMinor_iff : IsMinor Z G ↔ Mnr 2 Z G :=
  ⟨fun ⟨h, S, φ, h1, h2, h3, h4⟩ => ⟨h, S, φ, ⟨fun z hz => (h1 z hz).1, fun z hz => (h1 z hz).2, h2, h3, h4⟩, fun h => by omega⟩,
    fun ⟨h, S, φ, h1, _⟩ => ⟨h, S, φ, fun z hz => ⟨h1.sub z hz, h1.conn z hz⟩, h1.disj, h1.inj, h1.link⟩⟩

theorem Mnr.isMinor (h : Mnr w Z G) : IsMinor Z G :=
  isMinor_iff.2 ⟨h.1, h.2.choose, h.2.choose_spec.choose, h.2.choose_spec.choose_spec.1, fun h => by omega⟩

theorem Mnr.weaken (h : Mnr 1 Z G) : Mnr w Z G := by
  obtain ⟨h, S, φ, h1, h2⟩ := h; exact ⟨h, S, φ, h1, fun _ => h2 rfl⟩

theorem IsModel.nonempty {S : α' → Set α} {φ : E(Z) → β} (h : IsModel Z G S φ) {z : α'} (hz : z ∈ V(Z)) : (S z).Nonempty :=
  (h.conn z hz).1

/-- A model of a subgraph inside smaller branch sets. -/
theorem IsModel.restrict {S : α' → Set α} {φ : E(Y) → β} (h : IsModel Y G S φ) (hZ : Z ≤ Y) {S' : α' → Set α}
    (h1 : ∀ z ∈ V(Z), S' z ⊆ S z) (h2 : ∀ z ∈ V(Z), S' z ⊆ V(R)) (h3 : ∀ z ∈ V(Z), IsConn (R.induce (S' z)))
    (h4 : ∀ (e : β') (he : e ∈ E(Y)) z z', Z.IsLink e z z' → ∃ x ∈ S' z, ∃ y ∈ S' z', R.IsLink (φ ⟨e, he⟩) x y) :
    IsModel Z R S' (fun e => φ ⟨e, hZ.edgeSet_mono e.2⟩) where
  sub := h2
  conn := h3
  disj z hz z' hz' hne := (h.disj z (hZ.vertexSet_mono hz) z' (hZ.vertexSet_mono hz') hne).mono (h1 z hz) (h1 z' hz')
  inj e f hef := by
    have := h.inj hef
    exact Subtype.ext (congrArg (fun a : E(Y) => (a : β')) this)
  link e z z' hl := h4 e _ z z' hl

theorem IsModel.mono {S : α' → Set α} {φ : E(Y) → β} (h : IsModel Y R S φ) (hle : R ≤ G) : IsModel Y G S φ where
  sub z hz := (h.sub z hz).trans hle.vertexSet_mono
  conn z hz := (h.conn z hz).mono ⟨subset_rfl, fun _ _ _ hl => ⟨hl.1.mono hle, hl.2⟩⟩ subset_rfl
  disj := h.disj
  inj := h.inj
  link e z z' hl := by
    obtain ⟨x, hx, y, hy, h1⟩ := h.link e z z' hl
    exact ⟨x, hx, y, hy, h1.mono hle⟩

theorem Mnr.mono (h : Mnr w Z R) (hle : R ≤ G) : Mnr w Z G := by
  obtain ⟨h, S, φ, h1, h2⟩ := h; exact ⟨h, S, φ, h1.mono hle, h2⟩

theorem Mnr.sub (h : Mnr w Y G) (hZ : Z ≤ Y) : Mnr w Z G := by
  obtain ⟨h, S, φ, h1, h2⟩ := h
  have := h
  refine ⟨Graph.Loopless.anti hZ, S, _, h1.restrict hZ (fun _ _ => subset_rfl) (fun z hz => h1.sub z (hZ.vertexSet_mono hz))
    (fun z hz => h1.conn z (hZ.vertexSet_mono hz)) (fun e he z z' hl => h1.link ⟨e, he⟩ z z' (hl.mono hZ)),
    fun hw z hz => h2 hw z (hZ.vertexSet_mono hz)⟩

theorem conn_singleton {x : α} : IsConn (G.induce {x}) := by
  refine isConn_of_center x rfl fun y hy => ?_
  have : y = x := hy
  rw [this]; exact .refl rfl

/-- A subgraph is a minor with single vertices as branch sets. -/
theorem Mnr.of_le [G.Loopless] (h : R ≤ G) : Mnr w R G := by
  refine Mnr.weaken ⟨Graph.Loopless.anti h, fun z => {z}, fun e => e, ⟨fun z hz => ?_, fun z hz => conn_singleton, ?_, ?_, ?_⟩,
    fun _ z _ => Set.subsingleton_singleton⟩
  · rw [Set.singleton_subset_iff]; exact h.vertexSet_mono hz
  · intro z _ z' _ hne; simpa using hne
  · exact Subtype.val_injective
  · exact fun e z z' hl => ⟨z, rfl, z', rfl, hl.mono h⟩

theorem Mnr.finite (h : Mnr w Z G) (hG : IsFiniteLoopless G) : IsFiniteLoopless Z := by
  obtain ⟨h, S, φ, h1, -⟩ := h
  refine ⟨?_, ?_, h⟩
  · have h2 : ∀ z : V(Z), ∃ x, x ∈ S z := fun z => h1.nonempty z.2
    choose r hr using h2
    have : Finite V(G) := hG.1
    have h3 : Function.Injective fun z : V(Z) => (⟨r z, h1.sub z z.2 (hr z)⟩ : V(G)) := by
      intro z z' hzz
      by_contra hne
      have h4 : r z = r z' := congrArg Subtype.val hzz
      exact Set.disjoint_left.1 (h1.disj z z.2 z' z'.2 fun h => hne (Subtype.ext h)) (hr z) (h4 ▸ hr z')
    exact Finite.of_injective _ h3
  · have : Finite E(G) := hG.2.1
    have h2 : ∀ e : E(Z), φ e ∈ E(G) := fun e => by
      obtain ⟨z, z', hl⟩ := Graph.exists_isLink_of_mem_edgeSet e.2
      obtain ⟨_, _, _, _, h3⟩ := h1.link e z z' hl
      exact h3.edge_mem
    exact Finite.of_injective (fun e : E(Z) => (⟨φ e, h2 e⟩ : E(G))) fun e f h => h1.inj (congrArg Subtype.val h)

/-- Walks lift to a model: any vertex of the first branch set reaches any vertex of the last one inside the branch sets
that the walk visits. -/
theorem IsModel.lift {S : α' → Set α} {φ : E(Z) → β} (h : IsModel Z G S φ) {z z' : α'} {p : List (β' × α')}
    (hp : IsWalk Z z p z') {x y : α} (hx : x ∈ S z) (hy : y ∈ S z') :
    Reach (G.induce (⋃ v ∈ {v | v ∈ walkSupport z p}, S v)) x y := by
  induction p generalizing z x with
  | nil =>
    obtain ⟨hz, rfl⟩ := hp
    refine ((h.conn z hz).reach hx hy).mono (induce_mono fun a ha => ?_)
    exact Set.mem_biUnion (show z ∈ {v | v ∈ walkSupport z []} from start_mem_walkSupport) ha
  | cons a p ih =>
    obtain ⟨u, hu, v, hv, hl⟩ := h.link ⟨a.1, hp.1.edge_mem⟩ z a.2 hp.1
    have h1 : ∀ b, b = z ∨ b ∈ walkSupport a.2 p → S b ⊆ ⋃ v ∈ {v | v ∈ walkSupport z (a :: p)}, S v := fun b hb =>
      Set.subset_biUnion_of_mem (u := S) (show b ∈ {v | v ∈ walkSupport z (a :: p)} by
        rw [Set.mem_ofPred_eq, walkSupport_cons, List.mem_cons]; exact hb)
    have h2 := h1 z (Or.inl rfl)
    refine (((h.conn z hp.1.left_mem).reach hx hu).mono (induce_mono h2)).trans
      ((Reach.of_link (induce_link.2 ⟨hl, h2 hu, h1 a.2 (Or.inr start_mem_walkSupport) hv⟩)).trans ((ih hp.2 hv).mono (induce_mono ?_)))
    exact Set.iUnion₂_subset fun b hb => h1 b (Or.inr hb)

theorem IsModel.reach {S : α' → Set α} {φ : E(Z) → β} (h : IsModel Z G S φ) {z z' : α'} (hr : Reach Z z z') {x y : α}
    (hx : x ∈ S z) (hy : y ∈ S z') : Reach (G.induce (⋃ v ∈ V(Z), S v)) x y := by
  obtain ⟨p, hp⟩ := hr
  refine (h.lift hp hx hy).mono (induce_mono (Set.iUnion₂_subset fun b hb => ?_))
  exact Set.subset_biUnion_of_mem (u := S) (hp.support_mem hb)

/-- Minors of minors are minors. -/
theorem Mnr.trans (h : Mnr w X Z) (h' : Mnr w Z G) : Mnr w X G := by
  obtain ⟨hX, S, φ, h1, h2⟩ := h
  obtain ⟨-, S', φ', h1', h2'⟩ := h'
  have hφ : ∀ e : E(X), φ e ∈ E(Z) := fun e => by
    obtain ⟨z, z', hl⟩ := Graph.exists_isLink_of_mem_edgeSet e.2
    obtain ⟨_, _, _, _, h3⟩ := h1.link e z z' hl
    exact h3.edge_mem
  refine ⟨hX, fun x => ⋃ z ∈ S x, S' z, fun e => φ' ⟨φ e, hφ e⟩, ⟨fun x hx => ?_, fun x hx => ?_, fun x hx y hy hne => ?_,
    fun e f hef => ?_, fun e x y hl => ?_⟩, fun hw x hx => ?_⟩
  · exact Set.iUnion₂_subset fun z hz => h1'.sub z (h1.sub x hx hz)
  · have h3 : IsModel (Z.induce (S x)) G S' (fun e => φ' ⟨e, (induce_le_of (h1.sub x hx)).edgeSet_mono e.2⟩) :=
      h1'.restrict (induce_le_of (h1.sub x hx)) (fun _ _ => subset_rfl) (fun z hz => h1'.sub z (h1.sub x hx hz))
        (fun z hz => h1'.conn z (h1.sub x hx hz)) fun e he z z' hl => h1'.link ⟨e, he⟩ z z' hl.1
    obtain ⟨z, hz⟩ := h1.nonempty hx
    obtain ⟨a, ha⟩ := h1'.nonempty (h1.sub x hx hz)
    refine ⟨⟨a, Set.mem_biUnion hz ha⟩, fun b hb c hc => ?_⟩
    obtain ⟨u, hu, hb⟩ := Set.mem_iUnion₂.1 hb
    obtain ⟨v, hv, hc⟩ := Set.mem_iUnion₂.1 hc
    exact h3.reach ((h1.conn x hx).reach hu hv) hb hc
  · rw [Set.disjoint_left]
    intro a ha hb
    obtain ⟨u, hu, ha⟩ := Set.mem_iUnion₂.1 ha
    obtain ⟨v, hv, hb⟩ := Set.mem_iUnion₂.1 hb
    have huv : u ≠ v := fun h => Set.disjoint_left.1 (h1.disj x hx y hy hne) hu (h ▸ hv)
    exact Set.disjoint_left.1 (h1'.disj u (h1.sub x hx hu) v (h1.sub y hy hv) huv) ha hb
  · exact h1.inj (congrArg Subtype.val (h1'.inj hef))
  · obtain ⟨u, hu, v, hv, hl'⟩ := h1.link e x y hl
    obtain ⟨a, ha, b, hb, hl''⟩ := h1'.link ⟨φ e, hφ e⟩ u v hl'
    exact ⟨a, Set.mem_biUnion hu ha, b, Set.mem_biUnion hv hb, hl''⟩
  · intro a ha b hb
    obtain ⟨u, hu, ha⟩ := Set.mem_iUnion₂.1 ha
    obtain ⟨v, hv, hb⟩ := Set.mem_iUnion₂.1 hb
    obtain rfl := h2 hw x hx hu hv
    exact h2' hw u (h1.sub x hx hu) ha hb

/-! ### Nonseparable minors -/

theorem Split.link₁ {G₁ G₂ : Graph α β} {c : α} (hG : IsFiniteLoopless G) (h : Split G G₁ G₂ c) {e : β} {u v : α}
    (hl : G.IsLink e u v) (hu : u ∈ V(G₁)) (hv : v ∈ V(G₁)) : G₁.IsLink e u v := by
  rcases h.cover e u v hl with h7 | h7
  · exact h7
  · exact absurd ((h.inter u hu h7.left_mem).trans (h.inter v hv h7.right_mem).symm) (hG.ne hl)

theorem Split.exit {G₁ G₂ : Graph α β} {c : α} (h : Split G G₁ G₂ c) {e : β} {u v : α}
    (hl : G.IsLink e u v) (hu : u ∈ V(G₁)) (hv : v ∉ V(G₁)) : u = c :=
  h.inter u hu ((h.cover e u v hl).resolve_left fun h7 => hv h7.right_mem).left_mem

/-- A connected set of vertices that meets one side has a connected intersection with this side. -/
theorem Split.conn_inter {G₁ G₂ : Graph α β} {c : α} (hG : IsFiniteLoopless G) (h : Split G G₁ G₂ c) {S : Set α}
    (hS : IsConn (G.induce S)) (hne : (S ∩ V(G₁)).Nonempty) : IsConn (G₁.induce (S ∩ V(G₁))) := by
  refine ⟨hne, fun x hx y hy => ?_⟩
  have key := (hS.reach hx.1 hy.1).closed (W := {v | (v ∈ V(G₁) → Reach (G₁.induce (S ∩ V(G₁))) x v) ∧
    (v ∉ V(G₁) → Reach (G₁.induce (S ∩ V(G₁))) x c)}) ?_ ⟨fun _ => .refl hx, fun h => absurd hx.2 h⟩
  · exact key.1 hy.2
  · rintro e u v hl ⟨h1, h2⟩
    by_cases hu : u ∈ V(G₁)
    · by_cases hv : v ∈ V(G₁)
      · exact ⟨fun _ => (h1 hu).trans (.of_link ⟨h.link₁ hG hl.1 hu hv, ⟨hl.2.1, hu⟩, hl.2.2, hv⟩), fun h => absurd hv h⟩
      · exact ⟨fun h => absurd h hv, fun _ => h.exit hl.1 hu hv ▸ h1 hu⟩
    · by_cases hv : v ∈ V(G₁)
      · exact ⟨fun _ => (h.exit hl.1.symm hv hu).symm ▸ h2 hu, fun h => absurd hv h⟩
      · exact ⟨fun h => absurd h hv, fun _ => h2 hu⟩

/-- A nonseparable graph with a model in `G` has a model in one side of a split of `G`. -/
theorem Split.model_side {G₁ G₂ : Graph α β} {c : α} (hG : IsFiniteLoopless G) (h : Split G G₁ G₂ c)
    (hZ : IsNonseparable Z) (hm : Mnr w Z G) : Mnr w Z G₁ ∨ Mnr w Z G₂ := by
  obtain ⟨hL, S, φ, h1, h2⟩ := hm
  have hZf : IsFiniteLoopless Z := Mnr.finite ⟨hL, S, φ, h1, h2⟩ hG
  -- `H` is `Z` without the vertex whose branch set contains `c`, if there is one
  obtain ⟨H, hHZ, hH, hcH, hH'⟩ : ∃ H, H ≤ Z ∧ IsConn H ∧ (∀ z ∈ V(H), c ∉ S z) ∧
      ∀ e z z', Z.IsLink e z z' → z ∈ V(H) ∨ z' ∈ V(H) := by
    by_cases hc : ∃ z ∈ V(Z), c ∈ S z
    · obtain ⟨z, hz, hc⟩ := hc
      refine ⟨Z.deleteVerts {z}, Graph.deleteVerts_le, hZ.2.2 z hz, fun z' hz' hc' => ?_, fun e u v hl => ?_⟩
      · rw [mem_deleteVerts] at hz'
        exact Set.disjoint_left.1 (h1.disj z hz z' hz'.1 (Ne.symm hz'.2)) hc hc'
      · by_cases hu : u = z
        · exact Or.inr (mem_deleteVerts.2 ⟨hl.right_mem, fun hv => hZf.ne hl (hu.trans hv.symm)⟩)
        · exact Or.inl (mem_deleteVerts.2 ⟨hl.left_mem, hu⟩)
    · push Not at hc
      exact ⟨Z, le_rfl, hZ.1, hc, fun e u v hl => Or.inl hl.left_mem⟩
  -- a branch set without `c` lies on one side
  have hside : ∀ G₁ G₂, Split G G₁ G₂ c → ∀ z ∈ V(H), ∀ x ∈ S z, x ∈ V(G₁) → S z ⊆ V(G₁) := by
    intro G₁ G₂ h z hz x hx hx1 a ha
    by_contra ha1
    obtain ⟨e, u, v, hl, hu, hv⟩ := (h1.conn z (hHZ.vertexSet_mono hz)).exists_exit (W := V(G₁)) hx hx1 ha ha1
    exact hcH z hz (h.exit hl.1 hu hv ▸ hl.2.1)
  have key : ∀ G₁ G₂, Split G G₁ G₂ c → (∃ z ∈ V(H), ∃ x ∈ S z, x ∈ V(G₁)) → Mnr w Z G₁ := by
    rintro G₁ G₂ h ⟨z₁, hz₁, x₁, hx₁, hx₁'⟩
    have h3 : ∀ z ∈ V(H), S z ⊆ V(G₁) := by
      intro z hz
      refine (hH.reach hz₁ hz).closed (W := {z | z ∈ V(H) ∧ S z ⊆ V(G₁)}) ?_ ⟨hz₁, hside _ _ h z₁ hz₁ x₁ hx₁ hx₁'⟩ |>.2
      rintro e u v hl ⟨hu, hu'⟩
      obtain ⟨x, hx, y, hy, hxy⟩ := h1.link ⟨e, hHZ.edgeSet_mono hl.edge_mem⟩ u v (hl.mono hHZ)
      refine ⟨hl.right_mem, hside _ _ h v hl.right_mem y hy ?_⟩
      by_contra hy'
      exact hcH u hu (h.exit hxy (hu' hx) hy' ▸ hx)
    -- both ends of every edge of the model are on the side
    have h4 : ∀ (e : E(Z)) z z', Z.IsLink e z z' → ∃ x ∈ S z ∩ V(G₁), ∃ y ∈ S z' ∩ V(G₁), G₁.IsLink (φ e) x y := by
      have h5 : ∀ (e : E(Z)) z z', Z.IsLink e z z' → z ∈ V(H) →
          ∃ x ∈ S z ∩ V(G₁), ∃ y ∈ S z' ∩ V(G₁), G₁.IsLink (φ e) x y := by
        intro e z z' hl hz
        obtain ⟨x, hx, y, hy, hxy⟩ := h1.link e z z' hl
        have hx1 := h3 z hz hx
        have hy1 : y ∈ V(G₁) := by
          by_contra hy'
          exact hcH z hz (h.exit hxy hx1 hy' ▸ hx)
        exact ⟨x, ⟨hx, hx1⟩, y, ⟨hy, hy1⟩, h.link₁ hG hxy hx1 hy1⟩
      intro e z z' hl
      rcases hH' e z z' hl with hz | hz
      · exact h5 e z z' hl hz
      · obtain ⟨x, hx, y, hy, hxy⟩ := h5 e z' z hl.symm hz
        exact ⟨y, hy, x, hx, hxy.symm⟩
    refine ⟨hL, fun z => S z ∩ V(G₁), _, h1.restrict le_rfl (fun _ _ => Set.inter_subset_left)
      (fun _ _ => Set.inter_subset_right) (fun z hz => ?_) (fun e he z z' hl => h4 ⟨e, he⟩ z z' hl),
      fun hw z hz => (h2 hw z hz).anti Set.inter_subset_left⟩
    refine h.conn_inter hG (h1.conn z hz) ?_
    obtain ⟨e, z', hl⟩ := hZ.exists_link hz
    obtain ⟨x, hx, -⟩ := h4 ⟨e, hl.edge_mem⟩ z z' hl
    exact ⟨x, hx⟩
  obtain ⟨z, hz⟩ := hH.1
  obtain ⟨x, hx⟩ := h1.nonempty (hHZ.vertexSet_mono hz)
  rcases h.verts x (h1.sub z (hHZ.vertexSet_mono hz) hx) with hx1 | hx1
  · exact Or.inl (key _ _ h ⟨z, hz, x, hx, hx1⟩)
  · exact Or.inr (key _ _ h.symm ⟨z, hz, x, hx, hx1⟩)

/-- A nonseparable minor of `G` is a minor of a block of `G`. -/
theorem exists_block_minor (hG : IsFiniteLoopless G) (hZ : IsNonseparable Z) (hm : Mnr w Z G) :
    ∃ B, IsBlock B G ∧ Mnr w Z B := by
  induction hn : V(G).ncard using Nat.strong_induction_on generalizing G with
  | _ n ih =>
    by_cases h : IsNonseparable G
    · exact ⟨G, isBlock_self h, hm⟩
    · have hE : E(G).Nonempty := by
        obtain ⟨-, S, φ, h1, -⟩ := hm
        obtain ⟨e, he⟩ := hZ.2.1
        obtain ⟨z, z', hl⟩ := Graph.exists_isLink_of_mem_edgeSet he
        obtain ⟨x, -, y, -, hxy⟩ := h1.link ⟨e, he⟩ z z' hl
        exact ⟨_, hxy.edge_mem⟩
      obtain ⟨G₁, G₂, c, hs, -⟩ := exists_split hG hE h
      rcases hs.model_side hG hZ hm with h1 | h1
      · obtain ⟨B, hB, hKB⟩ := ih _ (hn ▸ hs.lt₁) (hG.mono hs.le₁) h1 rfl
        exact ⟨B, hs.isBlock hG hB, hKB⟩
      · obtain ⟨B, hB, hKB⟩ := ih _ (hn ▸ hs.lt₂) (hG.mono hs.le₂) h1 rfl
        exact ⟨B, hs.symm.isBlock hG hB, hKB⟩

/-! ### Forests -/

/-- The simplification is a forest exactly when every class of parallel edges is a cut. -/
theorem acyclic_iff (hG : IsFiniteLoopless G) : G.toSimpleGraph.IsAcyclic ↔
    ∀ e x y, G.IsLink e x y → ¬ Reach (G.deleteEdges {f | G.IsLink f x y}) x y := by
  have : G.Loopless := hG.2.2
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  -- walks in the two settings
  have key : ∀ x y : V(G), Reach (G.deleteEdges {f | G.IsLink f x y}) (x : α) y ↔
      (G.toSimpleGraph.deleteEdges {s(x, y)}).Reachable x y := by
    intro x y
    constructor
    · intro h
      have h1 := h.closed (W := {v | ∃ hv : v ∈ V(G), (G.toSimpleGraph.deleteEdges {s(x, y)}).Reachable x ⟨v, hv⟩}) ?_
        ⟨x.2, .refl _⟩
      · exact h1.choose_spec
      · rintro e u v hl ⟨hu, h2⟩
        have hl' : G.IsLink e u v ∧ e ∉ {f | G.IsLink f x y} := Graph.deleteEdges_isLink .. ▸ hl
        refine ⟨hl'.1.right_mem, h2.trans (SimpleGraph.Adj.reachable ?_)⟩
        rw [SimpleGraph.deleteEdges_adj, Graph.toSimpleGraph_adj_iff]
        refine ⟨⟨e, hl'.1⟩, fun h3 => hl'.2 ?_⟩
        rw [Set.mem_singleton_iff, Sym2.eq_iff] at h3
        rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · rw [← h3, ← h4]; exact hl'.1
        · rw [← h3, ← h4]; exact hl'.1.symm
    · rintro ⟨p⟩
      have : ∀ {u v : V(G)}, (G.toSimpleGraph.deleteEdges {s(x, y)}).Walk u v →
          Reach (G.deleteEdges {f | G.IsLink f x y}) (u : α) v := by
        intro u v p
        induction p with
        | nil => rename_i u; exact .refl u.2
        | cons h _ ih =>
          rename_i u v w
          rw [SimpleGraph.deleteEdges_adj, Graph.toSimpleGraph_adj_iff] at h
          obtain ⟨⟨e, he⟩, h2⟩ := h
          refine Reach.trans (.of_link (e := e) ?_) ih
          rw [Graph.deleteEdges_isLink]
          refine ⟨he, fun h3 => h2 ?_⟩
          rw [Set.mem_singleton_iff, Sym2.eq_iff]
          rcases he.eq_and_eq_or_eq_and_eq h3 with ⟨h4, h5⟩ | ⟨h4, h5⟩
          · exact Or.inl ⟨Subtype.ext h4, Subtype.ext h5⟩
          · exact Or.inr ⟨Subtype.ext h4, Subtype.ext h5⟩
      exact this p
  constructor
  · intro h e x y hl hr
    refine SimpleGraph.isBridge_iff.1 (@h ⟨x, hl.left_mem⟩ ⟨y, hl.right_mem⟩ ?_) ((key _ _).1 hr)
    rw [Graph.toSimpleGraph_adj_iff]; exact ⟨e, hl⟩
  · intro h x y hxy
    rw [Graph.toSimpleGraph_adj_iff] at hxy
    obtain ⟨e, he⟩ := hxy
    exact SimpleGraph.isBridge_iff.2 fun h2 => h e x y he ((key x y).2 h2)

/-- Forests, with parallel edges, are closed under minors. -/
theorem classU_zero_minor (hG : classU 0 G) (hm : Mnr w Z G) : classU 0 Z := by
  rw [classU] at hG ⊢
  have hZ := hm.finite hG.1
  refine ⟨hZ, (acyclic_iff hZ).2 fun e x y hl hr => ?_⟩
  obtain ⟨hL, S, φ, h1, -⟩ := hm
  obtain ⟨a, ha, b, hb, hab⟩ := h1.link ⟨e, hl.edge_mem⟩ x y hl
  have hxy := hZ.ne hl
  refine (acyclic_iff hG.1).1 hG.2 _ a b hab ?_
  have hle : Z.deleteEdges {f | Z.IsLink f x y} ≤ Z := Graph.deleteEdges_le
  -- an edge between `a` and `b` joins the branch sets of `x` and `y`
  have h2 : ∀ z ∈ V(Z), a ∈ S z → z = x := fun z hz h => by
    by_contra hne; exact Set.disjoint_left.1 (h1.disj z hz x hl.left_mem hne) h ha
  have h3 : ∀ z ∈ V(Z), b ∈ S z → z = y := fun z hz h => by
    by_contra hne; exact Set.disjoint_left.1 (h1.disj z hz y hl.right_mem hne) h hb
  have h4 : IsModel (Z.deleteEdges {f | Z.IsLink f x y}) (G.deleteEdges {f | G.IsLink f a b}) S _ :=
    h1.restrict hle (fun _ _ => subset_rfl) (fun z hz => h1.sub z hz) (fun z hz => (h1.conn z hz).mono ?_ subset_rfl) ?_
  · exact (h4.reach hr ha hb).mono (induce_le_of (Set.iUnion₂_subset fun z hz => h1.sub z hz))
  · refine ⟨subset_rfl, fun f u v hl' => ?_⟩
    refine ⟨?_, hl'.2⟩
    rw [Graph.deleteEdges_isLink]
    refine ⟨hl'.1, fun h5 => hxy ?_⟩
    have hz' : z ∈ V(Z) := hz
    rcases hl'.1.eq_and_eq_or_eq_and_eq h5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (h2 z hz' hl'.2.1).symm.trans (h3 z hz' hl'.2.2)
    · exact (h2 z hz' hl'.2.2).symm.trans (h3 z hz' hl'.2.1)
  · intro f hf z z' hl'
    rw [Graph.deleteEdges_isLink] at hl'
    obtain ⟨u, hu, v, hv, huv⟩ := h1.link ⟨f, hf⟩ z z' hl'.1
    refine ⟨u, hu, v, hv, ?_⟩
    rw [Graph.deleteEdges_isLink]
    refine ⟨huv, fun h5 => hl'.2 ?_⟩
    rcases huv.eq_and_eq_or_eq_and_eq h5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [← h2 z hl'.1.left_mem hu, ← h3 z' hl'.1.right_mem hv]; exact hl'.1
    · rw [← h3 z hl'.1.left_mem hu, ← h2 z' hl'.1.right_mem hv]; exact hl'.1.symm

theorem classV_zero_minor (hG : classV 0 G) (hm : Mnr w Z G) : classV 0 Z := by
  rw [classV] at hG ⊢
  exact ⟨hm.finite hG.1, fun h => hG.2 (isMinor_iff.2 ((isMinor_iff.1 h).trans (isMinor_iff.1 hm.isMinor)))⟩

end SpanningTreesIsometricSubgraphsNetwork
