/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import SpanningTreesIsometricSubgraphsNetwork.Realization
public import SpanningTreesIsometricSubgraphsNetwork.Minors
public import SpanningTreesIsometricSubgraphsNetwork.ExampleGraphs

/-!
# Finite loopless nonseparable graphs without a `K_4` minor are networks of expressions

This is the theorem of Duffin, in the form that is used here: a nonseparable finite loopless graph without `K_4` minor is described by
a series-parallel expression, with the ends of any chosen edge as terminals (`exists_expr`). The proof cuts a network at an
edge that joins the terminals, at a vertex that separates them, or along the components that remain without the
terminals. If none of these cuts is possible, two disjoint connections of the terminals (`two_fans`) give a `K_4` minor.
-/

@[expose] public section

open scoped Graph

noncomputable section

namespace SpanningTreesIsometricSubgraphsNetwork

variable {α β : Type} {G H K : Graph α β} {s t c v w x y z : α}

/-! ### Connected sets of vertices -/

/-- The set of vertices that are reachable in a subgraph is connected. -/
theorem conn_reach (hK : K ≤ G) (hx : x ∈ V(K)) : IsConn (G.induce {u | Reach K x u}) := by
  refine isConn_of_center x (Reach.refl hx) fun u hu => ?_
  have h1 : Reach (K.induce {u | Reach K x u}) x u :=
    Reach.induce_closed hu (fun e a b hl ha => Reach.trans ha (Reach.of_link hl)) (Reach.refl hx)
  have h2 : K.induce {u | Reach K x u} ≤ G.induce {u | Reach K x u} := ⟨subset_rfl, fun _ _ _ hl => ⟨hl.1.mono hK, hl.2⟩⟩
  exact (h1.mono h2).symm

theorem conn_union {A B : Set α} (hA : IsConn (G.induce A)) (hB : IsConn (G.induce B)) (h : (A ∩ B).Nonempty) :
    IsConn (G.induce (A ∪ B)) := by
  obtain ⟨c, hcA, hcB⟩ := h
  refine isConn_of_center c (Or.inl hcA) ?_
  rintro x (hx | hx)
  · exact (hA.reach hx hcA).mono (induce_mono Set.subset_union_left)
  · exact (hB.reach hx hcB).mono (induce_mono Set.subset_union_right)

theorem conn_union_link {A B : Set α} (hA : IsConn (G.induce A)) (hB : IsConn (G.induce B)) {e : β} (hl : G.IsLink e x y)
    (hx : x ∈ A) (hy : y ∈ B) : IsConn (G.induce (A ∪ B)) := by
  refine isConn_of_center x (Or.inl hx) ?_
  rintro u (hu | hu)
  · exact (hA.reach hu hx).mono (induce_mono Set.subset_union_left)
  · refine ((hB.reach hu hy).mono (induce_mono Set.subset_union_right)).trans ?_
    exact Reach.symm (Reach.of_link (G := G.induce (A ∪ B)) ⟨hl, Or.inl hx, Or.inr hy⟩)

theorem conn_induce_mono {A : Set α} (hA : IsConn (H.induce A)) (hle : H ≤ G) : IsConn (G.induce A) :=
  hA.mono ⟨subset_rfl, fun _ _ _ hl => ⟨hl.1.mono hle, hl.2⟩⟩ subset_rfl

/-- The set `X` contains a neighbour of `u`. -/
def Nb (G : Graph α β) (u : α) (X : Set α) : Prop := ∃ x ∈ X, ∃ e, G.IsLink e u x

theorem Nb.mono {X Y : Set α} (h : Nb G x X) (hXY : X ⊆ Y) : Nb G x Y := by
  obtain ⟨y, hy, e, hl⟩ := h; exact ⟨y, hXY hy, e, hl⟩

theorem Nb.mono_graph {X : Set α} (h : Nb G x X) (hle : G ≤ H) : Nb H x X := by
  obtain ⟨y, hy, e, hl⟩ := h; exact ⟨y, hy, e, hl.mono hle⟩

/-- The open segment of a walk from `w` to its first vertex in `S`. -/
theorem segment {S : Set α} (h : Reach K w z) (hz : z ∈ S) (hw : w ∉ S) : ∃ z' ∈ S, z' ∈ V(K) ∧ ((∃ e, K.IsLink e w z') ∨
    ∃ Z : Set α, Z ⊆ V(K) ∧ Disjoint Z S ∧ w ∉ Z ∧ IsConn (K.induce Z) ∧ Nb K w Z ∧ Nb K z' Z) := by
  have hwK : w ∈ V(K.deleteVerts S) := mem_deleteVerts.2 ⟨h.left_mem, hw⟩
  obtain ⟨e, a, z', hl, ha, hz'⟩ := h.exists_exit (W := {u | Reach (K.deleteVerts S) w u}) (Reach.refl hwK)
    (fun h' => (mem_deleteVerts.1 (Reach.right_mem h')).2 hz)
  have haS := (mem_deleteVerts.1 (Reach.right_mem ha)).2
  have hz'S : z' ∈ S := by
    by_contra hn
    exact hz' (Reach.trans ha (Reach.of_link (deleteVerts_link.2 ⟨hl, haS, hn⟩)))
  refine ⟨z', hz'S, hl.right_mem, ?_⟩
  by_cases haw : a = w
  · exact Or.inl ⟨e, haw ▸ hl⟩
  · right
    have hle : (K.deleteVerts S).deleteVerts {w} ≤ K := Graph.deleteVerts_le.trans Graph.deleteVerts_le
    have haV : a ∈ V((K.deleteVerts S).deleteVerts {w}) := mem_deleteVerts.2 ⟨Reach.right_mem ha, haw⟩
    refine ⟨{u | Reach ((K.deleteVerts S).deleteVerts {w}) a u}, fun u hu => hle.vertexSet_mono (Reach.right_mem hu), ?_, ?_,
      conn_reach hle haV, ?_, ⟨a, Reach.refl haV, e, hl.symm⟩⟩
    · rw [Set.disjoint_left]
      exact fun u hu huS => (mem_deleteVerts.1 (mem_deleteVerts.1 (Reach.right_mem hu)).1).2 huS
    · exact fun hu => (mem_deleteVerts.1 (Reach.right_mem hu)).2 rfl
    · obtain ⟨f, b, w', hl', hb, hw'⟩ := (Reach.symm ha).exists_exit
        (W := {u | Reach ((K.deleteVerts S).deleteVerts {w}) a u}) (Reach.refl haV)
        (fun h' => (mem_deleteVerts.1 (Reach.right_mem h')).2 rfl)
      have hww : w' = w := by
        by_contra hn
        exact hw' (Reach.trans hb (Reach.of_link (deleteVerts_link.2 ⟨hl', (mem_deleteVerts.1 (Reach.right_mem hb)).2, hn⟩)))
      exact ⟨b, hb, f, hww ▸ (deleteVerts_link.1 hl').1.symm⟩

/-! ### Two disjoint connections -/

/-- A connected set of vertices without `s` and `v` that has neighbours of both. -/
structure Fan (G : Graph α β) (s v : α) (X : Set α) : Prop where
  sub : X ⊆ V(G)
  left : s ∉ X
  right : v ∉ X
  conn : IsConn (G.induce X)
  nb_left : Nb G s X
  nb_right : Nb G v X

theorem Fan.add {X : Set α} (h : Fan G s x X) {e : β} (hl : G.IsLink e x y) (hx : x ≠ s) (hy : y ∉ X) (hxy : x ≠ y) :
    Fan G s y (X ∪ {x}) where
  sub := Set.union_subset h.sub (Set.singleton_subset_iff.2 hl.left_mem)
  left := by rintro (h' | h'); exacts [h.left h', hx h'.symm]
  right := by rintro (h' | h'); exacts [hy h', hxy h'.symm]
  conn := by
    obtain ⟨z, hz, f, hf⟩ := h.nb_right
    exact conn_union_link h.conn conn_singleton hf.symm hz rfl
  nb_left := h.nb_left.mono Set.subset_union_left
  nb_right := ⟨x, Or.inr rfl, e, hl.symm⟩

theorem Fan.singleton {e f : β} (h : G.IsLink e s x) (h' : G.IsLink f y x) (hs : s ≠ x) (hy : y ≠ x) : Fan G s y {x} where
  sub := Set.singleton_subset_iff.2 h.right_mem
  left := hs
  right := hy
  conn := conn_singleton
  nb_left := ⟨x, rfl, e, h⟩
  nb_right := ⟨x, rfl, f, h'⟩

/-- One step along an edge `xy` if `y` is in one of the two sets at `x`. -/
theorem fan_step_mem {X Y : Set α} (hX : Fan G s x X) (hY : Fan G s x Y) (hd : Disjoint X Y) {e : β} (hl : G.IsLink e x y)
    (hx : x ≠ s) (hxy : x ≠ y) (hyX : y ∈ X) :
    (∃ e, G.IsLink e s y) ∨ ∃ X Y, Fan G s y X ∧ Fan G s y Y ∧ Disjoint X Y := by
  obtain ⟨u, hu, f, hf⟩ := hX.nb_left
  by_cases huy : u = y
  · exact Or.inl ⟨f, huy ▸ hf⟩
  right
  have hY' := hY.add hl hx (Set.disjoint_left.1 hd hyX) hxy
  have hle := induce_le_of hX.sub
  obtain ⟨z, hz, -, h1⟩ := segment (S := {u}) (hX.conn.reach hyX hu) rfl (fun h => huy (Set.mem_singleton_iff.1 h).symm)
  rw [Set.mem_singleton_iff] at hz
  subst hz
  have hsu : s ≠ z := fun h => hX.left (h ▸ hu)
  rcases h1 with ⟨g, hg⟩ | ⟨Z, h2, h3, h4, h5, h6, h7⟩
  · refine ⟨{z}, Y ∪ {x}, Fan.singleton hf hg.1 hsu (Ne.symm huy), hY', ?_⟩
    rw [Set.disjoint_singleton_left]
    rintro (h | h)
    · exact Set.disjoint_left.1 hd hu h
    · exact hX.right (h ▸ hu)
  · obtain ⟨a, ha, g, hg⟩ := h7
    refine ⟨{z} ∪ Z, Y ∪ {x}, ⟨?_, ?_, ?_, ?_, ⟨z, Or.inl rfl, f, hf⟩, (h6.mono_graph hle).mono Set.subset_union_right⟩, hY', ?_⟩
    · exact Set.union_subset (Set.singleton_subset_iff.2 hf.right_mem) (h2.trans hX.sub)
    · rintro (h | h); exacts [hsu h, hX.left (h2 h)]
    · rintro (h | h); exacts [huy h.symm, h4 h]
    · exact conn_union_link conn_singleton (conn_induce_mono h5 hle) hg.1 rfl ha
    · refine Set.disjoint_left.2 ?_
      have hsub : ∀ a, a ∈ ({z} ∪ Z : Set α) → a ∈ X := by
        rintro a (h | h); exacts [(Set.mem_singleton_iff.1 h) ▸ hu, h2 h]
      rintro a ha (h | h)
      · exact Set.disjoint_left.1 hd (hsub a ha) h
      · exact hX.right ((Set.mem_singleton_iff.1 h) ▸ hsub a ha)

/-- Whitney's argument. In a finite loopless graph, suppose that the deletion of any one vertex other than `s` leaves every
remaining vertex connected to `s`. Then each vertex `v ≠ s` that is reachable from `s` is a neighbour of `s` or is connected to `s`
through two disjoint connected sets. -/
theorem two_fans (hG : IsFiniteLoopless G) (h : ∀ c ≠ s, ∀ v ∈ V(G), v ≠ c → Reach (G.deleteVerts {c}) v s)
    (hv : Reach G s v) (hvs : v ≠ s) : (∃ e, G.IsLink e s v) ∨ ∃ X Y, Fan G s v X ∧ Fan G s v Y ∧ Disjoint X Y := by
  suffices H : v = s ∨ (∃ e, G.IsLink e s v) ∨ ∃ X Y, Fan G s v X ∧ Fan G s v Y ∧ Disjoint X Y from H.resolve_left hvs
  refine hv.closed (W := {v | v = s ∨ (∃ e, G.IsLink e s v) ∨ ∃ X Y, Fan G s v X ∧ Fan G s v Y ∧ Disjoint X Y}) ?_ (Or.inl rfl)
  intro e x y hl hx
  by_cases hys : y = s
  · exact Or.inl hys
  right
  by_cases hxs : x = s
  · exact Or.inl ⟨e, hxs ▸ hl⟩
  have hxy := hG.ne hl
  have hr := h x hxs y hl.right_mem hxy.symm
  have hle : G.deleteVerts {x} ≤ G := Graph.deleteVerts_le
  rcases hx with hx | ⟨f, hf⟩ | ⟨X, Y, hX, hY, hd⟩
  · exact absurd hx hxs
  · obtain ⟨z, hz, -, h1⟩ := segment (S := {s}) hr rfl hys
    rw [Set.mem_singleton_iff] at hz
    subst hz
    rcases h1 with ⟨g, hg⟩ | ⟨Z, h2, h3, h4, h5, h6, h7⟩
    · exact Or.inl ⟨g, (hg.mono hle).symm⟩
    · refine Or.inr ⟨{x}, Z, Fan.singleton hf hl.symm (Ne.symm hxs) hxy.symm,
        ⟨h2.trans hle.vertexSet_mono, fun h => Set.disjoint_left.1 h3 h rfl, h4, conn_induce_mono h5 hle, h7.mono_graph hle,
          h6.mono_graph hle⟩, ?_⟩
      rw [Set.disjoint_singleton_left]
      exact fun h => (mem_deleteVerts.1 (h2 h)).2 rfl
  · by_cases hyX : y ∈ X
    · exact fan_step_mem hX hY hd hl hxs hxy hyX
    by_cases hyY : y ∈ Y
    · exact fan_step_mem hY hX hd.symm hl hxs hxy hyY
    -- a third set at `y`, disjoint from one of the two sets and from `x`
    have key : ∀ {X Y A : Set α}, Fan G s x Y → y ∉ Y → Fan G s y A → Disjoint A Y → x ∉ A →
        ∃ X Y, Fan G s y X ∧ Fan G s y Y ∧ Disjoint X Y := fun {X Y A} hY hyY hA hAY hxA =>
      ⟨A, Y ∪ {x}, hA, hY.add hl hxs hyY hxy, by
        rw [Set.disjoint_union_right, Set.disjoint_singleton_right]; exact ⟨hAY, hxA⟩⟩
    -- the third set grows out of one of the two sets
    have grow : ∀ {X Y : Set α}, Fan G s x X → Fan G s x Y → Disjoint X Y → y ∉ X → y ∉ Y → ∀ z ∈ X,
        ((∃ e, (G.deleteVerts {x}).IsLink e y z) ∨ ∃ Z : Set α, Z ⊆ V(G.deleteVerts {x}) ∧ Disjoint Z (X ∪ Y ∪ {s}) ∧ y ∉ Z ∧
          IsConn ((G.deleteVerts {x}).induce Z) ∧ Nb (G.deleteVerts {x}) y Z ∧ Nb (G.deleteVerts {x}) z Z) →
        ∃ X Y, Fan G s y X ∧ Fan G s y Y ∧ Disjoint X Y := by
      intro X Y hX hY hd hyX hyY z hz h1
      rcases h1 with ⟨g, hg⟩ | ⟨Z, h2, h3, h4, h5, h6, a, ha, g, hg⟩
      · exact key (X := X) hY hyY ⟨hX.sub, hX.left, hyX, hX.conn, hX.nb_left, ⟨z, hz, g, hg.mono hle⟩⟩ hd hX.right
      · rw [Set.disjoint_union_right, Set.disjoint_union_right, Set.disjoint_singleton_right] at h3
        refine key (X := X) (A := X ∪ Z) hY hyY ⟨Set.union_subset hX.sub (h2.trans hle.vertexSet_mono), ?_, ?_,
          conn_union_link hX.conn (conn_induce_mono h5 hle) (hg.mono hle) hz ha, hX.nb_left.mono Set.subset_union_left,
          (h6.mono_graph hle).mono Set.subset_union_right⟩ (Set.disjoint_union_left.2 ⟨hd, h3.1.2⟩) ?_
        · rintro (h | h); exacts [hX.left h, h3.2 h]
        · rintro (h | h); exacts [hyX h, h4 h]
        · rintro (h | h); exacts [hX.right h, (mem_deleteVerts.1 (h2 h)).2 rfl]
    obtain ⟨z, hz, -, h1⟩ := segment (S := X ∪ Y ∪ {s}) hr (Or.inr rfl) (by
      rintro ((h | h) | h); exacts [hyX h, hyY h, hys h])
    rcases hz with (hz | hz) | hz
    · exact Or.inr (grow hX hY hd hyX hyY z hz h1)
    · refine Or.inr (grow hY hX hd.symm hyY hyX z hz ?_)
      rw [Set.union_comm Y X]; exact h1
    · rw [Set.mem_singleton_iff] at hz
      subst hz
      rcases h1 with ⟨g, hg⟩ | ⟨Z, h2, h3, h4, h5, h6, h7⟩
      · exact Or.inl ⟨g, (hg.mono hle).symm⟩
      · rw [Set.disjoint_union_right, Set.disjoint_union_right, Set.disjoint_singleton_right] at h3
        exact Or.inr (key (X := X) hY hyY ⟨h2.trans hle.vertexSet_mono, h3.2, h4, conn_induce_mono h5 hle, h7.mono_graph hle,
          h6.mono_graph hle⟩ h3.1.2 fun h => (mem_deleteVerts.1 (h2 h)).2 rfl)

/-! ### Models given by sets -/

/-- A graph without loops and parallel edges is a minor as soon as there are branch sets with the right adjacencies. -/
theorem mnr_of_sets {α' β' : Type} {Z : Graph α' β'} (hZ : Z.Simple)
    {S : α' → Set α} (h1 : ∀ z ∈ V(Z), S z ⊆ V(G)) (h2 : ∀ z ∈ V(Z), IsConn (G.induce (S z)))
    (h3 : ∀ z ∈ V(Z), ∀ w ∈ V(Z), z ≠ w → Disjoint (S z) (S w))
    (h4 : ∀ e a b, Z.IsLink e a b → ∃ x ∈ S a, ∃ y ∈ S b, ∃ f, G.IsLink f x y) : Mnr 2 Z G := by
  have h5 : ∀ e : E(Z), ∃ f, ∃ a b, Z.IsLink e a b ∧ ∃ x ∈ S a, ∃ y ∈ S b, G.IsLink f x y := fun e => by
    obtain ⟨a, b, hl⟩ := Graph.exists_isLink_of_mem_edgeSet e.2
    obtain ⟨x, hx, y, hy, f, hf⟩ := h4 e a b hl
    exact ⟨f, a, b, hl, x, hx, y, hy, hf⟩
  choose φ hφ using h5
  have huniq : ∀ {x z w}, z ∈ V(Z) → w ∈ V(Z) → x ∈ S z → x ∈ S w → z = w := fun {x z w} hz hw h h' => by
    by_contra hn; exact Set.disjoint_left.1 (h3 z hz w hw hn) h h'
  refine ⟨hZ.toLoopless, S, φ, ⟨h1, h2, h3, fun e f hef => ?_, fun e z w hl => ?_⟩, fun h => by omega⟩
  · obtain ⟨a, b, hl, x, hx, y, hy, hg⟩ := hφ e
    obtain ⟨a', b', hl', x', hx', y', hy', hg'⟩ := hφ f
    rw [← hef] at hg'
    refine Subtype.ext ?_
    rcases hg.eq_and_eq_or_eq_and_eq hg' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have e1 := huniq hl.left_mem hl'.left_mem hx hx'
      have e2 := huniq hl.right_mem hl'.right_mem hy hy'
      subst e1 e2; exact hZ.eq_of_isLink hl hl'
    · have e1 := huniq hl.left_mem hl'.right_mem hx hy'
      have e2 := huniq hl.right_mem hl'.left_mem hy hx'
      subst e1 e2; exact hZ.eq_of_isLink hl hl'.symm
  · obtain ⟨a, b, hl', x, hx, y, hy, hg⟩ := hφ e
    rcases hl.eq_and_eq_or_eq_and_eq hl' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨x, hx, y, hy, hg⟩
    · exact ⟨y, hy, x, hx, hg.symm⟩

/-- Four pairwise adjacent disjoint connected sets give a `K_4` minor. -/
theorem K4_of_sets {A B C D : Set α} (hA : A ⊆ V(G)) (hB : B ⊆ V(G)) (hC : C ⊆ V(G)) (hD : D ⊆ V(G))
    (cA : IsConn (G.induce A)) (cB : IsConn (G.induce B)) (cC : IsConn (G.induce C)) (cD : IsConn (G.induce D))
    (dAB : Disjoint A B) (dAC : Disjoint A C) (dAD : Disjoint A D) (dBC : Disjoint B C) (dBD : Disjoint B D) (dCD : Disjoint C D)
    (lAB : ∃ x ∈ A, ∃ y ∈ B, ∃ f, G.IsLink f x y) (lAC : ∃ x ∈ A, ∃ y ∈ C, ∃ f, G.IsLink f x y)
    (lAD : ∃ x ∈ A, ∃ y ∈ D, ∃ f, G.IsLink f x y) (lBC : ∃ x ∈ B, ∃ y ∈ C, ∃ f, G.IsLink f x y)
    (lBD : ∃ x ∈ B, ∃ y ∈ D, ∃ f, G.IsLink f x y) (lCD : ∃ x ∈ C, ∃ y ∈ D, ∃ f, G.IsLink f x y) :
    Mnr 2 (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))) G := by
  have sw : ∀ {A B : Set α}, (∃ x ∈ A, ∃ y ∈ B, ∃ f, G.IsLink f x y) → ∃ x ∈ B, ∃ y ∈ A, ∃ f, G.IsLink f x y :=
    fun ⟨x, hx, y, hy, f, hf⟩ => ⟨y, hy, x, hx, f, hf.symm⟩
  refine mnr_of_sets (S := ![A, B, C, D]) (ofSimpleGraph_simple _) ?_ ?_ ?_ ?_
  · intro z _; fin_cases z <;> assumption
  · intro z _; fin_cases z <;> assumption
  · intro z _ w _ hne
    fin_cases z <;> fin_cases w <;> first | exact absurd rfl hne | assumption | (apply Disjoint.symm; assumption)
  · intro e a b hl
    rw [Graph.ofSimpleGraph_isLink] at hl
    have hne : a ≠ b := by have := hl.2; rw [hl.1] at this; exact (SimpleGraph.mem_edgeSet _).1 this |>.ne
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hne | assumption | (apply sw; assumption)

/-! ### The decomposition -/

/-- Every vertex reaches one of the terminals after the deletion of any other vertex. -/
def Two (G : Graph α β) (s t : α) : Prop :=
  ∀ c, ∀ v ∈ V(G), v ≠ c → Reach (G.deleteVerts {c}) v s ∨ Reach (G.deleteVerts {c}) v t

/-- The terminals are connected through a set of vertices of `H` that contains `s` and no other vertex of `G`. -/
def Out (H G : Graph α β) (s t : α) : Prop :=
  ∃ P : Set α, P ⊆ V(H) ∧ s ∈ P ∧ P ∩ V(G) ⊆ {s} ∧ IsConn (H.induce P) ∧ Nb H t P

/-- A part `A` of a network that can be left only at the vertices of `C`: a walk to a terminal ends in `A` or meets `C`. -/
theorem part_reach {A C D : Set α} (hC : ∀ e a b, G.IsLink e a b → a ∈ A → a ∉ C → b ∈ A) (hv : v ∈ A)
    (h : Reach (G.deleteVerts D) v z) : (z ∈ A ∧ Reach ((G.induce A).deleteVerts D) v z) ∨
      ∃ c ∈ C, Reach ((G.induce A).deleteVerts D) v c := by
  by_cases hc : ∃ c ∈ C, Reach ((G.induce A).deleteVerts D) v c
  · exact Or.inr hc
  left
  push Not at hc
  have hvD := (mem_deleteVerts.1 h.left_mem).2
  have h1 : Reach ((G.induce A).deleteVerts D) v z :=
    h.closed (W := {u | Reach ((G.induce A).deleteVerts D) v u}) (fun e a b hl ha => by
      have haA : a ∈ A := (mem_deleteVerts.1 (Reach.right_mem ha)).1
      rw [deleteVerts_link] at hl
      have hb := hC e a b hl.1 haA fun h' => hc a h' ha
      exact Reach.trans ha (Reach.of_link (deleteVerts_link.2 ⟨⟨hl.1, haA, hb⟩, hl.2⟩))) (Reach.refl (mem_deleteVerts.2 ⟨hv, hvD⟩))
  exact ⟨(mem_deleteVerts.1 h1.right_mem).1, h1⟩

theorem Reach.delete_empty (h : Reach G x y) : Reach (G.deleteVerts ∅) x y := by
  obtain ⟨p, hp⟩ := h; exact ⟨p, hp.deleteVerts fun _ _ h => h⟩

theorem Reach.of_delete {D : Set α} (h : Reach (G.deleteVerts D) x y) : Reach G x y := h.mono Graph.deleteVerts_le

theorem Two.conn (h : Two G s t) (hst : Reach G s t) : IsConn G := by
  refine isConn_of_center s hst.left_mem fun v hv => ?_
  by_cases hvt : v = t
  · exact hvt ▸ hst.symm
  · exact (h t v hv hvt).elim (fun h => h.of_delete) fun h => h.of_delete.trans hst.symm

theorem Two.symm (h : Two G s t) : Two G t s := fun c v hv hvc => (h c v hv hvc).symm

/-- Two parts of a graph whose common vertices are those of `C` and which have no edge inside `C`. -/
theorem glue_of_parts {A B C : Set α} (hV : A ∪ B = V(G)) (hAB : A ∩ B = C) (hC : ∀ e a b, G.IsLink e a b → a ∈ C → b ∉ C)
    (hA : ∀ e a b, G.IsLink e a b → a ∈ A → a ∉ C → b ∈ A) : Glue G (G.induce A) (G.induce B) C where
  verts := hV.symm
  inter := hAB
  edges := by
    rw [Set.disjoint_left]
    intro e he he'
    obtain ⟨a, b, hl⟩ := Graph.exists_isLink_of_mem_edgeSet he
    obtain ⟨a', b', hl'⟩ := Graph.exists_isLink_of_mem_edgeSet he'
    have h1 : a ∈ B ∧ b ∈ B := by
      rcases hl.1.eq_and_eq_or_eq_and_eq hl'.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hl'.2
      · exact hl'.2.symm
    exact hC e a b hl.1 (hAB ▸ ⟨hl.2.1, h1.1⟩) (hAB ▸ ⟨hl.2.2, h1.2⟩)
  link e x y := by
    refine ⟨fun hl => ?_, fun h => h.elim (fun h => h.1) fun h => h.1⟩
    by_cases h1 : x ∈ A ∧ y ∈ A
    · exact Or.inl ⟨hl, h1⟩
    right
    have hx : x ∈ A ∪ B := hV ▸ hl.left_mem
    have hy : y ∈ A ∪ B := hV ▸ hl.right_mem
    have key : ∀ {x y}, G.IsLink e x y → x ∈ A ∪ B → ¬ (x ∈ A ∧ y ∈ A) → x ∈ B := fun {x y} hl hx h1 => by
      by_contra hn
      have hxA := hx.resolve_right hn
      exact h1 ⟨hxA, hA e x y hl hxA fun h => hn (hAB.ge h).2⟩
    exact ⟨hl, key hl hx h1, key hl.symm hy fun h => h1 h.symm⟩

/-- An edge between the terminals is split off as a parallel leaf. -/
theorem glue_edge {e : β} (h : G.IsLink e s t) (hst : s ≠ t) :
    Real (.leaf e) (Graph.banana s t {e}) s t ∧ Glue G (Graph.banana s t {e}) (G.deleteEdges {e}) {s, t} := by
  have hl : ∀ f x y, (Graph.banana s t {e}).IsLink f x y ↔ f = e ∧ G.IsLink e x y := fun f x y => by
    constructor
    · rintro ⟨h1, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨h1, h⟩
      · exact ⟨h1, h.symm⟩
    · rintro ⟨rfl, h1⟩
      refine ⟨rfl, ?_⟩
      rcases h1.eq_and_eq_or_eq_and_eq h with h2 | h2
      · exact Or.inl h2
      · exact Or.inr h2
  have hE : E(Graph.banana s t {e}) = {e} := by
    ext f
    constructor
    · intro hf
      obtain ⟨x, y, h1⟩ := Graph.exists_isLink_of_mem_edgeSet hf
      exact ((hl f x y).1 h1).1
    · rintro rfl
      exact ((hl f s t).2 ⟨rfl, h⟩).edge_mem
  have hV : V(Graph.banana s t {e}) = {s, t} := rfl
  refine ⟨.leaf hst hV hE ((hl e s t).2 ⟨rfl, h⟩), ?_, ?_, ?_, ?_⟩
  · rw [hV]
    exact (Set.union_eq_self_of_subset_left (Set.insert_subset h.left_mem (Set.singleton_subset_iff.2 h.right_mem))).symm
  · rw [hV]
    exact Set.inter_eq_left.2 (Set.insert_subset h.left_mem (Set.singleton_subset_iff.2 h.right_mem))
  · rw [hE, Set.disjoint_singleton_left]
    intro h1
    obtain ⟨x, y, h2⟩ := Graph.exists_isLink_of_mem_edgeSet h1
    rw [Graph.deleteEdges_isLink] at h2
    exact h2.2 rfl
  · intro f x y
    rw [hl, Graph.deleteEdges_isLink]
    constructor
    · intro h1
      by_cases hf : f = e
      · exact Or.inl ⟨hf, hf ▸ h1⟩
      · exact Or.inr ⟨h1, hf⟩
    · rintro (⟨rfl, h1⟩ | h1)
      · exact h1
      · exact h1.1

/-- A vertex that reaches a terminal reaches one without the edge between the terminals. -/
theorem reach_without {e : β} (h : G.IsLink e s t) (hle : K ≤ G) (hv : Reach K v s ∨ Reach K v t) :
    Reach (K.deleteEdges {e}) v s ∨ Reach (K.deleteEdges {e}) v t := by
  by_contra hn
  rw [not_or] at hn
  have hvK : v ∈ V(K) := hv.elim (fun h => h.left_mem) fun h => h.left_mem
  have hcl : ∀ f a b, K.IsLink f a b → a ∈ {u | Reach (K.deleteEdges {e}) v u} → b ∈ {u | Reach (K.deleteEdges {e}) v u} := by
    intro f a b hl ha
    refine Reach.trans ha (Reach.of_link (e := f) ?_)
    rw [Graph.deleteEdges_isLink]
    refine ⟨hl, fun hf => ?_⟩
    rw [Set.mem_singleton_iff] at hf
    rcases h.left_eq_or_eq (hf ▸ hl.mono hle) with h1 | h1 <;> rcases (hf ▸ hl.mono hle : G.IsLink e a b).left_eq_or_eq h with h2 | h2
    · exact hn.1 (h2 ▸ ha)
    · exact hn.2 (h2 ▸ ha)
    · exact hn.1 (h2 ▸ ha)
    · exact hn.2 (h2 ▸ ha)
  exact hv.elim (fun h => hn.1 (h.closed hcl (Reach.refl hvK))) fun h => hn.2 (h.closed hcl (Reach.refl hvK))

/-- Let `G` be a subgraph of the finite loopless graph `H` with `Two G s t` and `Out H G s t`, where `s` and `t` are distinct and
connected in `G`. If no edge of `G` joins them, no other vertex of `G` separates them and the other vertices of `G` are connected
without them, then `H` has a `K_4` minor. -/
theorem K4_of_uncut (hH : IsFiniteLoopless H) (hG : G ≤ H) (hst : s ≠ t) (hr : Reach G s t) (h2 : Two G s t) (ho : Out H G s t)
    (hn : ∀ e, ¬ G.IsLink e s t) (hc : ∀ c, c ≠ s → c ≠ t → Reach (G.deleteVerts {c}) s t)
    (hcon : ∀ x ∈ V(G), ∀ y ∈ V(G), x ≠ s → x ≠ t → y ≠ s → y ≠ t → Reach (G.deleteVerts {s, t}) x y) :
    Mnr 2 (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))) H := by
  have hG' := hH.mono hG
  have hsep : ∀ c ≠ s, ∀ v ∈ V(G), v ≠ c → Reach (G.deleteVerts {c}) v s := fun c hcs v hv hvc => by
    by_cases hct : c = t
    · refine (h2 c v hv hvc).resolve_right fun h => ?_
      exact (mem_deleteVerts.1 h.right_mem).2 hct.symm
    · exact (h2 c v hv hvc).elim id fun h => h.trans (hc c hcs hct).symm
  rcases two_fans hG' hsep hr hst.symm with ⟨e, he⟩ | ⟨X, Y, hX, hY, hd⟩
  · exact absurd he (hn e)
  obtain ⟨x, hx⟩ := hX.conn.1
  obtain ⟨y, hy⟩ := hY.conn.1
  change x ∈ X at hx
  change y ∈ Y at hy
  have hle : (G.deleteVerts {s, t}).deleteVerts Y ≤ G := Graph.deleteVerts_le.trans Graph.deleteVerts_le
  have hXm : ∀ u ∈ X, u ∈ V((G.deleteVerts {s, t}).deleteVerts Y) := fun u hu =>
    mem_deleteVerts.2 ⟨mem_deleteVerts.2 ⟨hX.sub hu, by
      rintro (h | h)
      · exact hX.left (h ▸ hu)
      · exact hX.right (h ▸ hu)⟩, Set.disjoint_left.1 hd hu⟩
  have hxV := hXm x hx
  set X' := {u | Reach ((G.deleteVerts {s, t}).deleteVerts Y) x u} with hX'
  have hsub : X ⊆ X' := fun u hu => (hX.conn.reach hx hu).mono
    ⟨fun v hv => hXm v hv, fun e a b hl => deleteVerts_link.2 ⟨deleteVerts_link.2 ⟨hl.1, by
      have := mem_deleteVerts.1 (hXm a hl.2.1); exact (mem_deleteVerts.1 this.1).2, by
      have := mem_deleteVerts.1 (hXm b hl.2.2); exact (mem_deleteVerts.1 this.1).2⟩,
      (mem_deleteVerts.1 (hXm a hl.2.1)).2, (mem_deleteVerts.1 (hXm b hl.2.2)).2⟩⟩
  have hmem : ∀ u ∈ X', u ∈ V(G) ∧ u ≠ s ∧ u ≠ t ∧ u ∉ Y := fun u hu => by
    have h1 := mem_deleteVerts.1 (Reach.right_mem hu)
    have h3 := mem_deleteVerts.1 h1.1
    exact ⟨h3.1, fun h => h3.2 (Or.inl h), fun h => h3.2 (Or.inr h), h1.2⟩
  have hx1 := hmem x (hsub hx)
  obtain ⟨e, a, b, hl, ha, hb⟩ := (hcon x hx1.1 y (hY.sub hy) hx1.2.1 hx1.2.2.1 (fun h => hY.left (h ▸ hy))
    (fun h => hY.right (h ▸ hy))).exists_exit (W := X') (hsub hx) fun h => (hmem y h).2.2.2 hy
  have hbY : b ∈ Y := by
    by_contra hbY
    exact hb (Reach.trans ha (Reach.of_link (deleteVerts_link.2 ⟨hl, (hmem a ha).2.2.2, hbY⟩)))
  obtain ⟨P, hP, hsP, hPG, hPc, u, hu, f, hf⟩ := ho
  have hPd : ∀ Z : Set α, Z ⊆ V(G) → s ∉ Z → Disjoint P Z := fun Z hZ hs => by
    rw [Set.disjoint_left]
    intro u hu huZ
    exact hs (Set.mem_singleton_iff.1 (hPG ⟨hu, hZ huZ⟩) ▸ huZ)
  have hX'V : X' ⊆ V(G) := fun u hu => (hmem u hu).1
  have hGV := hG.vertexSet_mono
  obtain ⟨u1, h1, f1, hf1⟩ := hX.nb_left
  obtain ⟨u2, h2', f2, hf2⟩ := hX.nb_right
  obtain ⟨u3, h3, f3, hf3⟩ := hY.nb_left
  obtain ⟨u4, h4, f4, hf4⟩ := hY.nb_right
  refine K4_of_sets (A := P) (B := {t}) (C := X') (D := Y) hP (Set.singleton_subset_iff.2 (hGV hr.right_mem)) (hX'V.trans hGV)
    (hY.sub.trans hGV) hPc conn_singleton (conn_induce_mono (conn_reach hle hxV) hG) (conn_induce_mono hY.conn hG)
    (hPd _ (Set.singleton_subset_iff.2 hr.right_mem) hst) (hPd _ hX'V fun h => (hmem s h).2.1 rfl) (hPd _ hY.sub hY.left)
    (Set.disjoint_singleton_left.2 fun h => (hmem t h).2.2.1 rfl) (Set.disjoint_singleton_left.2 hY.right)
    (Set.disjoint_left.2 fun u hu => (hmem u hu).2.2.2) ⟨u, hu, t, rfl, f, hf.symm⟩ ⟨s, hsP, u1, hsub h1, f1, hf1.mono hG⟩
    ⟨s, hsP, u3, h3, f3, hf3.mono hG⟩ ⟨t, rfl, u2, hsub h2', f2, hf2.mono hG⟩ ⟨t, rfl, u4, h4, f4, hf4.mono hG⟩
    ⟨a, ha, b, hbY, e, (hl.mono Graph.deleteVerts_le).mono hG⟩

theorem exists_edge_of_reach (hG : IsFiniteLoopless G) (h : Reach G x y) (hxy : x ≠ y) : 0 < E(G).ncard := by
  obtain ⟨e, a, b, hl, -, -⟩ := h.exists_exit (W := {x}) rfl fun h => hxy h.symm
  exact (Set.ncard_pos hG.2.1).2 ⟨e, hl.edge_mem⟩

/-- The decomposition of a network whose terminals are also connected outside. -/
theorem exists_real (hH : IsFiniteLoopless H) (hK : ¬ Mnr 2 (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))) H) :
    ∀ (n : ℕ) (G : Graph α β) (s t : α), E(G).ncard ≤ n → G ≤ H → s ≠ t → Reach G s t → Two G s t → Out H G s t →
      ∃ X, Real X G s t := by
  intro n
  induction n with
  | zero =>
    intro G s t hn hG hst hr _ _
    exact absurd (exists_edge_of_reach (hH.mono hG) hr hst) (by omega)
  | succ n ih =>
    intro G s t hn hG hst hr h2 ho
    have hGf := hH.mono hG
    by_cases he : ∃ e, G.IsLink e s t
    · -- an edge between the terminals
      obtain ⟨e, he⟩ := he
      obtain ⟨hleaf, hglue⟩ := glue_edge he hst
      by_cases hE : ∃ f ∈ E(G), f ≠ e
      · obtain ⟨f, hf, hfe⟩ := hE
        have hle : G.deleteEdges {e} ≤ G := Graph.deleteEdges_le
        have hcomm : ∀ c v z, Reach ((G.deleteVerts {c}).deleteEdges {e}) v z → Reach ((G.deleteEdges {e}).deleteVerts {c}) v z :=
          fun c v z h => h.mono ⟨fun u hu => mem_deleteVerts.2 ⟨((mem_deleteVerts (G := G)).1 hu).1, ((mem_deleteVerts (G := G)).1 hu).2⟩, fun g a b hl => by
            rw [Graph.deleteEdges_isLink, deleteVerts_link] at hl
            rw [deleteVerts_link, Graph.deleteEdges_isLink]; exact ⟨⟨hl.1.1, hl.2⟩, hl.1.2⟩⟩
        have h2' : Two (G.deleteEdges {e}) s t := fun c v hv hvc =>
          (reach_without he Graph.deleteVerts_le (h2 c v hv hvc)).imp (hcomm c v s) (hcomm c v t)
        have hr' : Reach (G.deleteEdges {e}) s t := by
          obtain ⟨x, y, hxy⟩ := Graph.exists_isLink_of_mem_edgeSet hf
          have key : ∀ x ∈ V(G), x ≠ s → x ≠ t → Reach (G.deleteEdges {e}) s t := fun x hx hxs hxt => by
            have h3 := (h2' s x hx hxs).resolve_left fun h => (mem_deleteVerts.1 h.right_mem).2 rfl
            have h4 := (h2' t x hx hxt).resolve_right fun h => (mem_deleteVerts.1 h.right_mem).2 rfl
            exact h4.of_delete.symm.trans h3.of_delete
          by_cases hx : x ≠ s ∧ x ≠ t
          · exact key x hxy.left_mem hx.1 hx.2
          by_cases hy : y ≠ s ∧ y ≠ t
          · exact key y hxy.right_mem hy.1 hy.2
          have hl : (G.deleteEdges {e}).IsLink f x y := by rw [Graph.deleteEdges_isLink]; exact ⟨hxy, hfe⟩
          have hne := hGf.ne hxy
          have hx' : x = s ∨ x = t := by by_contra h; exact hx (not_or.1 h)
          have hy' : y = s ∨ y = t := by by_contra h; exact hy (not_or.1 h)
          rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
          · exact absurd rfl hne
          · exact Reach.of_link hl
          · exact Reach.of_link hl.symm
          · exact absurd rfl hne
        obtain ⟨X, hX⟩ := ih (G.deleteEdges {e}) s t (by
          have : E(G.deleteEdges {e}).ncard < E(G).ncard := Set.ncard_lt_ncard ⟨hle.edgeSet_mono, fun h => by
            obtain ⟨x, y, hl⟩ := Graph.exists_isLink_of_mem_edgeSet (h he.edge_mem)
            rw [Graph.deleteEdges_isLink] at hl
            exact hl.2 rfl⟩ hGf.2.1
          omega) (hle.trans hG) hst hr' h2' ho
        exact ⟨_, .par hleaf hX hglue⟩
      · push Not at hE
        have hE' : E(G) = {e} := Set.eq_singleton_iff_unique_mem.2 ⟨he.edge_mem, hE⟩
        refine ⟨_, .leaf hst (Set.Subset.antisymm (fun v hv => ?_) ?_) hE' he⟩
        · by_contra hn
          have hvs : v ≠ s := fun h => hn (Or.inl h)
          obtain ⟨f, z, hl⟩ := exists_link_of_conn (h2.conn hr) hv hr.left_mem hvs
          have := hE f hl.edge_mem
          subst this
          exact hn (hl.left_eq_or_eq he)
        · exact Set.insert_subset hr.left_mem (Set.singleton_subset_iff.2 hr.right_mem)
    push Not at he
    -- the two pieces of a cut are handled by the induction hypothesis
    have hsum : ∀ {A B C : Set α}, Glue G (G.induce A) (G.induce B) C → 0 < E(G.induce A).ncard → 0 < E(G.induce B).ncard →
        E(G.induce A).ncard ≤ n ∧ E(G.induce B).ncard ≤ n := fun {A B C} hg h3 h4 => by
      have h5 : E(G).ncard = E(G.induce A).ncard + E(G.induce B).ncard := by
        rw [hg.edgeSet]
        exact Set.ncard_union_eq hg.edges (hGf.2.1.subset hg.le₁.edgeSet_mono) (hGf.2.1.subset hg.le₂.edgeSet_mono)
      omega
    by_cases hc : ∃ c, c ≠ s ∧ c ≠ t ∧ ¬ Reach (G.deleteVerts {c}) s t
    · -- a vertex that separates the terminals
      obtain ⟨c, hcs, hct, hc⟩ := hc
      have hcG : c ∈ V(G) := by
        by_contra hn'
        obtain ⟨p, hp⟩ := hr
        exact hc ⟨p, hp.deleteVerts fun v hv h => hn' (Set.mem_singleton_iff.1 h ▸ hp.support_mem hv)⟩
      have hsW : s ∈ V(G.deleteVerts {c}) := mem_deleteVerts.2 ⟨hr.left_mem, fun h => hcs h.symm⟩
      have htW : t ∈ V(G.deleteVerts {c}) := mem_deleteVerts.2 ⟨hr.right_mem, fun h => hct h.symm⟩
      set W := {u | Reach (G.deleteVerts {c}) s u} with hW
      have hWG : ∀ u ∈ W, u ∈ V(G) ∧ u ≠ c := fun u hu => mem_deleteVerts.1 (Reach.right_mem hu)
      have hWc : ∀ e a b, G.IsLink e a b → a ∈ W → b ≠ c → b ∈ W := fun e a b hl ha hb =>
        Reach.trans ha (Reach.of_link (deleteVerts_link.2 ⟨hl, (hWG a ha).2, hb⟩))
      have hA : ∀ e a b, G.IsLink e a b → a ∈ W ∪ {c} → a ∉ ({c} : Set α) → b ∈ W ∪ {c} := by
        intro e a b hl ha hac
        by_cases hb : b = c
        · exact Or.inr hb
        · exact Or.inl (hWc e a b hl (ha.resolve_right hac) hb)
      have hB : ∀ e a b, G.IsLink e a b → a ∈ V(G) \ W → a ∉ ({c} : Set α) → b ∈ V(G) \ W := by
        intro e a b hl ha hac
        exact ⟨hl.right_mem, fun hb => ha.2 (hWc e b a hl.symm hb hac)⟩
      have hAV : W ∪ {c} ⊆ V(G) := Set.union_subset (fun u hu => (hWG u hu).1) (Set.singleton_subset_iff.2 hcG)
      have hcW : c ∉ W := fun h => (hWG c h).2 rfl
      have hg : Glue G (G.induce (W ∪ {c})) (G.induce (V(G) \ W)) {c} := by
        refine glue_of_parts ?_ ?_ ?_ hA
        · ext u
          constructor
          · rintro (h | h); exacts [hAV h, h.1]
          · intro h; by_cases hu : u ∈ W; exacts [Or.inl (Or.inl hu), Or.inr ⟨h, hu⟩]
        · ext u
          constructor
          · rintro ⟨h | h, h'⟩; exacts [absurd h h'.2, h]
          · rintro rfl; exact ⟨Or.inr rfl, hcG, hcW⟩
        · intro e a b hl ha hb
          rw [Set.mem_singleton_iff] at ha hb
          exact hGf.ne hl (ha.trans hb.symm)
      have hs1 : s ∈ W ∪ {c} := Or.inl (Reach.refl hsW)
      have ht1 : t ∉ W ∪ {c} := by rintro (h | h); exacts [hc h, hct h.symm]
      have ht2 : t ∈ V(G) \ W := ⟨hr.right_mem, hc⟩
      have hs2 : s ∉ V(G) \ W := fun h => h.2 (Reach.refl hsW)
      have r1 : Reach (G.induce (W ∪ {c})) s c := by
        rcases part_reach hA hs1 hr.delete_empty with h | ⟨c', hc', h⟩
        · exact absurd h.1 ht1
        · exact (Set.mem_singleton_iff.1 hc') ▸ h.of_delete
      have r2 : Reach (G.induce (V(G) \ W)) c t := by
        rcases part_reach hB ht2 hr.symm.delete_empty with h | ⟨c', hc', h⟩
        · exact absurd h.1 hs2
        · exact ((Set.mem_singleton_iff.1 hc') ▸ h.of_delete).symm
      have t1 : Two (G.induce (W ∪ {c})) s c := by
        intro d v hv hvd
        have key : ∀ z, z = s ∨ z = t → Reach (G.deleteVerts {d}) v z →
            Reach ((G.induce (W ∪ {c})).deleteVerts {d}) v s ∨ Reach ((G.induce (W ∪ {c})).deleteVerts {d}) v c := by
          intro z hz h
          rcases part_reach hA hv h with h | ⟨c', hc', h⟩
          · rcases hz with rfl | rfl
            · exact Or.inl h.2
            · exact absurd h.1 ht1
          · exact Or.inr ((Set.mem_singleton_iff.1 hc') ▸ h)
        exact (h2 d v (hAV hv) hvd).elim (key s (Or.inl rfl)) (key t (Or.inr rfl))
      have t2 : Two (G.induce (V(G) \ W)) c t := by
        intro d v hv hvd
        have key : ∀ z, z = s ∨ z = t → Reach (G.deleteVerts {d}) v z →
            Reach ((G.induce (V(G) \ W)).deleteVerts {d}) v c ∨ Reach ((G.induce (V(G) \ W)).deleteVerts {d}) v t := by
          intro z hz h
          rcases part_reach hB hv h with h | ⟨c', hc', h⟩
          · rcases hz with rfl | rfl
            · exact absurd h.1 hs2
            · exact Or.inr h.2
          · exact Or.inl ((Set.mem_singleton_iff.1 hc') ▸ h)
        exact (h2 d v hv.1 hvd).elim (key s (Or.inl rfl)) (key t (Or.inr rfl))
      obtain ⟨P, hP, hsP, hPG, hPc, htP⟩ := ho
      have hP' : ∀ u ∈ P, u ∈ V(G) → u = s := fun u hu hu' => hPG ⟨hu, hu'⟩
      have hGV := hG.vertexSet_mono
      have o1 : Out H (G.induce (W ∪ {c})) s c := by
        obtain ⟨u, hu, f, hf⟩ := htP
        have hPt : IsConn (H.induce (P ∪ {t})) := conn_union_link hPc conn_singleton hf.symm hu rfl
        have hPV : P ∪ {t} ⊆ V(H) := Set.union_subset hP (Set.singleton_subset_iff.2 (hGV hr.right_mem))
        have hPi : ∀ u ∈ P ∪ {t}, u ∈ W ∪ {c} → u = s := by
          rintro u (hu | hu) hu'
          · exact hP' u hu (hAV hu')
          · exact absurd ((Set.mem_singleton_iff.1 hu) ▸ hu') ht1
        have hle : G.induce (V(G) \ W) ≤ H := (induce_le_of Set.sdiff_subset).trans hG
        obtain ⟨z, hz, -, h3⟩ := segment (S := {t}) r2 rfl hct
        rw [Set.mem_singleton_iff] at hz
        subst hz
        rcases h3 with ⟨g, hg'⟩ | ⟨Z, h4, h5, h6, h7, h8, h9⟩
        · exact ⟨P ∪ {z}, hPV, Or.inl hsP, fun u hu => hPi u hu.1 hu.2, hPt, z, Or.inr rfl, g, hg'.mono hle⟩
        · obtain ⟨a, ha, g, hg'⟩ := h9
          refine ⟨P ∪ {z} ∪ Z, Set.union_subset hPV (h4.trans hle.vertexSet_mono), Or.inl (Or.inl hsP), ?_,
            conn_union_link hPt (conn_induce_mono h7 hle) (hg'.mono hle) (Or.inr rfl) ha,
            (h8.mono_graph hle).mono Set.subset_union_right⟩
          rintro u ⟨hu | hu, hu'⟩
          · exact hPi u hu hu'
          · rcases hu' with hu' | hu'
            · exact absurd hu' (h4 hu).2
            · exact absurd ((Set.mem_singleton_iff.1 hu') ▸ hu) h6
      have o2 : Out H (G.induce (V(G) \ W)) c t := by
        have hle : G.induce (W ∪ {c}) ≤ H := (induce_le_of hAV).trans hG
        have hcon : IsConn (G.induce (W ∪ {c})) := t1.conn r1
        refine ⟨P ∪ (W ∪ {c}), Set.union_subset hP (hAV.trans hGV), Or.inr (Or.inr rfl), ?_,
          conn_union hPc (conn_induce_mono hcon hG) ⟨s, hsP, hs1⟩, htP.mono Set.subset_union_left⟩
        rintro u ⟨hu | hu, hu'⟩
        · exact absurd (hP' u hu hu'.1 ▸ hu') hs2
        · rcases hu with hu | hu
          · exact absurd hu hu'.2
          · exact hu
      obtain ⟨n1, n2⟩ := hsum hg (exists_edge_of_reach (hGf.mono hg.le₁) r1 (Ne.symm hcs))
        (exists_edge_of_reach (hGf.mono hg.le₂) r2 hct)
      obtain ⟨X, hX⟩ := ih _ s c n1 (hg.le₁.trans hG) (Ne.symm hcs) r1 t1 o1
      obtain ⟨Y, hY⟩ := ih _ c t n2 (hg.le₂.trans hG) hct r2 t2 o2
      exact ⟨_, .ser hst hX hY hg⟩
    push Not at hc
    by_cases hcon : ∀ x ∈ V(G), ∀ y ∈ V(G), x ≠ s → x ≠ t → y ≠ s → y ≠ t → Reach (G.deleteVerts {s, t}) x y
    · exact absurd (K4_of_uncut hH hG hst hr h2 ho he hc hcon) hK
    -- two components without the terminals
    push Not at hcon
    obtain ⟨x, hx, y, hy, hxs, hxt, hys, hyt, hxy⟩ := hcon
    have hxV : x ∈ V(G.deleteVerts {s, t}) := mem_deleteVerts.2 ⟨hx, by rintro (h | h); exacts [hxs h, hxt h]⟩
    set W := {u | Reach (G.deleteVerts {s, t}) x u} with hW
    have hWG : ∀ u ∈ W, u ∈ V(G) ∧ u ∉ ({s, t} : Set α) := fun u hu => mem_deleteVerts.1 (Reach.right_mem hu)
    have hWc : ∀ e a b, G.IsLink e a b → a ∈ W → b ∉ ({s, t} : Set α) → b ∈ W := fun e a b hl ha hb =>
      Reach.trans ha (Reach.of_link (deleteVerts_link.2 ⟨hl, (hWG a ha).2, hb⟩))
    have hstV : ({s, t} : Set α) ⊆ V(G) := Set.insert_subset hr.left_mem (Set.singleton_subset_iff.2 hr.right_mem)
    have hA : ∀ e a b, G.IsLink e a b → a ∈ W ∪ {s, t} → a ∉ ({s, t} : Set α) → b ∈ W ∪ {s, t} := by
      intro e a b hl ha hac
      by_cases hb : b ∈ ({s, t} : Set α)
      · exact Or.inr hb
      · exact Or.inl (hWc e a b hl (ha.resolve_right hac) hb)
    have hB : ∀ e a b, G.IsLink e a b → a ∈ V(G) \ W → a ∉ ({s, t} : Set α) → b ∈ V(G) \ W := by
      intro e a b hl ha hac
      exact ⟨hl.right_mem, fun hb => ha.2 (hWc e b a hl.symm hb hac)⟩
    have hAV : W ∪ {s, t} ⊆ V(G) := Set.union_subset (fun u hu => (hWG u hu).1) hstV
    have hg : Glue G (G.induce (W ∪ {s, t})) (G.induce (V(G) \ W)) {s, t} := by
      refine glue_of_parts ?_ ?_ ?_ hA
      · ext u
        constructor
        · rintro (h | h); exacts [hAV h, h.1]
        · intro h; by_cases hu : u ∈ W; exacts [Or.inl (Or.inl hu), Or.inr ⟨h, hu⟩]
      · ext u
        constructor
        · rintro ⟨h | h, h'⟩; exacts [absurd h h'.2, h]
        · exact fun h => ⟨Or.inr h, hstV h, fun h' => (hWG u h').2 h⟩
      · intro e a b hl ha hb
        have hne := hGf.ne hl
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact hne rfl
        · rw [Set.mem_singleton_iff] at hb; subst hb; exact he e hl
        · rw [Set.mem_singleton_iff] at ha; subst ha; exact he e hl.symm
        · exact hne ((Set.mem_singleton_iff.1 ha).trans (Set.mem_singleton_iff.1 hb).symm)
    -- both parts satisfy the hypotheses
    have two : ∀ A : Set α, A ⊆ V(G) → (∀ e a b, G.IsLink e a b → a ∈ A → a ∉ ({s, t} : Set α) → b ∈ A) → Two (G.induce A) s t := by
      intro A hAV hA d v hv hvd
      have key : ∀ z, z = s ∨ z = t → Reach (G.deleteVerts {d}) v z →
          Reach ((G.induce A).deleteVerts {d}) v s ∨ Reach ((G.induce A).deleteVerts {d}) v t := by
        intro z hz h
        rcases part_reach hA hv h with h | ⟨c', rfl | hc', h⟩
        · rcases hz with rfl | rfl
          · exact Or.inl h.2
          · exact Or.inr h.2
        · exact Or.inl h
        · exact Or.inr ((Set.mem_singleton_iff.1 hc') ▸ h)
      exact (h2 d v (hAV hv) hvd).elim (key s (Or.inl rfl)) (key t (Or.inr rfl))
    have rea : ∀ A : Set α, Two (G.induce A) s t → ∀ v ∈ A, v ≠ s → v ≠ t → Reach (G.induce A) s t := by
      intro A h2 v hv hvs hvt
      have h3 := (h2 s v hv hvs).resolve_left fun h => (mem_deleteVerts.1 h.right_mem).2 rfl
      have h4 := (h2 t v hv hvt).resolve_right fun h => (mem_deleteVerts.1 h.right_mem).2 rfl
      exact h4.of_delete.symm.trans h3.of_delete
    have out : ∀ A : Set α, A ⊆ V(G) → Out H (G.induce A) s t := by
      intro A hAV
      obtain ⟨P, hP, hsP, hPG, h⟩ := ho
      exact ⟨P, hP, hsP, fun u hu => hPG ⟨hu.1, hAV hu.2⟩, h⟩
    have t1 := two _ hAV hA
    have t2 := two _ Set.sdiff_subset hB
    have r1 := rea _ t1 x (Or.inl (Reach.refl hxV)) hxs hxt
    have r2 := rea _ t2 y ⟨hy, hxy⟩ hys hyt
    obtain ⟨n1, n2⟩ := hsum hg (exists_edge_of_reach (hGf.mono hg.le₁) r1 hst) (exists_edge_of_reach (hGf.mono hg.le₂) r2 hst)
    obtain ⟨X, hX⟩ := ih _ s t n1 (hg.le₁.trans hG) hst r1 t1 (out _ hAV)
    obtain ⟨Y, hY⟩ := ih _ s t n2 (hg.le₂.trans hG) hst r2 t2 (out _ Set.sdiff_subset)
    exact ⟨_, .par hX hY hg⟩

/-- A nonseparable graph without `K_4` minor is the network of an expression, with the ends of any edge as terminals. -/
theorem exists_expr (hG : IsFiniteLoopless G) (hns : IsNonseparable G)
    (hK : ¬ Mnr 2 (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))) G) {e : β} (he : G.IsLink e s t) : ∃ X, Real X G s t := by
  have hst := hG.ne he
  refine exists_real hG hK _ G s t le_rfl le_rfl hst (Reach.of_link he) (fun c v hv hvc => ?_)
    ⟨{s}, Set.singleton_subset_iff.2 he.left_mem, rfl, Set.inter_subset_left, conn_singleton, s, rfl, e, he.symm⟩
  by_cases hcG : c ∈ V(G)
  · have h1 := hns.2.2 c hcG
    by_cases hcs : c = s
    · exact Or.inr (h1.reach (mem_deleteVerts.2 ⟨hv, hvc⟩) (mem_deleteVerts.2 ⟨he.right_mem, fun h => hst (hcs.symm.trans h.symm)⟩))
    · exact Or.inl (h1.reach (mem_deleteVerts.2 ⟨hv, hvc⟩) (mem_deleteVerts.2 ⟨he.left_mem, fun h => hcs h.symm⟩))
  · left
    obtain ⟨p, hp⟩ := hns.1.reach hv he.left_mem
    exact ⟨p, hp.deleteVerts fun v hv h => hcG (Set.mem_singleton_iff.1 h ▸ hp.support_mem hv)⟩

end SpanningTreesIsometricSubgraphsNetwork
