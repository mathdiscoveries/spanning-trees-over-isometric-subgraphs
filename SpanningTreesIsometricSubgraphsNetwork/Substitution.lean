/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import SpanningTreesIsometricSubgraphsNetwork.Networks

/-!
# Network substitution

`G` is a finite loopless graph and an expansion of the finite connected loopless graph `Q` by networks
`R e`. A shortest terminal path is chosen in every network. The graph `pathCore` formed by these paths together with all
vertices of `Q` is a subdivision of `Q` and an isometric subgraph of `G`. A random spanning tree of `Q`
gives one of `pathCore`: the path of an edge outside the tree loses one edge, chosen with probability proportional to its
length. Then Part (I) gives the estimate `Str.substitute` for `G`.
-/

@[expose] public section

open scoped Graph

noncomputable section

namespace SpanningTreesIsometricSubgraphsNetwork

variable {α β γ : Type} {G : Graph α β} {Q : Graph α γ} {R : γ → Graph α β} {s t : γ → α} {ℓ : β → ℝ} {l : γ → ℝ}
  {p : γ → List (β × α)}

/-- A random element of a finite set with probabilities proportional to positive weights. -/
theorem Law.exists_weighted {A : Type} [DecidableEq A] (u : Finset A) (hu : u.Nonempty) (w : A → ℝ) (hw : ∀ a ∈ u, 0 < w a) :
    ∃ ν : Law A, ν.All (· ∈ u) ∧ ∀ a ∈ u, ν.E (fun b => if b = a then 1 else 0) = w a / ∑ b ∈ u, w b := by
  have hs : 0 < ∑ b ∈ u, w b := Finset.sum_pos hw hu
  have h1 : ∑ a : u, w a / ∑ b ∈ u, w b = 1 := by
    rw [← Finset.sum_div, Finset.sum_coe_sort u w, div_self hs.ne']
  let ν : Law A :=
    { Ω := u
      w := fun a => w a / ∑ b ∈ u, w b
      val := Subtype.val
      nonneg := fun a => (div_pos (hw a a.2) hs).le
      sum_one := h1 }
  refine ⟨ν, fun a => a.2, fun a ha => ?_⟩
  refine (Finset.sum_coe_sort u fun b => w b / (∑ b ∈ u, w b) * if b = a then 1 else 0).trans ?_
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (fun h => absurd ha h)]
  simp

theorem walk_split_edge {G : Graph α β} {x y : α} {p : List (β × α)} (h : IsWalk G x p y) {a : β × α} (ha : a ∈ p) :
    ∃ p₁ p₂ u, p = p₁ ++ a :: p₂ ∧ IsWalk G x p₁ u ∧ G.IsLink a.1 u a.2 ∧ IsWalk G a.2 p₂ y := by
  induction p generalizing x with
  | nil => simp at ha
  | cons b p ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨[], p, x, rfl, ⟨h.1.left_mem, rfl⟩, h.1, h.2⟩
    · obtain ⟨p₁, p₂, u, rfl, h1, h2, h3⟩ := ih h.2 ha
      exact ⟨b :: p₁, p₂, u, rfl, ⟨h.1, h1⟩, h2, h3⟩

theorem path_edges_nodup {G : Graph α β} {x y : α} {p : List (β × α)} (h : IsPath G x p y) : (p.map Prod.fst).Nodup := by
  induction p generalizing x with
  | nil => simp
  | cons a p ih =>
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun ha => ?_, ih h.tail⟩
    obtain ⟨b, hb, hba⟩ := List.mem_map.1 ha
    obtain ⟨p₁, p₂, u, hp, h1, h2, h3⟩ := walk_split_edge h.1.2 hb
    have hx : x ∉ walkSupport a.2 p := by
      have := h.2
      rw [walkSupport_cons, List.nodup_cons] at this
      exact this.1
    rw [hba] at h2
    rcases h.1.1.left_eq_or_eq h2 with h4 | h4
    · refine hx ?_
      rw [hp, mem_walkSupport_append h1]; exact Or.inl (h4 ▸ h1.end_mem_walkSupport)
    · refine hx ?_
      rw [mem_walkSupport]; exact Or.inr ⟨b, hb, h4.symm⟩

/-- A choice of shortest terminal paths `p e`, of length `l e`, in the networks of an expansion. -/
structure Paths (G : Graph α β) (Q : Graph α γ) (R : γ → Graph α β) (s t : γ → α) (ℓ : β → ℝ) (l : γ → ℝ)
    (p : γ → List (β × α)) : Prop where
  fin : IsFiniteLoopless G
  coreFin : IsFiniteLoopless Q
  exp : IsExpansion G Q R s t
  pos : ∀ f ∈ E(G), 0 < ℓ f
  path : ∀ e ∈ E(Q), IsPath (R e) (s e) (p e) (t e)
  len : ∀ e ∈ E(Q), walkLength ℓ (p e) = l e
  short : ∀ e ∈ E(Q), l e = pathDist (R e) ℓ (s e) (t e)

/-- The union of the chosen paths together with all vertices of `Q`. -/
def pathCore (G : Graph α β) (Q : Graph α γ) (s : γ → α) (p : γ → List (β × α)) : Graph α β :=
  (G.restrict {f | ∃ e ∈ E(Q), f ∈ (p e).map Prod.fst}).induce (V(Q) ∪ {x | ∃ e ∈ E(Q), x ∈ walkSupport (s e) (p e)})

section

variable (hP : Paths G Q R s t ℓ l p)
include hP

theorem Paths.netPos {e : γ} (he : e ∈ E(Q)) : ∀ f ∈ E(R e), 0 < ℓ f :=
  fun f hf => hP.pos f ((hP.exp.net_le he).edgeSet_mono hf)

theorem Paths.len_pos {e : γ} (he : e ∈ E(Q)) : 0 < l e := by
  rw [← hP.len e he]
  have h1 := hP.path e he
  have hne := (hP.exp.network e he).2.2.2.2
  cases hp : p e with
  | nil => rw [hp] at h1; exact absurd h1.1.2 hne
  | cons a q =>
    rw [hp] at h1
    rw [walkLength_cons]
    have h2 := hP.netPos he _ h1.1.1.edge_mem
    have h3 : 0 ≤ walkLength ℓ q := walkLength_nonneg fun b hb => (hP.netPos he _ (h1.1.2.edge_mem hb)).le
    linarith

theorem Paths.supp_mem {e : γ} (he : e ∈ E(Q)) {x : α} (hx : x ∈ walkSupport (s e) (p e)) : x ∈ V(R e) :=
  (hP.path e he).1.support_mem hx

theorem pathCore_le : pathCore G Q s p ≤ G := by
  refine ⟨?_, fun f x y hl => hl.1.2⟩
  rintro x (hx | ⟨e, he, hx⟩)
  · rw [hP.exp.vertexSet_eq]; exact Or.inl hx
  · exact (hP.exp.net_le he).vertexSet_mono (hP.supp_mem he hx)

theorem Paths.stop_mem {e : γ} (he : e ∈ E(Q)) : t e ∈ walkSupport (s e) (p e) := (hP.path e he).1.end_mem_walkSupport

/-- The core of paths meets a network in its path. -/
theorem Paths.mem_core {e : γ} (he : e ∈ E(Q)) {x : α} (hx : x ∈ V(R e)) (hxX : x ∈ V(pathCore G Q s p)) :
    x ∈ walkSupport (s e) (p e) := by
  have hterm : x = s e ∨ x = t e → x ∈ walkSupport (s e) (p e) := by
    rintro (rfl | rfl)
    · exact start_mem_walkSupport
    · exact hP.stop_mem he
  rcases hxX with h | ⟨e', he', h⟩
  · exact hterm (hP.exp.core_mem he hx h)
  · by_cases hee : e = e'
    · exact hee ▸ h
    · exact hterm (hP.exp.common he he' hee hx (hP.supp_mem he' h))

/-- The chosen path inside the union of the paths. -/
theorem Paths.trail_le {e : γ} (he : e ∈ E(Q)) : trail (R e) (s e) (p e) ≤ pathCore G Q s p :=
  ⟨fun _ hx => Or.inr ⟨e, he, hx⟩, fun _ _ _ hl => ⟨⟨⟨e, he, hl.1.1⟩, hl.1.2.mono (hP.exp.net_le he)⟩,
    Or.inr ⟨e, he, hl.2.1⟩, Or.inr ⟨e, he, hl.2.2⟩⟩⟩

theorem Paths.core_conn (hQ : IsConn Q) : IsConn (pathCore G Q s p) := by
  obtain ⟨c, hc⟩ := hQ.1
  have h1 : ∀ x ∈ V(Q), Reach (pathCore G Q s p) x c := by
    intro x hx
    refine Reach.symm ((hQ.reach hc hx).closed (W := {x | Reach (pathCore G Q s p) c x}) (fun e u v hl hu => ?_)
      (.refl (Or.inl hc)))
    have he := hl.edge_mem
    have h2 : Reach (pathCore G Q s p) (s e) (t e) := ⟨_, (trail_walk (hP.path e he).1).mono (hP.trail_le he)⟩
    rcases hl.eq_and_eq_or_eq_and_eq (hP.exp.ends e he) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Reach.trans hu h2
    · exact Reach.trans hu h2.symm
  refine isConn_of_center c (Or.inl hc) ?_
  rintro x (hx | ⟨e, he, hx⟩)
  · exact h1 x hx
  · exact (((trail_conn (hP.path e he).1).reach hx start_mem_walkSupport).mono (hP.trail_le he)).trans
      (h1 _ (hP.exp.start_mem he))

theorem Paths.corePos : ∀ f ∈ E(pathCore G Q s p), 0 < ℓ f :=
  fun f hf => hP.pos f ((pathCore_le hP).edgeSet_mono hf)

/-- For connected `Q`, `pathCore` is isometric in `G`. -/
theorem Paths.isometric (hQ : IsConn Q) {x y : α} (hx : x ∈ V(pathCore G Q s p)) (hy : y ∈ V(pathCore G Q s p)) :
    pathDist (pathCore G Q s p) ℓ x y = pathDist G ℓ x y := by
  have hc := hP.core_conn hQ
  have hle := pathCore_le hP
  have hpos := hP.corePos
  refine le_antisymm ?_ (pathDist_mono hP.pos hle (hc.reach hx hy))
  -- distances inside one network
  have hnet : ∀ e ∈ E(Q), ∀ u ∈ walkSupport (s e) (p e), ∀ v ∈ walkSupport (s e) (p e),
      pathDist (pathCore G Q s p) ℓ u v ≤ pathDist (R e) ℓ u v := by
    intro e he u hu v hv
    rw [← trail_isometric (hP.netPos he) (hP.path e he).1 ((hP.len e he).trans (hP.short e he)) hu hv]
    exact pathDist_mono hpos (hP.trail_le he) ((trail_conn (hP.path e he).1).reach hu hv)
  have key : ∀ (q : List (β × α)) (v : α) (L : ℝ), IsWalk G v q y →
      (v ∈ V(pathCore G Q s p) → pathDist (pathCore G Q s p) ℓ x v ≤ L) →
      (∀ e ∈ E(Q), v ∈ V(R e) → ∃ u ∈ walkSupport (s e) (p e), pathDist (pathCore G Q s p) ℓ x u + pathDist (R e) ℓ u v ≤ L) →
      pathDist (pathCore G Q s p) ℓ x y ≤ L + walkLength ℓ q := by
    intro q
    induction q with
    | nil => intro v L hq h1 _; rw [hq.2] at h1; simpa [walkLength] using h1 hy
    | cons a q ih =>
      intro v L hq h1 h2
      rw [walkLength_cons, ← add_assoc]
      obtain ⟨e, he, hl⟩ := (hP.exp.isLink_iff _ _ _).1 hq.1
      obtain ⟨u, hu, h3⟩ := h2 e he hl.left_mem
      have hRc := (hP.exp.network e he).2.1
      have h4 := pathDist_triangle (hP.netPos he) (hRc.reach (hP.supp_mem he hu) hl.left_mem) (.of_link hl)
      have h5 := pathDist_link (hP.netPos he) hl
      have h6 : a.2 ∈ V(pathCore G Q s p) → pathDist (pathCore G Q s p) ℓ x a.2 ≤ L + ℓ a.1 := by
        intro ha
        have h7 := hP.mem_core he hl.right_mem ha
        have h8 := hnet e he u hu a.2 h7
        have h9 := pathDist_triangle hpos (hc.reach hx (Or.inr ⟨e, he, hu⟩)) (hc.reach (Or.inr ⟨e, he, hu⟩) ha)
        linarith
      refine ih a.2 (L + ℓ a.1) hq.2 h6 fun e' he' ha => ?_
      by_cases hee : e' = e
      · subst hee; exact ⟨u, hu, by linarith⟩
      · have h7 : a.2 ∈ walkSupport (s e') (p e') := by
          rcases hP.exp.common he' he hee ha hl.right_mem with h | h
          · rw [h]; exact start_mem_walkSupport
          · rw [h]; exact hP.stop_mem he'
        refine ⟨a.2, h7, ?_⟩
        rw [pathDist_self (hP.netPos he') ha, add_zero]
        exact h6 (Or.inr ⟨e', he', h7⟩)
  refine le_pathDist ((hc.reach hx hy).mono hle) fun q hq => ?_
  have h0 : pathDist (pathCore G Q s p) ℓ x x = 0 := pathDist_self hpos hx
  have := key q x 0 hq (fun _ => h0.le) fun e he hxe => ⟨x, hP.mem_core he hxe hx, by
    rw [h0, pathDist_self (hP.netPos he) hxe, add_zero]⟩
  linarith

/-- Every component of the rest is a component of the rest of one network. -/
theorem Paths.component {F : Graph α β} (hF : IsComponent F (G.deleteVerts V(pathCore G Q s p))) :
    ∃ e ∈ E(Q), IsComponent F ((R e).deleteVerts {x | x ∈ walkSupport (s e) (p e)}) := by
  obtain ⟨⟨hle, hc⟩, hmax⟩ := hF
  obtain ⟨v, hv⟩ := hc.1
  have hv' := mem_deleteVerts.1 (hle.vertexSet_mono hv)
  obtain ⟨e, he, hve⟩ : ∃ e ∈ E(Q), v ∈ V(R e) := by
    have h := hv'.1
    rw [hP.exp.vertexSet_eq] at h
    rcases h with h | h
    · exact absurd (Or.inl h) hv'.2
    · simpa using h
  -- a vertex of the network outside the core of paths has all its edges in the network
  have hstay : ∀ f u w, G.IsLink f u w → u ∉ V(pathCore G Q s p) → u ∈ V(R e) → (R e).IsLink f u w := by
    intro f u w hl huX hu
    refine hP.exp.link_of_mem he hl ?_
    by_contra hf
    rcases hP.exp.boundary he hl hu hf with h | h
    · exact huX (h ▸ Or.inr ⟨e, he, start_mem_walkSupport⟩)
    · exact huX (h ▸ Or.inr ⟨e, he, hP.stop_mem he⟩)
  have hX : ∀ u, u ∉ V(pathCore G Q s p) → u ∉ {x | x ∈ walkSupport (s e) (p e)} := fun u hu h => hu (Or.inr ⟨e, he, h⟩)
  have h1 : ∀ u ∈ V(F), u ∈ V(R e) := fun u hu => (hc.reach hv hu).closed (W := V(R e)) (fun f a b hl ha => by
    have h2 := deleteVerts_link.1 (hl.mono hle)
    exact (hstay f a b h2.1 h2.2.1 ha).right_mem) hve
  have hFle : F ≤ (R e).deleteVerts {x | x ∈ walkSupport (s e) (p e)} := by
    refine ⟨fun u hu => mem_deleteVerts.2 ⟨h1 u hu, hX u (mem_deleteVerts.1 (hle.vertexSet_mono hu)).2⟩, fun f a b hl => ?_⟩
    have h2 := deleteVerts_link.1 (hl.mono hle)
    exact deleteVerts_link.2 ⟨hstay f a b h2.1 h2.2.1 (h1 a hl.left_mem), hX a h2.2.1, hX b h2.2.2⟩
  refine ⟨e, he, ⟨hFle, hc⟩, fun K hK hFK => hmax ⟨hK.1.trans ?_, hK.2⟩ hFK⟩
  refine ⟨fun u hu => ?_, fun f a b hl => ?_⟩
  · rw [mem_deleteVerts] at hu ⊢
    exact ⟨(hP.exp.net_le he).vertexSet_mono hu.1, fun h => hu.2 (hP.mem_core he hu.1 h)⟩
  · rw [deleteVerts_link] at hl ⊢
    exact ⟨hl.1.mono (hP.exp.net_le he), fun h => hl.2.1 (hP.mem_core he hl.1.left_mem h),
      fun h => hl.2.2 (hP.mem_core he hl.1.right_mem h)⟩

/-- The edges of the union of the paths that stay: `F` is the edge set of the tree of `Q`, and `c e` is the edge that the path of
`e` loses for `e ∉ F`. -/
def keptEdges (Q : Graph α γ) (p : γ → List (β × α)) (F : Set γ) (c : γ → β) : Set β :=
  {f | ∃ e ∈ E(Q), f ∈ (p e).map Prod.fst ∧ (e ∈ F ∨ f ≠ c e)}

theorem Paths.edge_unique {e e' : γ} (he : e ∈ E(Q)) (he' : e' ∈ E(Q)) {f : β} (hf : f ∈ (p e).map Prod.fst)
    (hf' : f ∈ (p e').map Prod.fst) : e = e' := by
  by_contra h
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hf
  obtain ⟨a', ha', h1⟩ := List.mem_map.1 hf'
  exact Set.disjoint_left.1 (hP.exp.edges e he e' he' h) ((hP.path e he).1.edge_mem ha) (h1 ▸ (hP.path e' he').1.edge_mem ha')

/-- A piece of a path that avoids the lost edge is a walk of the tree. -/
theorem Paths.piece {F : Set γ} {c : γ → β} {e : γ} (he : e ∈ E(Q)) {u v : α} {q : List (β × α)}
    (hq : IsWalk (R e) u q v) (hqp : ∀ a ∈ q, a.1 ∈ (p e).map Prod.fst) (hqs : ∀ x ∈ walkSupport u q, x ∈ walkSupport (s e) (p e))
    (h : e ∈ F ∨ ∀ a ∈ q, a.1 ≠ c e) : IsWalk ((pathCore G Q s p).restrict (keptEdges Q p F c)) u q v := by
  refine hq.transfer (K := (pathCore G Q s p).restrict (keptEdges Q p F c)) (Or.inr ⟨e, he, hqs _ start_mem_walkSupport⟩) ?_
  intro f a b hab ha hb hl
  refine ⟨⟨e, he, hqp _ hab, h.imp id fun h => h _ hab⟩, ⟨⟨⟨e, he, hqp _ hab⟩, hl.mono (hP.exp.net_le he)⟩,
    Or.inr ⟨e, he, hqs a ha⟩, Or.inr ⟨e, he, hqs b hb⟩⟩⟩

/-- The two pieces of a path around one of its edges. -/
theorem Paths.pieces {e : γ} (he : e ∈ E(Q)) {a : β × α} (ha : a ∈ p e) : ∃ p₁ p₂ u, p e = p₁ ++ a :: p₂ ∧
    IsWalk (R e) (s e) p₁ u ∧ (R e).IsLink a.1 u a.2 ∧ IsWalk (R e) a.2 p₂ (t e) ∧
    (∀ F : Set γ, ∀ c : γ → β, c e = a.1 → IsWalk ((pathCore G Q s p).restrict (keptEdges Q p F c)) (s e) p₁ u ∧
      IsWalk ((pathCore G Q s p).restrict (keptEdges Q p F c)) a.2 p₂ (t e)) := by
  have hpe := hP.path e he
  obtain ⟨p₁, p₂, u, hp, h1, h2, h3⟩ := walk_split_edge hpe.1 ha
  refine ⟨p₁, p₂, u, hp, h1, h2, h3, fun F c hc => ?_⟩
  have hnd := path_edges_nodup hpe
  rw [hp, List.map_append, List.map_cons, List.nodup_append] at hnd
  obtain ⟨-, h4, h5⟩ := hnd
  rw [List.nodup_cons] at h4
  have hsupp : ∀ x, x ∈ walkSupport (s e) p₁ ∨ x ∈ walkSupport a.2 p₂ → x ∈ walkSupport (s e) (p e) := by
    intro x hx
    rw [hp, mem_walkSupport_append h1, walkSupport_cons, List.mem_cons]
    rcases hx with hx | hx
    · exact Or.inl hx
    · exact Or.inr (Or.inr hx)
  refine ⟨hP.piece he h1 (fun b hb => ?_) (fun x hx => hsupp x (Or.inl hx)) (Or.inr fun b hb hbc => ?_),
    hP.piece he h3 (fun b hb => ?_) (fun x hx => hsupp x (Or.inr hx)) (Or.inr fun b hb hbc => ?_)⟩
  · rw [hp]; exact List.mem_map_of_mem (List.mem_append_left _ hb)
  · exact h5 _ (List.mem_map_of_mem hb) _ List.mem_cons_self (hbc.trans hc)
  · rw [hp]; exact List.mem_map_of_mem (List.mem_append_right _ (List.mem_cons_of_mem _ hb))
  · exact h4.1 (hc ▸ hbc ▸ List.mem_map_of_mem hb)

/-- In `pathCore` the number of retained edges plus one equals the number of vertices under the stated counting hypothesis. -/
theorem Paths.count {F : Set γ} {c : γ → β} (hc : ∀ e ∈ E(Q), c e ∈ (p e).map Prod.fst)
    (hF : (E(Q) ∩ F).ncard + 1 = V(Q).ncard) :
    (E(pathCore G Q s p) ∩ keptEdges Q p F c).ncard + 1 = V(pathCore G Q s p).ncard := by
  classical
  set qs : Finset γ := hP.coreFin.2.1.toFinset with hqs
  have hmem : ∀ e, e ∈ qs ↔ e ∈ E(Q) := fun e => Set.Finite.mem_toFinset _
  let D : γ → Finset β := fun e => ((p e).map Prod.fst).toFinset.filter fun f => e ∈ F ∨ f ≠ c e
  let I : γ → Finset α := fun e => (walkSupport (s e) (p e)).toFinset \ {s e, t e}
  have hlen : ∀ e ∈ E(Q), 1 ≤ (p e).length := by
    intro e he
    have := hc e he
    cases h : p e with
    | nil => rw [h] at this; simp at this
    | cons a q => simp
  have hD : ∀ e ∈ qs, (D e).card = ((p e).length - 1) + if e ∈ F then 1 else 0 := by
    intro e he
    have he' := (hmem e).1 he
    have h1 : ((p e).map Prod.fst).toFinset.card = (p e).length := by
      rw [List.toFinset_card_of_nodup (path_edges_nodup (hP.path e he')), List.length_map]
    have h2 := hlen e he'
    by_cases h : e ∈ F
    · have : D e = ((p e).map Prod.fst).toFinset := Finset.filter_true_of_mem fun f _ => Or.inl h
      rw [this, h1, ite_eq_left h]; omega
    · have : D e = ((p e).map Prod.fst).toFinset.erase (c e) := by
        ext f; simp only [D, Finset.mem_filter, Finset.mem_erase]; tauto
      rw [this, Finset.card_erase_of_mem (List.mem_toFinset.2 (hc e he')), h1, ite_eq_right h, add_zero]
  have hI : ∀ e ∈ qs, (I e).card = (p e).length - 1 := by
    intro e he
    have he' := (hmem e).1 he
    have h1 : (walkSupport (s e) (p e)).toFinset.card = (p e).length + 1 := by
      rw [List.toFinset_card_of_nodup (hP.path e he').2]; simp [walkSupport]
    have h2 : ({s e, t e} : Finset α) ⊆ (walkSupport (s e) (p e)).toFinset := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [List.mem_toFinset]
      rcases hx with rfl | rfl
      · exact start_mem_walkSupport
      · exact hP.stop_mem he'
    rw [Finset.card_sdiff_of_subset h2, h1, Finset.card_pair (hP.exp.network e he').2.2.2.2]
    omega
  have hE : E(pathCore G Q s p) ∩ keptEdges Q p F c = (qs.biUnion D : Finset β) := by
    ext f
    simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, D, Finset.mem_filter, List.mem_toFinset, exists_prop]
    constructor
    · rintro ⟨-, e, he, h⟩; exact ⟨e, (hmem e).2 he, h⟩
    · rintro ⟨e, he, hf, h⟩
      refine ⟨?_, e, (hmem e).1 he, hf, h⟩
      have h1 := hP.trail_le ((hmem e).1 he)
      refine h1.edgeSet_mono ?_
      rw [trail_edgeSet (hP.path e ((hmem e).1 he)).1]; exact hf
  have hV : V(pathCore G Q s p) = V(Q) ∪ (qs.biUnion I : Finset α) := by
    ext x
    simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, I, Finset.mem_sdiff, List.mem_toFinset, exists_prop,
      Finset.mem_insert, Finset.mem_singleton, Set.mem_union]
    constructor
    · rintro (h | ⟨e, he, h⟩)
      · exact Or.inl h
      · by_cases h1 : x = s e ∨ x = t e
        · rcases h1 with rfl | rfl
          · exact Or.inl (hP.exp.start_mem he)
          · exact Or.inl (hP.exp.stop_mem he)
        · exact Or.inr ⟨e, (hmem e).2 he, h, h1⟩
    · rintro (h | ⟨e, he, h, -⟩)
      · exact Or.inl h
      · exact Or.inr ⟨e, (hmem e).1 he, h⟩
  have hdisj : Disjoint V(Q) (qs.biUnion I : Finset α) := by
    rw [Set.disjoint_right]
    intro x hx hxQ
    simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, I, Finset.mem_sdiff, List.mem_toFinset, exists_prop,
      Finset.mem_insert, Finset.mem_singleton] at hx
    obtain ⟨e, he, h, h1⟩ := hx
    exact h1 (hP.exp.core_mem ((hmem e).1 he) (hP.supp_mem ((hmem e).1 he) h) hxQ)
  rw [hE, hV, Set.ncard_union_eq hdisj hP.coreFin.1 (Finset.finite_toSet _), Set.ncard_coe_finset, Set.ncard_coe_finset,
    Finset.card_biUnion, Finset.card_biUnion, Finset.sum_congr rfl hD, Finset.sum_congr rfl hI, Finset.sum_add_distrib, ← hF]
  · have : (E(Q) ∩ F).ncard = ∑ e ∈ qs, if e ∈ F then 1 else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, ← Set.ncard_coe_finset]
      congr 1; ext e; simp [hmem]
    rw [this]; omega
  · intro e he e' he' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    simp only [I, Finset.mem_sdiff, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton] at hx hx'
    exact hx.2 (hP.exp.common ((hmem e).1 he) ((hmem e').1 he') hne (hP.supp_mem ((hmem e).1 he) hx.1)
      (hP.supp_mem ((hmem e').1 he') hx'.1))
  · intro e he e' he' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro f hf hf'
    exact hne (hP.edge_unique ((hmem e).1 he) ((hmem e').1 he') (List.mem_toFinset.1 (Finset.mem_filter.1 hf).1)
      (List.mem_toFinset.1 (Finset.mem_filter.1 hf').1))

/-- Restricting `pathCore` to the retained edges gives a spanning tree of `pathCore`, and its distances between vertices of
`Q` are at most those of the tree of `Q`. -/
theorem Paths.tree (hQ : IsConn Q) {F : Set γ} {c : γ → β} (hc : ∀ e ∈ E(Q), c e ∈ (p e).map Prod.fst)
    (hF : IsSpanningTree (Q.restrict F) Q) :
    IsSpanningTree ((pathCore G Q s p).restrict (keptEdges Q p F c)) (pathCore G Q s p) ∧
      ∀ x ∈ V(Q), ∀ y ∈ V(Q), pathDist ((pathCore G Q s p).restrict (keptEdges Q p F c)) ℓ x y ≤ pathDist (Q.restrict F) l x y := by
  set X := (pathCore G Q s p).restrict (keptEdges Q p F c) with hX
  have hXpos : ∀ f ∈ E(X), 0 < ℓ f := pos_restrict hP.corePos
  obtain ⟨c₀, hc₀⟩ := hQ.1
  -- the paths of the edges of the tree are walks
  have hw : ∀ e ∈ E(Q), e ∈ F → IsWalk X (s e) (p e) (t e) := fun e he heF =>
    hP.piece he (hP.path e he).1 (fun a ha => List.mem_map_of_mem ha) (fun _ h => h) (Or.inl heF)
  have hlink : ∀ e u v, (Q.restrict F).IsLink e u v → Reach X u v ∧ pathDist X ℓ u v ≤ l e := by
    intro e u v hl
    have he := hl.2.edge_mem
    have h1 := hw e he hl.1
    have h2 := pathDist_le hXpos h1
    rw [hP.len e he] at h2
    rcases hl.2.eq_and_eq_or_eq_and_eq (hP.exp.ends e he) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨⟨_, h1⟩, h2⟩
    · exact ⟨Reach.symm ⟨_, h1⟩, by rw [pathDist_comm]; exact h2⟩
  have hQX : ∀ x ∈ V(Q), x ∈ V(X) := fun x hx => Or.inl hx
  have hreach : ∀ x ∈ V(Q), ∀ y ∈ V(Q), Reach X x y := by
    intro x hx y hy
    exact (hF.2.2.1.reach (x := x) (y := y) hx hy).closed (W := {y | Reach X x y}) (fun e a b hl ha =>
      Reach.trans ha (hlink e a b hl).1) (.refl (hQX x hx))
  refine ⟨isSpanningTree_restrict_iff.2 ⟨?_, hP.count hc hF.2.2.2⟩, fun x hx y hy => ?_⟩
  · refine isConn_of_center c₀ (hQX c₀ hc₀) ?_
    rintro x (hx | ⟨e, he, hx⟩)
    · exact hreach x hx c₀ hc₀
    · by_cases heF : e ∈ F
      · obtain ⟨p₁, p₂, -, h1, -⟩ := (hw e he heF).split hx
        exact (Reach.symm ⟨p₁, h1⟩).trans (hreach _ (hP.exp.start_mem he) c₀ hc₀)
      · obtain ⟨a, ha, hac⟩ := List.mem_map.1 (hc e he)
        obtain ⟨p₁, p₂, u, hp, h1, h2, h3, h4⟩ := hP.pieces he ha
        obtain ⟨h5, h6⟩ := h4 F c hac.symm
        rw [hp, mem_walkSupport_append h1, walkSupport_cons, List.mem_cons] at hx
        have h7 : x ∈ walkSupport (s e) p₁ ∨ x ∈ walkSupport a.2 p₂ := by
          rcases hx with hx | hx | hx
          · exact Or.inl hx
          · exact Or.inl (hx ▸ h1.end_mem_walkSupport)
          · exact Or.inr hx
        rcases h7 with h7 | h7
        · obtain ⟨q₁, q₂, -, h8, -⟩ := h5.split h7
          exact (Reach.symm ⟨q₁, h8⟩).trans (hreach _ (hP.exp.start_mem he) c₀ hc₀)
        · obtain ⟨q₁, q₂, -, -, h8⟩ := h6.split h7
          exact Reach.trans ⟨q₂, h8⟩ (hreach _ (hP.exp.stop_mem he) c₀ hc₀)
  · have h1 := le_mul_pathDist (G := Q.restrict F) (ℓ := l) (f := fun x y => pathDist X ℓ x y) zero_le_one
      (fun x hx => (pathDist_self hXpos (hQX x hx)).le)
      (fun x hx y hy z hz => pathDist_triangle hXpos (hreach x hx y hy) (hreach y hy z hz))
      (fun e x y hl => by rw [one_mul]; exact (hlink e x y hl).2) (hF.2.2.1.reach (x := x) (y := y) hx hy)
    rwa [one_mul] at h1

/-- A random spanning tree of `Q` gives one of `pathCore`, and the stretch grows by at most `2`. -/
theorem Paths.str_core (hQ : IsConn Q) {A : ℝ} (hA : Str Q l A) : Str (pathCore G Q s p) ℓ (A + 2) := by
  classical
  by_cases hβ : Nonempty β
  swap
  · refine ⟨Law.pure ∅, Law.all_pure ?_, fun f => (hβ ⟨f⟩).elim⟩
    have hE : E(pathCore G Q s p) = ∅ := Set.eq_empty_of_forall_notMem fun f => (hβ ⟨f⟩).elim
    have h1 := tree_of_vertex (hP.fin.mono (pathCore_le hP)) (hP.core_conn hQ) (by rw [hE]; simp)
    have h2 := h1.eq_restrict
    rw [hE] at h2
    exact h2 ▸ h1
  obtain ⟨μ, h1, h2⟩ := hA
  -- the edge that a path loses
  have h3 : ∀ e, ∃ ν : Law β, e ∈ E(Q) → ν.All (fun f => f ∈ (p e).map Prod.fst) ∧
      ∀ f ∈ (p e).map Prod.fst, ν.E (fun g => if g = f then 1 else 0) = ℓ f / l e := by
    intro e
    by_cases he : e ∈ E(Q)
    · have hne : ((p e).map Prod.fst).toFinset.Nonempty := by
        have := hP.len_pos he
        rw [← hP.len e he] at this
        cases h : p e with
        | nil => rw [h] at this; simp [walkLength] at this
        | cons a q => simp
      obtain ⟨ν, h4, h5⟩ := Law.exists_weighted ((p e).map Prod.fst).toFinset hne ℓ (fun f hf => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hf)
        exact hP.netPos he _ ((hP.path e he).1.edge_mem ha))
      refine ⟨ν, fun _ => ⟨fun ω => List.mem_toFinset.1 (h4 ω), fun f hf => ?_⟩⟩
      rw [h5 f (List.mem_toFinset.2 hf), List.sum_toFinset _ (path_edges_nodup (hP.path e he)), ← hP.len e he, walkLength,
        List.map_map]
      rfl
    · exact ⟨Law.pure hβ.some, fun h => absurd h he⟩
  choose ν hν using h3
  obtain ⟨π, hπ1, hπ2⟩ := Law.exists_family hP.coreFin.2.1 ν
  have hπ3 := hπ2 (fun e f => f ∈ (p e).map Prod.fst) fun e he => (hν e he).1
  refine ⟨(μ.prod π).map fun b => keptEdges Q p b.1 b.2, (h1.prod hπ3).map fun b hb => (hP.tree hQ hb.2 hb.1).1,
    fun f x y hl => ?_⟩
  obtain ⟨e, he, hf⟩ := hl.1.1
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hf
  have hle := hP.len_pos he
  have hla := hP.corePos _ hl.edge_mem
  obtain ⟨p₁, p₂, u, hp, h4, h5, h6, h7⟩ := hP.pieces he ha
  have hlen : l e = walkLength ℓ p₁ + (ℓ a.1 + walkLength ℓ p₂) := by
    rw [← hP.len e he, hp, walkLength_append, walkLength_cons]
  rw [Law.E_map, Law.E_prod]
  -- the bound for one outcome
  have h8 : ∀ F, IsSpanningTree (Q.restrict F) Q → ∀ c : γ → β, (∀ e ∈ E(Q), c e ∈ (p e).map Prod.fst) →
      pathDist ((pathCore G Q s p).restrict (keptEdges Q p F c)) ℓ x y ≤
        ℓ a.1 + (if c e = a.1 then 1 else 0) * (l e + pathDist (Q.restrict F) l (s e) (t e)) := by
    intro F hF c hc
    obtain ⟨h9, h10⟩ := hP.tree hQ hc hF
    have hXpos := pos_restrict (F := keptEdges Q p F c) hP.corePos
    split_ifs with hca
    · obtain ⟨h11, h12⟩ := h7 F c hca
      have hst := h10 _ (hP.exp.start_mem he) _ (hP.exp.stop_mem he)
      have hr := fun x hx y hy => h9.2.2.1.reach (x := x) (y := y) hx hy
      have hs' := h11.left_mem
      have hu' := h11.right_mem
      have ha' := h12.left_mem
      have ht' := h12.right_mem
      have h13 := pathDist_triangle hXpos (hr u hu' _ hs') (hr _ hs' a.2 ha')
      have h14 := pathDist_triangle hXpos (hr _ hs' _ ht') (hr _ ht' a.2 ha')
      have h15 := pathDist_le hXpos h11
      have h16 := pathDist_le hXpos h12
      rw [pathDist_comm] at h15 h16
      have h17 : pathDist ((pathCore G Q s p).restrict (keptEdges Q p F c)) ℓ x y =
          pathDist ((pathCore G Q s p).restrict (keptEdges Q p F c)) ℓ u a.2 := by
        rcases hl.1.2.eq_and_eq_or_eq_and_eq (h5.mono (hP.exp.net_le he)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact pathDist_comm
      rw [h17]; linarith
    · rw [zero_mul, add_zero]
      refine pathDist_link hXpos ⟨⟨e, he, hf, Or.inr (Ne.symm hca)⟩, hl⟩
  refine (Law.E_mono h1 fun F hF => (Law.E_mono hπ3 fun c hc => h8 F hF c hc).trans (le_of_eq ?_)).trans
    (b := μ.E fun F => ℓ a.1 + ℓ a.1 / l e * (l e + pathDist (Q.restrict F) l (s e) (t e))) ?_
  · rw [hπ1 e he (fun g => ℓ a.1 + (if g = a.1 then 1 else 0) * (l e + pathDist (Q.restrict F) l (s e) (t e))), Law.E_add,
      Law.E_const, Law.E_mul_right, (hν e he).2 _ hf]
  · rw [Law.E_add, Law.E_const, Law.E_mul, Law.E_add, Law.E_const]
    have h9 := h2 e _ _ (hP.exp.ends e he)
    have h10 : ℓ a.1 / l e * (l e + A * l e) = ℓ a.1 * (1 + A) := by field_simp
    have h11 := mul_le_mul_of_nonneg_left (add_le_add_right h9 (l e)) (div_pos hla hle).le
    linarith

end

/-- The substitution estimate. The length `l e` of an edge of `Q` is the distance of the terminals inside `R e`. -/
theorem Str.substitute (hG : IsFiniteLoopless G) (hQf : IsFiniteLoopless Q) (hQ : IsConn Q) (hE : IsExpansion G Q R s t)
    (hℓ : ∀ f ∈ E(G), 0 < ℓ f) {A M : ℝ} (hA1 : 1 ≤ A) (hM1 : 1 ≤ M)
    (hA : ∀ l : γ → ℝ, (∀ e ∈ E(Q), 0 < l e) → Str Q l A)
    (hM : ∀ e ∈ E(Q), ∀ q, IsPath (R e) (s e) q (t e) → ∀ F, IsComponent F ((R e).deleteVerts {x | x ∈ walkSupport (s e) q}) →
      Str F ℓ M) : Str G ℓ (171 * A * M) := by
  have h1 : ∀ e, ∃ q, e ∈ E(Q) → IsPath (R e) (s e) q (t e) ∧ walkLength ℓ q = pathDist (R e) ℓ (s e) (t e) := by
    intro e
    by_cases he : e ∈ E(Q)
    · obtain ⟨hf, hc, hs, ht, -⟩ := hE.network e he
      obtain ⟨q, hq⟩ := exists_shortest hf.1 hf.2.1 (fun f hf => hℓ f ((hE.net_le he).edgeSet_mono hf)) (hc.reach hs ht)
      exact ⟨q, fun _ => hq⟩
    · exact ⟨[], fun h => absurd h he⟩
  choose p hp using h1
  have hP : Paths G Q R s t ℓ (fun e => pathDist (R e) ℓ (s e) (t e)) p :=
    ⟨hG, hQf, hE, hℓ, fun e he => (hp e he).1, fun e he => (hp e he).2, fun _ _ => rfl⟩
  have hGc : IsConn G := by
    refine (hP.core_conn hQ).1.elim fun c hc => ?_
    have hcG := pathCore_le hP
    refine isConn_of_center c (hcG.vertexSet_mono hc) fun x hx => ?_
    have h2 : ∀ y ∈ V(pathCore G Q s p), Reach G y c := fun y hy => ((hP.core_conn hQ).reach hy hc).mono hcG
    rw [hE.vertexSet_eq] at hx
    rcases hx with hx | hx
    · exact h2 x (Or.inl hx)
    · obtain ⟨e, he, hx⟩ := Set.mem_iUnion₂.1 hx
      obtain ⟨-, hc', hs, -⟩ := hE.network e he
      exact ((hc'.reach hx hs).mono (hE.net_le he)).trans (h2 _ (Or.inl (hE.start_mem he)))
  have h2 := Str.extend hG hGc hℓ (pathCore_le hP) (fun x hx y hy => hP.isometric hQ hx hy) (hP.core_conn hQ)
    (show 1 ≤ A + 2 by linarith) hM1 (hP.str_core hQ (hA _ fun e he => hP.len_pos he)) fun F hF => by
      obtain ⟨e, he, h3⟩ := hP.component hF
      exact hM e he _ (hP.path e he) F h3
  exact h2.mono hℓ (by nlinarith)

end SpanningTreesIsometricSubgraphsNetwork
