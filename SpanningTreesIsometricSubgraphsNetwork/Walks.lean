/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpanningTreesIsometricSubgraphsNetwork.Defs
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Tactic.Linarith

/-!
# Walks and distances in multigraphs

Joining, reversing, cutting and transferring walks, and the shortest-path distance `pathDist` for positive edge lengths.
-/

@[expose] public section

open scoped Graph

noncomputable section

namespace SpanningTreesIsometricSubgraphsNetwork

variable {α β : Type} {G H K : Graph α β} {x y z : α} {p q : List (β × α)}

/-- `Reach G x y`: some walk of `G` leads from `x` to `y`. -/
def Reach (G : Graph α β) (x y : α) : Prop := ∃ p, IsWalk G x p y

theorem mem_walkSupport {v : α} : v ∈ walkSupport x p ↔ v = x ∨ ∃ a ∈ p, a.2 = v := by
  simp [walkSupport]

theorem walkSupport_cons {a : β × α} : walkSupport x (a :: p) = x :: walkSupport a.2 p := by
  simp [walkSupport]

theorem start_mem_walkSupport : x ∈ walkSupport x p := by simp [walkSupport]

theorem IsWalk.left_mem (h : IsWalk G x p y) : x ∈ V(G) := by
  cases p with
  | nil => exact h.1
  | cons a p => exact h.1.left_mem

theorem IsWalk.right_mem (h : IsWalk G x p y) : y ∈ V(G) := by
  induction p generalizing x with
  | nil => exact h.2 ▸ h.1
  | cons a p ih => exact ih h.2

theorem IsWalk.end_mem_walkSupport (h : IsWalk G x p y) : y ∈ walkSupport x p := by
  induction p generalizing x with
  | nil => simp [walkSupport, h.2]
  | cons a p ih => rw [walkSupport_cons]; exact List.mem_cons_of_mem _ (ih h.2)

theorem isWalk_nil (h : x ∈ V(G)) : IsWalk G x [] x := ⟨h, rfl⟩

theorem isWalk_single {e : β} (h : G.IsLink e x y) : IsWalk G x [(e, y)] y := ⟨h, h.right_mem, rfl⟩

theorem IsWalk.append (h : IsWalk G x p y) (h' : IsWalk G y q z) : IsWalk G x (p ++ q) z := by
  induction p generalizing x with
  | nil => obtain ⟨-, rfl⟩ := h; exact h'
  | cons a p ih => exact ⟨h.1, ih h.2⟩

theorem mem_walkSupport_append (h : IsWalk G x p y) {v : α} :
    v ∈ walkSupport x (p ++ q) ↔ v ∈ walkSupport x p ∨ v ∈ walkSupport y q := by
  induction p generalizing x with
  | nil => obtain ⟨-, rfl⟩ := h; simp [walkSupport]
  | cons a p ih =>
    rw [List.cons_append, walkSupport_cons, walkSupport_cons, List.mem_cons, List.mem_cons, ih h.2, or_assoc]

theorem walkLength_append (ℓ : β → ℝ) : walkLength ℓ (p ++ q) = walkLength ℓ p + walkLength ℓ q := by
  simp [walkLength]

theorem walkLength_cons (ℓ : β → ℝ) (a : β × α) : walkLength ℓ (a :: p) = ℓ a.1 + walkLength ℓ p := by
  simp [walkLength]

theorem IsWalk.edge_mem (h : IsWalk G x p y) {a : β × α} (ha : a ∈ p) : a.1 ∈ E(G) := by
  induction p generalizing x with
  | nil => simp at ha
  | cons b p ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact h.1.edge_mem
    · exact ih h.2 ha

theorem IsWalk.support_mem (h : IsWalk G x p y) {v : α} (hv : v ∈ walkSupport x p) : v ∈ V(G) := by
  induction p generalizing x with
  | nil => simp [walkSupport] at hv; exact hv ▸ h.1
  | cons b p ih =>
    rw [walkSupport_cons] at hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact h.1.left_mem
    · exact ih h.2 hv

/-- A walk is a walk of another graph if its starting vertex belongs to that graph and each of its steps is a link there. -/
theorem IsWalk.transfer (h : IsWalk G x p y) (hx : x ∈ V(K))
    (hl : ∀ e a b, (e, b) ∈ p → a ∈ walkSupport x p → b ∈ walkSupport x p → G.IsLink e a b → K.IsLink e a b) :
    IsWalk K x p y := by
  induction p generalizing x with
  | nil => exact ⟨hx, h.2⟩
  | cons a p ih =>
    have h1 : K.IsLink a.1 x a.2 := hl _ _ _ (by simp) start_mem_walkSupport
      (by rw [walkSupport_cons]; exact List.mem_cons_of_mem _ start_mem_walkSupport) h.1
    refine ⟨h1, ih h.2 h1.right_mem fun e u v he hu hv huv => hl e u v (List.mem_cons_of_mem _ he) ?_ ?_ huv⟩ <;>
    · rw [walkSupport_cons]; exact List.mem_cons_of_mem _ (by assumption)

theorem IsWalk.mono (h : IsWalk H x p y) (hle : H ≤ G) : IsWalk G x p y :=
  h.transfer (hle.vertexSet_mono h.left_mem) fun _ _ _ _ _ _ hl => hl.mono hle

theorem IsWalk.induce (h : IsWalk G x p y) {S : Set α} (hS : ∀ v ∈ walkSupport x p, v ∈ S) :
    IsWalk (G.induce S) x p y :=
  h.transfer (hS _ start_mem_walkSupport) fun _ _ _ _ ha hb hl => ⟨hl, hS _ ha, hS _ hb⟩

theorem IsWalk.deleteVerts (h : IsWalk G x p y) {S : Set α} (hS : ∀ v ∈ walkSupport x p, v ∉ S) :
    IsWalk (G.deleteVerts S) x p y :=
  h.transfer (by rw [Graph.vertexSet_deleteVerts]; exact ⟨h.left_mem, hS _ start_mem_walkSupport⟩)
    fun _ _ _ _ ha hb hl => (Graph.deleteVerts_isLink _ _).2 ⟨hl, hS _ ha, hS _ hb⟩

theorem IsWalk.restrict (h : IsWalk G x p y) {F : Set β} (hF : ∀ a ∈ p, a.1 ∈ F) : IsWalk (G.restrict F) x p y :=
  h.transfer h.left_mem fun _ _ _ he _ _ hl => ⟨hF _ he, hl⟩

theorem IsWalk.deleteEdges (h : IsWalk G x p y) {F : Set β} (hF : ∀ a ∈ p, a.1 ∉ F) :
    IsWalk (G.deleteEdges F) x p y :=
  h.transfer h.left_mem fun _ _ _ he _ _ hl => ⟨hl, hF _ he⟩

theorem IsWalk.closed (h : IsWalk G x p y) {W : Set α} (hW : ∀ e a b, G.IsLink e a b → a ∈ W → b ∈ W) (hx : x ∈ W) :
    ∀ v ∈ walkSupport x p, v ∈ W := by
  induction p generalizing x with
  | nil => simp [walkSupport, hx]
  | cons a p ih =>
    rw [walkSupport_cons]
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact hx
    · exact ih h.2 (hW _ _ _ h.1 hx) v hv

theorem IsWalk.reverse (h : IsWalk G x p y) :
    ∃ q, IsWalk G y q x ∧ (∀ ℓ : β → ℝ, walkLength ℓ q = walkLength ℓ p) ∧
      (∀ e, e ∈ q.map Prod.fst ↔ e ∈ p.map Prod.fst) ∧ ∀ v, v ∈ walkSupport y q ↔ v ∈ walkSupport x p := by
  induction p generalizing x with
  | nil => obtain ⟨hx, rfl⟩ := h; exact ⟨[], ⟨hx, rfl⟩, fun _ => rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩
  | cons a p ih =>
    obtain ⟨q, hq, h1, h2, h3⟩ := ih h.2
    refine ⟨q ++ [(a.1, x)], hq.append (isWalk_single h.1.symm), fun ℓ => ?_, fun e => ?_, fun v => ?_⟩
    · rw [walkLength_append, h1, walkLength_cons]; simp [walkLength, add_comm]
    · rw [List.map_append, List.mem_append, h2]; simp [or_comm]
    · rw [mem_walkSupport_append hq, h3, walkSupport_cons]
      simp only [walkSupport, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
      tauto

theorem IsWalk.split (h : IsWalk G x p y) {v : α} (hv : v ∈ walkSupport x p) :
    ∃ p₁ p₂, p = p₁ ++ p₂ ∧ IsWalk G x p₁ v ∧ IsWalk G v p₂ y := by
  induction p generalizing x with
  | nil =>
    simp [walkSupport] at hv; subst hv
    exact ⟨[], [], rfl, ⟨h.1, rfl⟩, h⟩
  | cons a p ih =>
    rw [walkSupport_cons] at hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact ⟨[], a :: p, rfl, ⟨h.left_mem, rfl⟩, h⟩
    · obtain ⟨p₁, p₂, rfl, h1, h2⟩ := ih h.2 hv
      exact ⟨a :: p₁, p₂, rfl, ⟨h.1, h1⟩, h2⟩

/-- Cut a walk at its first vertex in `S`. -/
theorem IsWalk.first_hit (h : IsWalk G x p y) {S : Set α} (hS : ∃ v ∈ walkSupport x p, v ∈ S) :
    ∃ z ∈ S, ∃ p₁ p₂, p = p₁ ++ p₂ ∧ IsWalk G x p₁ z ∧ IsWalk G z p₂ y ∧ ∀ v ∈ walkSupport x p₁, v ∈ S → v = z := by
  classical
  induction p generalizing x with
  | nil =>
    obtain ⟨v, hv, hvS⟩ := hS
    simp [walkSupport] at hv; subst hv
    exact ⟨v, hvS, [], [], rfl, ⟨h.1, rfl⟩, h, by simp [walkSupport]⟩
  | cons a p ih =>
    by_cases hx : x ∈ S
    · exact ⟨x, hx, [], a :: p, rfl, ⟨h.left_mem, rfl⟩, h, by simp [walkSupport]⟩
    · obtain ⟨z, hz, p₁, p₂, rfl, h1, h2, h3⟩ := ih h.2 (by
        obtain ⟨v, hv, hvS⟩ := hS
        rw [walkSupport_cons] at hv
        rcases List.mem_cons.1 hv with rfl | hv
        · exact absurd hvS hx
        · exact ⟨v, hv, hvS⟩)
      refine ⟨z, hz, a :: p₁, p₂, rfl, ⟨h.1, h1⟩, h2, fun v hv hvS => ?_⟩
      rw [walkSupport_cons] at hv
      rcases List.mem_cons.1 hv with rfl | hv
      · exact absurd hvS hx
      · exact h3 v hv hvS

theorem IsPath.tail {a : β × α} (h : IsPath G x (a :: p) y) : IsPath G a.2 p y := by
  refine ⟨h.1.2, ?_⟩
  have := h.2; rw [walkSupport_cons] at this
  exact (List.nodup_cons.1 this).2

/-- Every walk contains a simple path with the same ends. -/
theorem IsWalk.toPath (h : IsWalk G x p y) : ∃ q, IsPath G x q y ∧ q.Sublist p := by
  classical
  induction p generalizing x with
  | nil => exact ⟨[], ⟨h, by simp [walkSupport]⟩, List.Sublist.refl _⟩
  | cons a p ih =>
    obtain ⟨q, hq, hs⟩ := ih h.2
    by_cases hx : x ∈ walkSupport a.2 q
    · obtain ⟨p₁, p₂, rfl, h1, h2⟩ := hq.1.split hx
      refine ⟨p₂, ⟨h2, ?_⟩, ((List.sublist_append_right p₁ p₂).trans hs).cons a⟩
      have hn := hq.2
      clear hs hx h h2 hq
      induction p₁ generalizing a with
      | nil => obtain ⟨-, rfl⟩ := h1; exact hn
      | cons b p₁ ih =>
        rw [List.cons_append, walkSupport_cons] at hn
        exact ih b h1.2 (List.nodup_cons.1 hn).2
    · exact ⟨a :: q, ⟨⟨h.1, hq.1⟩, by rw [walkSupport_cons]; exact List.nodup_cons.2 ⟨hx, hq.2⟩⟩, hs.cons_cons a⟩

theorem walkSupport_subset_of_sublist (h : q.Sublist p) {v : α} (hv : v ∈ walkSupport x q) : v ∈ walkSupport x p := by
  rw [mem_walkSupport] at *
  rcases hv with h1 | ⟨a, ha, h1⟩
  · exact Or.inl h1
  · exact Or.inr ⟨a, h.subset ha, h1⟩

theorem walkLength_nonneg {ℓ : β → ℝ} (h : ∀ a ∈ p, 0 ≤ ℓ a.1) : 0 ≤ walkLength ℓ p := by
  apply List.sum_nonneg
  intro r hr
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hr
  exact h a ha

theorem walkLength_le_of_sublist {ℓ : β → ℝ} (h : q.Sublist p) (hp : ∀ a ∈ p, 0 ≤ ℓ a.1) :
    walkLength ℓ q ≤ walkLength ℓ p := by
  induction h with
  | slnil => exact le_refl _
  | cons a h ih =>
    rw [walkLength_cons]
    have := ih fun b hb => hp b (List.mem_cons_of_mem _ hb)
    have := hp a (by simp)
    linarith
  | cons_cons a h ih =>
    rw [walkLength_cons, walkLength_cons]
    have := ih fun b hb => hp b (List.mem_cons_of_mem _ hb)
    linarith

/-! ### Reachability -/

theorem Reach.refl (h : x ∈ V(G)) : Reach G x x := ⟨[], h, rfl⟩
theorem Reach.trans (h : Reach G x y) (h' : Reach G y z) : Reach G x z := by
  obtain ⟨p, hp⟩ := h; obtain ⟨q, hq⟩ := h'; exact ⟨_, hp.append hq⟩
theorem Reach.symm (h : Reach G x y) : Reach G y x := by
  obtain ⟨p, hp⟩ := h; obtain ⟨q, hq, -⟩ := hp.reverse; exact ⟨q, hq⟩
theorem Reach.mono (h : Reach H x y) (hle : H ≤ G) : Reach G x y := by
  obtain ⟨p, hp⟩ := h; exact ⟨p, hp.mono hle⟩
theorem Reach.left_mem (h : Reach G x y) : x ∈ V(G) := by obtain ⟨p, hp⟩ := h; exact hp.left_mem
theorem Reach.right_mem (h : Reach G x y) : y ∈ V(G) := by obtain ⟨p, hp⟩ := h; exact hp.right_mem
theorem Reach.of_link {e : β} (h : G.IsLink e x y) : Reach G x y := ⟨_, isWalk_single h⟩

/-- A set that contains the start of a walk and is closed under links contains the end. -/
theorem Reach.closed (h : Reach G x y) {W : Set α} (hW : ∀ e a b, G.IsLink e a b → a ∈ W → b ∈ W) (hx : x ∈ W) :
    y ∈ W := by
  obtain ⟨p, hp⟩ := h; exact hp.closed hW hx _ hp.end_mem_walkSupport

/-- A walk inside a set that is closed under the links of `G` is a walk of the induced subgraph. -/
theorem Reach.induce_closed (h : Reach G x y) {W : Set α} (hW : ∀ e a b, G.IsLink e a b → a ∈ W → b ∈ W)
    (hx : x ∈ W) : Reach (G.induce W) x y := by
  obtain ⟨p, hp⟩ := h; exact ⟨p, hp.induce (hp.closed hW hx)⟩

/-- A walk that has to leave `W` uses a link from `W` to its complement. -/
theorem Reach.exists_exit (h : Reach G x y) {W : Set α} (hx : x ∈ W) (hy : y ∉ W) :
    ∃ e a b, G.IsLink e a b ∧ a ∈ W ∧ b ∉ W := by
  by_contra hc
  push Not at hc
  exact hy (h.closed (W := W) (fun e a b hl ha => hc e a b hl ha) hx)

/-- Follow a walk up to its first vertex in `S`; the walk meets `S` only there. -/
theorem Reach.first_hit (h : Reach G x y) {S : Set α} (hy : y ∈ S) :
    ∃ z ∈ S, ∃ p, IsWalk G x p z ∧ (∀ v ∈ walkSupport x p, v ∈ S → v = z) := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨z, hz, p₁, p₂, -, h1, -, h3⟩ := hp.first_hit ⟨y, hp.end_mem_walkSupport, hy⟩
  exact ⟨z, hz, p₁, h1, h3⟩

theorem isConn_iff : IsConn G ↔ V(G).Nonempty ∧ ∀ x ∈ V(G), ∀ y ∈ V(G), Reach G x y := Iff.rfl

theorem IsConn.reach (h : IsConn G) (hx : x ∈ V(G)) (hy : y ∈ V(G)) : Reach G x y := h.2 x hx y hy

theorem isConn_of_center (c : α) (hc : c ∈ V(G)) (h : ∀ x ∈ V(G), Reach G x c) : IsConn G :=
  ⟨⟨c, hc⟩, fun x hx y hy => (h x hx).trans (h y hy).symm⟩

theorem IsConn.mono (h : IsConn H) (hle : H ≤ G) (hV : V(G) ⊆ V(H)) : IsConn G :=
  ⟨h.1.mono hle.vertexSet_mono, fun x hx y hy => Reach.mono (h.2 x (hV hx) y (hV hy)) hle⟩

/-- In a connected graph a nonempty proper set of vertices has a link to its complement. -/
theorem IsConn.exists_exit (h : IsConn G) {W : Set α} (hx : x ∈ V(G)) (hxW : x ∈ W) (hy : y ∈ V(G)) (hyW : y ∉ W) :
    ∃ e a b, G.IsLink e a b ∧ a ∈ W ∧ b ∉ W := (h.reach hx hy).exists_exit hxW hyW

/-! ### Distances -/

section dist

variable {ℓ : β → ℝ}

theorem pathDist_bddBelow (hℓ : ∀ e ∈ E(G), 0 < ℓ e) :
    BddBelow {r : ℝ | ∃ p, IsWalk G x p y ∧ r = walkLength ℓ p} := by
  refine ⟨0, ?_⟩
  rintro r ⟨p, hp, rfl⟩
  exact walkLength_nonneg fun a ha => (hℓ _ (hp.edge_mem ha)).le

theorem pathDist_le (hℓ : ∀ e ∈ E(G), 0 < ℓ e) (h : IsWalk G x p y) : pathDist G ℓ x y ≤ walkLength ℓ p :=
  csInf_le (pathDist_bddBelow hℓ) ⟨p, h, rfl⟩

theorem le_pathDist {c : ℝ} (h : Reach G x y) (hc : ∀ p, IsWalk G x p y → c ≤ walkLength ℓ p) :
    c ≤ pathDist G ℓ x y := by
  obtain ⟨p, hp⟩ := h
  refine le_csInf ⟨_, p, hp, rfl⟩ ?_
  rintro r ⟨q, hq, rfl⟩
  exact hc q hq

theorem pathDist_nonneg (hℓ : ∀ e ∈ E(G), 0 < ℓ e) : 0 ≤ pathDist G ℓ x y := by
  refine Real.sInf_nonneg ?_
  rintro r ⟨p, hp, rfl⟩
  exact walkLength_nonneg fun a ha => (hℓ _ (hp.edge_mem ha)).le

theorem pathDist_self (hℓ : ∀ e ∈ E(G), 0 < ℓ e) (hx : x ∈ V(G)) : pathDist G ℓ x x = 0 :=
  le_antisymm (by simpa [walkLength] using pathDist_le hℓ (isWalk_nil hx)) (pathDist_nonneg hℓ)

theorem pathDist_link (hℓ : ∀ e ∈ E(G), 0 < ℓ e) {e : β} (h : G.IsLink e x y) : pathDist G ℓ x y ≤ ℓ e := by
  simpa [walkLength] using pathDist_le hℓ (isWalk_single h)

theorem pathDist_comm : pathDist G ℓ x y = pathDist G ℓ y x := by
  unfold pathDist
  congr 1
  ext r
  constructor <;>
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨q, hq, h1, -⟩ := hp.reverse
    exact ⟨q, hq, (h1 ℓ).symm⟩

theorem finite_paths (hG : V(G).Finite) (hE : E(G).Finite) : {p | IsPath G x p y}.Finite := by
  have h1 : {l : List (β × α) | (∀ a ∈ l, a ∈ E(G) ×ˢ V(G)) ∧ l.length ≤ hG.toFinset.card}.Finite :=
    haveI : Finite (E(G) ×ˢ V(G) : Set (β × α)) := hE.prod hG
    ((List.finite_length_le (E(G) ×ˢ V(G) : Set (β × α)) hG.toFinset.card).image
      (List.map Subtype.val)).subset fun l hl => ⟨l.attach.map fun a => ⟨a.1, hl.1 _ a.2⟩, by simpa using hl.2, by
        rw [List.map_map]; exact List.attach_map_subtype_val l⟩
  refine h1.subset fun p hp => ⟨fun a ha => ⟨hp.1.edge_mem ha, hp.1.support_mem (mem_walkSupport.2 (Or.inr ⟨a, ha, rfl⟩))⟩, ?_⟩
  classical
  have h2 : (walkSupport x p).toFinset ⊆ hG.toFinset := by
    intro v hv
    rw [List.mem_toFinset] at hv
    exact hG.mem_toFinset.2 (hp.1.support_mem hv)
  have h3 := Finset.card_le_card h2
  rw [List.toFinset_card_of_nodup hp.2] at h3
  simp [walkSupport] at h3
  simpa using (by omega : p.length ≤ hG.toFinset.card)

/-- In a finite graph with positive edge lengths, any two vertices that are joined by a walk are joined by a simple path of length
`pathDist`. -/
theorem exists_shortest (hG : V(G).Finite) (hE : E(G).Finite) (hℓ : ∀ e ∈ E(G), 0 < ℓ e) (h : Reach G x y) :
    ∃ p, IsPath G x p y ∧ walkLength ℓ p = pathDist G ℓ x y := by
  obtain ⟨p₀, hp₀⟩ := h
  obtain ⟨q₀, hq₀, -⟩ := hp₀.toPath
  obtain ⟨p, hp, hmin⟩ := Set.exists_min_image _ (walkLength ℓ) (finite_paths (x := x) (y := y) hG hE) ⟨q₀, hq₀⟩
  refine ⟨p, hp, le_antisymm (le_pathDist ⟨p₀, hp₀⟩ fun q hq => ?_) (pathDist_le hℓ hp.1)⟩
  obtain ⟨q', hq', hs⟩ := hq.toPath
  exact (hmin q' hq').trans (walkLength_le_of_sublist hs fun a ha => (hℓ _ (hq.edge_mem ha)).le)

theorem pathDist_triangle (hℓ : ∀ e ∈ E(G), 0 < ℓ e) (h : Reach G x y) (h' : Reach G y z) :
    pathDist G ℓ x z ≤ pathDist G ℓ x y + pathDist G ℓ y z := by
  have h1 : pathDist G ℓ x z - pathDist G ℓ y z ≤ pathDist G ℓ x y := le_pathDist h fun p hp => by
    have h2 : pathDist G ℓ x z - walkLength ℓ p ≤ pathDist G ℓ y z := le_pathDist h' fun q hq => by
      have := pathDist_le hℓ (hp.append hq)
      rw [walkLength_append] at this
      linarith
    linarith
  linarith

theorem pathDist_mono (hℓ : ∀ e ∈ E(G), 0 < ℓ e) (hle : H ≤ G) (h : Reach H x y) :
    pathDist G ℓ x y ≤ pathDist H ℓ x y :=
  le_pathDist h fun _ hp => pathDist_le hℓ (hp.mono hle)

/-- Let `c ≥ 0`. A function on pairs of vertices that is at most `0` on the diagonal, satisfies the triangle inequality and is at
most `c ℓ_e` for the two ends of every edge `e` of `G` is at most `c d_G` for all reachable pairs. -/
theorem le_mul_pathDist {f : α → α → ℝ} {c : ℝ} (hc : 0 ≤ c) (h0 : ∀ x ∈ V(G), f x x ≤ 0)
    (ht : ∀ x ∈ V(G), ∀ y ∈ V(G), ∀ z ∈ V(G), f x z ≤ f x y + f y z)
    (he : ∀ e x y, G.IsLink e x y → f x y ≤ c * ℓ e) (h : Reach G x y) : f x y ≤ c * pathDist G ℓ x y := by
  have key : ∀ (p : List (β × α)) (x : α), IsWalk G x p y → f x y ≤ c * walkLength ℓ p := by
    intro p
    induction p with
    | nil => intro x hp; obtain ⟨hx, rfl⟩ := hp; simpa [walkLength] using h0 x hx
    | cons a p ih =>
      intro x hp
      have h1 := ih a.2 hp.2
      have h2 := he _ _ _ hp.1
      have h3 := ht x hp.1.left_mem a.2 hp.1.right_mem y hp.2.right_mem
      rw [walkLength_cons, mul_add]
      linarith
  rcases hc.eq_or_lt with rfl | hc
  · obtain ⟨p, hp⟩ := h; simpa using key p x hp
  · rw [← div_le_iff₀' hc]
    exact le_pathDist h fun p hp => by rw [div_le_iff₀' hc]; exact key p x hp

end dist

end SpanningTreesIsometricSubgraphsNetwork
