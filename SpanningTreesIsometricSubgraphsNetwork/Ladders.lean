/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import SpanningTreesIsometricSubgraphsNetwork.TwoSum
public import SpanningTreesIsometricSubgraphsNetwork.ThreeConnected
public import SpanningTreesIsometricSubgraphsNetwork.DiamondLower

/-!
# Decorated binary ladders

Parts (i), (ii) and (iii) of Proposition 6.4 of the written proof, without the consequence for the classes `𝒢_k`
(`decorated_ladders`). That consequence is `ladder_not_apex` in `Remarks.lean`, and part (iv) is `rounds_contain_K4` in
`Rounds.lean`. The binary ladder is a two-terminal network of small index
(`ladder_real`), so it has no `K_4` minor and bounded stretch, and the decorated ladder `Z_h` is an expansion of it
(`ladder_expansion`). For any node of depth at most `h - 3`, where `h ≥ 3`, a simple path of `Z_h` misses the part of the
decorated ladder over some descendant three levels below this node (`path_misses`), and this gives `Z_h ∉ 𝒫_r` for `3 r ≤ h` (`not_pathDeletion`).
-/

@[expose] public section

open scoped Graph

noncomputable section

namespace SpanningTreesIsometricSubgraphsNetwork

/-- The vertices of the decorated ladders. -/
abbrev LV : Type := List Bool × Fin 4

/-- The rail from the node of `x` to a child of it. -/
def Rail (x y : LV) : Prop := x.2 = y.2 ∧ (x.2 = 0 ∨ x.2 = 1) ∧ ∃ b, y.1 = b :: x.1

variable {h : ℕ} {x y : LV} {e : Sym2 LV}

theorem ladder_adj : infiniteLadder.Adj x y ↔ x ≠ y ∧ (x.1 = y.1 ∨ Rail x y ∨ Rail y x) := by
  rw [infiniteLadder, SimpleGraph.fromRel_adj]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ((h | h) | (h | h))
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inl h.symm, Or.inr (Or.inr h)]
  · rintro (h | h | h)
    exacts [Or.inl (Or.inl h), Or.inl (Or.inr h), Or.inr (Or.inr h)]

theorem ladder_link : (decoratedLadder h).IsLink e x y ↔
    e = s(x, y) ∧ x ≠ y ∧ (x.1 = y.1 ∨ Rail x y ∨ Rail y x) ∧ x.1.length ≤ h ∧ y.1.length ≤ h := by
  rw [← and_assoc (a := x ≠ y), ← ladder_adj]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    subst h1
    exact ⟨rfl, h2, h3, h4⟩
  · rintro ⟨rfl, h2, h3, h4⟩
    exact ⟨⟨rfl, h2⟩, h3, h4⟩

theorem ladder_mem : x ∈ V(decoratedLadder h) ↔ x.1.length ≤ h := Iff.rfl

theorem ladder_simple (h : ℕ) : (decoratedLadder h).Simple where
  not_isLoopAt e x h := (ofSimpleGraph_simple _).not_isLoopAt e x h.1
  eq_of_isLink _ _ _ _ h h' := (ofSimpleGraph_simple _).eq_of_isLink h.1 h'.1

theorem ladder_finite (h : ℕ) : IsFiniteLoopless (decoratedLadder h) := by
  have hV : V(decoratedLadder h).Finite := by
    refine ((List.finite_length_le Bool h).prod (Set.finite_univ (α := Fin 4))).subset fun v hv => ⟨hv, trivial⟩
  refine ⟨hV, ((hV.prod hV).image fun a : LV × LV => s(a.1, a.2)).subset fun e he => ?_, (ladder_simple h).toLoopless⟩
  obtain ⟨x, y, hl⟩ := Graph.exists_isLink_of_mem_edgeSet he
  exact ⟨(x, y), ⟨hl.left_mem, hl.right_mem⟩, (ladder_link.1 hl).1.symm⟩

theorem ladder_level (hx : x.1.length ≤ h) (hxy : x ≠ y) (h1 : x.1 = y.1) : (decoratedLadder h).IsLink s(x, y) x y :=
  ladder_link.2 ⟨rfl, hxy, Or.inl h1, hx, h1 ▸ hx⟩

theorem ladder_rail {u : List Bool} {b : Bool} {i : Fin 4} (hi : i = 0 ∨ i = 1) (hu : u.length + 1 ≤ h) :
    (decoratedLadder h).IsLink s((u, i), (b :: u, i)) (u, i) (b :: u, i) :=
  ladder_link.2 ⟨rfl, fun h => by simp at h, Or.inr (Or.inl ⟨rfl, hi, b, rfl⟩), by simp only; omega, by simpa using hu⟩

theorem ladder_wf (h : ℕ) {A : Set LV} (hA : A ⊆ V(decoratedLadder h)) : IsFiniteLoopless ((decoratedLadder h).induce A) :=
  (ladder_finite h).mono (induce_le_of hA)

/-! ### The ladder as a network -/

section Network

/-- The part of the undecorated ladder over the node `u`. -/
def under (h : ℕ) (u : List Bool) : Set LV := {v | u <:+ v.1 ∧ v.1.length ≤ h ∧ (v.2 = 0 ∨ v.2 = 1)}

theorem suffix_cons_iff {u v : List Bool} {b : Bool} : u <:+ b :: v ↔ u = b :: v ∨ u <:+ v := List.suffix_cons_iff

theorem cons_suffix {u v : List Bool} {b : Bool} (h : b :: u <:+ v) : u <:+ v := (List.suffix_cons b u).trans h

/-- Two different nodes of the same length have no common descendant. -/
theorem suffix_eq {u v w : List Bool} (h : u <:+ w) (h' : v <:+ w) (hl : u.length = v.length) : u = v :=
  (List.suffix_of_suffix_length_le h h' hl.le).eq_of_length hl

theorem real_edge {s t : LV} (hl : (decoratedLadder h).IsLink s(s, t) s t) : Real (.leaf s(s, t)) ((decoratedLadder h).induce {s, t}) s t := by
  have hne := (ladder_finite h).ne hl
  refine .leaf hne rfl ?_ ⟨hl, Or.inl rfl, Or.inr rfl⟩
  ext e
  constructor
  · intro he
    obtain ⟨a, b, h1, h2, h3⟩ := Graph.exists_isLink_of_mem_edgeSet he
    have h4 := (ladder_finite h).ne h1
    have h5 := (ladder_link.1 h1).1
    rw [Set.mem_singleton_iff, h5]
    rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl
    · exact absurd rfl h4
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl h4
  · rintro rfl; exact (show ((decoratedLadder h).induce {s, t}).IsLink _ s t from ⟨hl, Or.inl rfl, Or.inr rfl⟩).edge_mem

/-- The part of the ladder on the vertices `A` without the edges of `F`. -/
def piece (h : ℕ) (A : Set LV) (F : Set (Sym2 LV)) : Graph LV (Sym2 LV) := ((decoratedLadder h).induce A).deleteEdges F

theorem piece_link {A : Set LV} {F : Set (Sym2 LV)} : (piece h A F).IsLink e x y ↔ (decoratedLadder h).IsLink e x y ∧ x ∈ A ∧ y ∈ A ∧ e ∉ F := by
  rw [piece, Graph.deleteEdges_isLink, induce_link]; tauto

/-- An edge that is not inside `A` need not be deleted. -/
theorem piece_drop {A : Set LV} {F : Set (Sym2 LV)} (h1 : ∀ e x y, (decoratedLadder h).IsLink e x y → x ∈ A → y ∈ A → e ∉ F) :
    piece h A F = (decoratedLadder h).induce A := by
  refine Graph.ext rfl fun e x y => ?_
  rw [piece_link, induce_link]
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1⟩, fun h => ⟨h.1, h.2.1, h.2.2, h1 e x y h.1 h.2.1 h.2.2⟩⟩

theorem glue_piece {A A₁ A₂ C : Set LV} {F : Set (Sym2 LV)} (hA : A = A₁ ∪ A₂) (hC : A₁ ∩ A₂ = C)
    (h1 : ∀ e x y, (decoratedLadder h).IsLink e x y → x ∈ C → y ∈ C → e ∈ F)
    (h2 : ∀ e x y, (decoratedLadder h).IsLink e x y → x ∈ A₁ → y ∈ A₂ → e ∉ F → y ∈ A₁ ∨ x ∈ A₂) :
    Glue (piece h A F) (piece h A₁ F) (piece h A₂ F) C where
  verts := hA
  inter := hC
  edges := by
    refine Set.disjoint_left.2 fun e he he' => ?_
    obtain ⟨x, y, hl⟩ := Graph.exists_isLink_of_mem_edgeSet he
    obtain ⟨x', y', hl'⟩ := Graph.exists_isLink_of_mem_edgeSet he'
    rw [piece_link] at hl hl'
    refine hl.2.2.2 (h1 e x y hl.1 (hC ▸ ⟨hl.2.1, ?_⟩) (hC ▸ ⟨hl.2.2.1, ?_⟩))
    · rcases hl.1.left_eq_or_eq hl'.1 with rfl | rfl
      exacts [hl'.2.1, hl'.2.2.1]
    · rcases hl.1.right_eq_or_eq hl'.1 with rfl | rfl
      exacts [hl'.2.1, hl'.2.2.1]
  link e x y := by
    rw [piece_link, piece_link, piece_link, hA]
    constructor
    · rintro ⟨h3, h4 | h4, h5 | h5, h6⟩
      · exact Or.inl ⟨h3, h4, h5, h6⟩
      · exact (h2 e x y h3 h4 h5 h6).imp (fun h => ⟨h3, h4, h, h6⟩) fun h => ⟨h3, h, h5, h6⟩
      · exact (h2 e y x h3.symm h5 h4 h6).imp (fun h => ⟨h3, h, h5, h6⟩) fun h => ⟨h3, h4, h, h6⟩
      · exact Or.inr ⟨h3, h4, h5, h6⟩
    · rintro (⟨h3, h4, h5, h6⟩ | ⟨h3, h4, h5, h6⟩)
      · exact ⟨h3, Or.inl h4, Or.inl h5, h6⟩
      · exact ⟨h3, Or.inr h4, Or.inr h5, h6⟩

/-- An edge is split off as a parallel branch. -/
theorem glue_rung {A : Set LV} {s t : LV} (hl : (decoratedLadder h).IsLink s(s, t) s t) (hs : s ∈ A) (ht : t ∈ A) :
    Glue ((decoratedLadder h).induce A) ((decoratedLadder h).induce {s, t}) (piece h A {s(s, t)}) {s, t} := by
  have hsub : ({s, t} : Set LV) ⊆ A := by rintro v (rfl | rfl); exacts [hs, ht]
  have hin : ∀ e x y, ((decoratedLadder h).induce {s, t}).IsLink e x y → e = s(s, t) := by
    rintro e x y ⟨h1, h2, h3⟩
    have h4 := (ladder_finite h).ne h1
    rw [(ladder_link.1 h1).1]
    rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl
    · exact absurd rfl h4
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl h4
  refine ⟨(Set.union_eq_self_of_subset_left hsub).symm, Set.inter_eq_left.2 hsub, Set.disjoint_left.2 fun e he he' => ?_, fun e x y => ?_⟩
  · obtain ⟨x, y, h1⟩ := Graph.exists_isLink_of_mem_edgeSet he
    obtain ⟨x', y', h2⟩ := Graph.exists_isLink_of_mem_edgeSet he'
    exact (piece_link.1 h2).2.2.2 (hin e x y h1)
  · rw [piece_link]
    constructor
    · rintro ⟨h1, h2, h3⟩
      by_cases he : e = s(s, t)
      · subst he
        refine Or.inl ⟨h1, ?_, ?_⟩
        · exact (h1.left_eq_or_eq hl).imp id id
        · exact (h1.right_eq_or_eq hl).imp id id
      · exact Or.inr ⟨h1, h2, h3, he⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3, -⟩)
      · exact ⟨h1, hsub h2, hsub h3⟩
      · exact ⟨h1, h2, h3⟩

theorem mem_under {u : List Bool} : x ∈ under h u ↔ u <:+ x.1 ∧ x.1.length ≤ h ∧ (x.2 = 0 ∨ x.2 = 1) := Iff.rfl

theorem node_mem_under {u : List Bool} (hu : u.length ≤ h) {i : Fin 4} (hi : i = 0 ∨ i = 1) : (u, i) ∈ under h u := ⟨List.suffix_rfl, hu, hi⟩

/-- An edge that leaves the part under a child is a rail. -/
theorem exit_under {u : List Bool} {b : Bool} (hl : (decoratedLadder h).IsLink e x y) (hx : b :: u <:+ x.1) (hy : ¬ b :: u <:+ y.1) :
    x = (b :: u, y.2) ∧ y.1 = u ∧ (y.2 = 0 ∨ y.2 = 1) := by
  obtain ⟨-, -, h1 | ⟨h2, h3, c, h4⟩ | ⟨h2, h3, c, h4⟩, -, -⟩ := ladder_link.1 hl
  · exact absurd (h1 ▸ hx) hy
  · exact absurd (h4 ▸ hx.trans (List.suffix_cons c _)) hy
  · rw [h4] at hx
    rcases suffix_cons_iff.1 hx with h5 | h5
    · rw [List.cons.injEq] at h5
      obtain ⟨rfl, h6⟩ := h5
      exact ⟨Prod.ext (by rw [h4, h6]) h2.symm, h6.symm, h3⟩
    · exact absurd h5 hy

theorem not_suffix_self {u : List Bool} {b : Bool} : ¬ b :: u <:+ u := fun h => by have := h.length_le; simp at this

/-- One branch of the ladder over the node `u`: the ladder over a child with the two rails. -/
theorem branch_real {u : List Bool} (b : Bool) (hu : u.length + 1 ≤ h) {X : Expr (Sym2 LV)} (hX : X.idx ≤ 2)
    (hr : Real X ((decoratedLadder h).induce (under h (b :: u))) (b :: u, 0) (b :: u, 1)) :
    ∃ Y : Expr (Sym2 LV), Y.idx ≤ 2 ∧
      Real Y (piece h (under h (b :: u) ∪ {(u, 0), (u, 1)}) {s((u, 0), (u, 1))}) (u, 0) (u, 1) := by
  have hb : (b :: u).length ≤ h := by simpa using hu
  have r0 := real_edge (ladder_rail (b := b) (i := 0) (Or.inl rfl) hu)
  have r1 := real_edge (ladder_rail (b := b) (i := 1) (Or.inr rfl) hu)
  have hnot : ∀ i : Fin 4, (u, i) ∉ under h (b :: u) := fun i hi => not_suffix_self hi.1
  have r1' : Real (.leaf s((u, 1), (b :: u, 1))) ((decoratedLadder h).induce {(u, 1), (b :: u, 1)}) (b :: u, 1) (u, 1) := by
    have h1 := (ladder_rail (h := h) (b := b) (i := 1) (Or.inr rfl) hu).symm
    have := real_edge (s := (b :: u, 1)) (t := (u, 1)) (by rw [Sym2.eq_swap]; exact h1)
    rwa [Sym2.eq_swap, Set.pair_comm] at this
  have hub : u ≠ b :: u := fun h => by simpa using congrArg List.length h
  let F : Set (Sym2 LV) := {s((u, 0), (u, 1))}
  have hF : ∀ {A : Set LV}, (∀ i, i = 0 ∨ i = 1 → (u, 0) ∈ A → (u, 1) ∈ A → False) → piece h A F = (decoratedLadder h).induce A := by
    intro A hA
    refine piece_drop fun e x y hl hx hy he => ?_
    have h1 := (ladder_link.1 hl).1
    rw [Set.mem_singleton_iff.1 he, Sym2.eq_iff] at h1
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hA 0 (Or.inl rfl) hx hy
    · exact hA 0 (Or.inl rfl) hy hx
  -- the ladder over the child with the second rail
  have g1 : Glue (piece h (under h (b :: u) ∪ {(u, 1), (b :: u, 1)}) F) (piece h (under h (b :: u)) F) (piece h {(u, 1), (b :: u, 1)} F)
      {(b :: u, 1)} := by
    refine glue_piece rfl ?_ ?_ ?_
    · ext v
      constructor
      · rintro ⟨h1, rfl | rfl⟩
        · exact absurd h1 (hnot 1)
        · rfl
      · rintro rfl; exact ⟨node_mem_under hb (Or.inr rfl), Or.inr rfl⟩
    · rintro e x y hl rfl rfl; exact absurd rfl ((ladder_finite h).ne hl)
    · rintro e x y hl hx (rfl | rfl) -
      · exact Or.inr (Or.inr (exit_under hl hx.1 not_suffix_self).1)
      · exact Or.inl (node_mem_under hb (Or.inr rfl))
  have g2 : Glue (piece h (under h (b :: u) ∪ {(u, 0), (u, 1)}) F) (piece h {(u, 0), (b :: u, 0)} F)
      (piece h (under h (b :: u) ∪ {(u, 1), (b :: u, 1)}) F) {(b :: u, 0)} := by
    have hm0 := node_mem_under hb (i := 0) (Or.inl rfl)
    have hm1 := node_mem_under hb (i := 1) (Or.inr rfl)
    refine glue_piece ?_ ?_ ?_ ?_
    · ext v
      constructor
      · rintro (h1 | rfl | rfl)
        exacts [Or.inr (Or.inl h1), Or.inl (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl))]
      · rintro ((rfl | rfl) | (h1 | rfl | rfl))
        exacts [Or.inr (Or.inl rfl), Or.inl hm0, Or.inl h1, Or.inr (Or.inr rfl), Or.inl hm1]
    · ext v
      constructor
      · rintro ⟨rfl | rfl, h1 | h1 | h1⟩
        · exact absurd h1 (hnot 0)
        · simp at h1
        · simp at h1
        · rfl
        · rfl
        · rfl
      · rintro rfl; exact ⟨Or.inr rfl, Or.inl hm0⟩
    · rintro e x y hl rfl rfl; exact absurd rfl ((ladder_finite h).ne hl)
    · rintro e x y hl (rfl | rfl) hy he
      · have hy' : y ∈ under h (b :: u) → y ∈ ({(u, 0), (b :: u, 0)} : Set LV) := fun h1 => Or.inr (exit_under hl.symm h1.1 not_suffix_self).1
        rcases hy with h1 | rfl | rfl
        · exact Or.inl (hy' h1)
        · exact absurd (ladder_link.1 hl).1 he
        · exact Or.inl (hy' hm1)
      · exact Or.inr (Or.inl hm0)
  refine ⟨.ser (.leaf s((u, 0), (b :: u, 0))) (.ser X (.leaf s((u, 1), (b :: u, 1)))), ?_, ?_⟩
  · have h1 : X.idx = 0 ∨ X.idx = 1 ∨ X.idx = 2 := by omega
    rcases h1 with h1 | h1 | h1 <;> simp [Expr.idx, h1]
  · refine .ser (by simp) ?_ (.ser (by simp) ?_ ?_ g1) g2
    · rw [hF fun _ _ _ h => by simp at h]; exact r0
    · rw [hF fun _ _ h _ => hnot 0 h]; exact hr
    · rw [hF fun _ _ h _ => by simp at h]; exact r1'

/-- The undecorated ladder over a node is a network of index at most two. -/
theorem ladder_real : ∀ (n : ℕ) (u : List Bool), u.length + n = h → ∃ X : Expr (Sym2 LV), X.idx ≤ 2 ∧
    Real X ((decoratedLadder h).induce (under h u)) (u, 0) (u, 1)
  | 0, u, hu => by
    have h1 : under h u = {(u, 0), (u, 1)} := by
      ext v
      constructor
      · rintro ⟨h1, h2, h3⟩
        have h4 : u = v.1 := h1.eq_of_length (le_antisymm h1.length_le (by omega))
        exact h3.imp (fun h => Prod.ext h4.symm h) fun h => Prod.ext h4.symm h
      · rintro (rfl | rfl)
        exacts [node_mem_under (by omega) (Or.inl rfl), node_mem_under (by omega) (Or.inr rfl)]
    have hl : (decoratedLadder h).IsLink s((u, 0), (u, 1)) (u, 0) (u, 1) := ladder_level (by simp only; omega) (by simp) rfl
    refine ⟨.leaf s((u, 0), (u, 1)), Nat.zero_le _, ?_⟩
    rw [h1]; exact real_edge hl
  | n + 1, u, hu => by
    obtain ⟨X₁, hX₁, h1⟩ := ladder_real n (true :: u) (by rw [List.length_cons]; omega)
    obtain ⟨X₂, hX₂, h2⟩ := ladder_real n (false :: u) (by rw [List.length_cons]; omega)
    obtain ⟨Y₁, hY₁, h3⟩ := branch_real true (by omega) hX₁ h1
    obtain ⟨Y₂, hY₂, h4⟩ := branch_real false (by omega) hX₂ h2
    have hl : (decoratedLadder h).IsLink s((u, 0), (u, 1)) (u, 0) (u, 1) := ladder_level (by simp only; omega) (by simp) rfl
    have hdis : ∀ v : List Bool, true :: u <:+ v → false :: u <:+ v → False := fun v h h' => by
      have := suffix_eq h h' rfl
      simp at this
    have g3 : Glue (piece h (under h u) {s((u, 0), (u, 1))}) (piece h (under h (true :: u) ∪ {(u, 0), (u, 1)}) {s((u, 0), (u, 1))})
        (piece h (under h (false :: u) ∪ {(u, 0), (u, 1)}) {s((u, 0), (u, 1))}) {(u, 0), (u, 1)} := by
      refine glue_piece ?_ ?_ ?_ ?_
      · ext v
        constructor
        · rintro ⟨h5, h6, h7⟩
          obtain ⟨w, hw⟩ := h5
          rcases List.eq_nil_or_concat w with rfl | ⟨w, b, rfl⟩
          · exact Or.inl (Or.inr (h7.imp (fun h => Prod.ext hw.symm h) fun h => Prod.ext hw.symm h))
          · have h8 : b :: u <:+ v.1 := ⟨w, by rw [← hw]; simp⟩
            cases b with
            | true => exact Or.inl (Or.inl ⟨h8, h6, h7⟩)
            | false => exact Or.inr (Or.inl ⟨h8, h6, h7⟩)
        · have h9 : v ∈ ({(u, 0), (u, 1)} : Set LV) → v ∈ under h u := by
            rintro (rfl | rfl)
            exacts [node_mem_under (by omega) (Or.inl rfl), node_mem_under (by omega) (Or.inr rfl)]
          rintro ((h5 | h5) | (h5 | h5))
          exacts [⟨cons_suffix h5.1, h5.2⟩, h9 h5, ⟨cons_suffix h5.1, h5.2⟩, h9 h5]
      · ext v
        constructor
        · rintro ⟨h5 | h5, h6 | h6⟩
          exacts [(hdis _ h5.1 h6.1).elim, h6, h5, h5]
        · exact fun h5 => ⟨Or.inr h5, Or.inr h5⟩
      · rintro e x y hl (rfl | rfl) (rfl | rfl)
        · exact absurd rfl ((ladder_finite h).ne hl)
        · exact (ladder_link.1 hl).1
        · exact (ladder_link.1 hl).1.trans Sym2.eq_swap
        · exact absurd rfl ((ladder_finite h).ne hl)
      · rintro e x y hl (hx | hx) (hy | hy) -
        · refine absurd (exit_under hl hx.1 fun h => hdis _ h hy.1).2.1 fun h => ?_
          exact not_suffix_self (h ▸ hy.1)
        · exact Or.inl (Or.inr hy)
        · exact Or.inr (Or.inr hx)
        · exact Or.inl (Or.inr hy)
    refine ⟨.par (.leaf s((u, 0), (u, 1))) (.par Y₁ Y₂), ?_, .par (real_edge hl) (.par h3 h4 g3) (glue_rung hl ?_ ?_)⟩
    · have h5 : Y₁.idx = 0 ∨ Y₁.idx = 1 ∨ Y₁.idx = 2 := by omega
      have h6 : Y₂.idx = 0 ∨ Y₂.idx = 1 ∨ Y₂.idx = 2 := by omega
      rcases h5 with h5 | h5 | h5 <;> rcases h6 with h6 | h6 | h6 <;> simp [Expr.idx, h5, h6]
    · exact node_mem_under (by omega) (Or.inl rfl)
    · exact node_mem_under (by omega) (Or.inr rfl)

end Network

/-! ### The decorated ladder as an expansion of the ladder -/

/-- The vertices of the network that replaces the edge `e` of the ladder: the ends of `e`, and the two further vertices at the
node of `e` if `e` is a rung. -/
def cell (e : Sym2 LV) : Set LV := {v | v ∈ e ∨ ((v.2 = 2 ∨ v.2 = 3) ∧ e = s((v.1, 0), (v.1, 1)))}

theorem fin4_cases (i : Fin 4) : (i = 0 ∨ i = 1) ∨ (i = 2 ∨ i = 3) := by omega

theorem cell_clique (hl : (decoratedLadder h).IsLink e x y) : ∀ a ∈ cell e, ∀ b ∈ cell e, a ≠ b → (decoratedLadder h).IsLink s(a, b) a b := by
  have h1 := (ladder_link.1 hl).1
  have key : ∀ u : List Bool, e = s((u, 0), (u, 1)) → ∀ a ∈ cell e, a.1 = u := by
    rintro u he a (ha | ⟨-, ha⟩)
    · rw [he, Sym2.mem_iff] at ha
      rcases ha with rfl | rfl <;> rfl
    · rw [he, Sym2.eq_iff] at ha
      rcases ha with ⟨h2, -⟩ | ⟨h2, -⟩ <;> simpa using (congrArg Prod.fst h2).symm
  have hV : ∀ u : List Bool, e = s((u, 0), (u, 1)) → u.length ≤ h := fun u he => by
    have h2 : (u, (0 : Fin 4)) ∈ s(x, y) := by rw [← h1, he]; exact Sym2.mem_mk_left _ _
    rcases Sym2.mem_iff.1 h2 with h3 | h3
    · have := hl.left_mem; rw [← h3] at this; exact this
    · have := hl.right_mem; rw [← h3] at this; exact this
  intro a ha b hb hab
  by_cases hr : ∃ u : List Bool, e = s((u, 0), (u, 1))
  · obtain ⟨u, hu⟩ := hr
    have h2 := key u hu a ha
    exact ladder_level (h2 ▸ hV u hu) hab (h2.trans (key u hu b hb).symm)
  · have h2 : ∀ a ∈ cell e, a = x ∨ a = y := by
      rintro a (ha | ⟨-, ha⟩)
      · rw [h1] at ha; exact Sym2.mem_iff.1 ha
      · exact absurd ⟨_, ha⟩ hr
    rcases h2 a ha with rfl | rfl <;> rcases h2 b hb with rfl | rfl
    · exact absurd rfl hab
    · exact h1 ▸ hl
    · rw [Sym2.eq_swap, ← h1]; exact hl.symm
    · exact absurd rfl hab

/-- The part of the vertex set that belongs to the undecorated ladder. -/
def ladderSet (h : ℕ) : Set LV := {v | v.1.length ≤ h ∧ (v.2 = 0 ∨ v.2 = 1)}

theorem ladderSet_eq : ladderSet h = under h [] := by
  ext v; exact ⟨fun h => ⟨List.nil_suffix, h⟩, fun h => h.2⟩

theorem ladder_expansion (h : ℕ) : ∃ s t : Sym2 LV → LV, IsExpansion (decoratedLadder h) ((decoratedLadder h).induce (ladderSet h))
    (fun e => (decoratedLadder h).induce (cell e)) s t ∧
    ∀ e ∈ E((decoratedLadder h).induce (ladderSet h)), cell e \ {s e, t e} ⊆ {((s e).1, 2), ((s e).1, 3)} := by
  classical
  have h1 : ∀ e, ∃ x y, e ∈ E((decoratedLadder h).induce (ladderSet h)) → ((decoratedLadder h).induce (ladderSet h)).IsLink e x y := fun e => by
    by_cases he : e ∈ E((decoratedLadder h).induce (ladderSet h))
    · obtain ⟨x, y, hl⟩ := Graph.exists_isLink_of_mem_edgeSet he; exact ⟨x, y, fun _ => hl⟩
    · exact ⟨([], 0), ([], 0), fun h => absurd h he⟩
  choose s t hst using h1
  have hcell : ∀ e ∈ E((decoratedLadder h).induce (ladderSet h)), ∀ v ∈ cell e, v = s e ∨ v = t e ∨ ((v.2 = 2 ∨ v.2 = 3) ∧ e = s((v.1, 0), (v.1, 1))) := by
    rintro e he v (hv | hv)
    · have h2 := (ladder_link.1 (hst e he).1).1
      rw [h2] at hv
      exact (Sym2.mem_iff.1 hv).imp id Or.inl
    · exact Or.inr (Or.inr hv)
  have hmem : ∀ e ∈ E((decoratedLadder h).induce (ladderSet h)), s e ∈ e ∧ t e ∈ e := fun e he => by
    have h2 : ∀ z, z ∈ s(s e, t e) → z ∈ e := fun z hz => by rw [(ladder_link.1 (hst e he).1).1]; exact hz
    exact ⟨h2 _ (Sym2.mem_mk_left _ _), h2 _ (Sym2.mem_mk_right _ _)⟩
  have hends : ∀ e ∈ E((decoratedLadder h).induce (ladderSet h)), s e ∈ cell e ∧ t e ∈ cell e := fun e he =>
    ⟨Or.inl (hmem e he).1, Or.inl (hmem e he).2⟩
  have hsub : ∀ e ∈ E((decoratedLadder h).induce (ladderSet h)), cell e ⊆ V(decoratedLadder h) := fun e he v hv => by
    by_cases hvs : v = s e
    · rw [hvs]; exact (hst e he).1.left_mem
    · exact (cell_clique (hst e he).1 v hv _ (hends e he).1 hvs).left_mem
  refine ⟨s, t, ⟨fun e he => hst e he, fun e he => ?_, fun e he => ?_, fun e he f hf hne => ?_, fun e he f hf hne => ?_, ?_, fun f x y => ?_⟩, ?_⟩
  · refine ⟨ladder_wf h (hsub e he), isConn_of_center (s e) (hends e he).1 fun x hx => ?_, (hends e he).1, (hends e he).2, (ladder_finite h).ne (hst e he).1⟩
    by_cases hxs : x = s e
    · rw [hxs]; exact Reach.refl (hends e he).1
    · exact Reach.of_link (e := s(x, s e)) ⟨cell_clique (hst e he).1 x hx _ (hends e he).1 hxs, hx, (hends e he).1⟩
  · refine Set.disjoint_left.2 fun v hv hvQ => ?_
    rcases hcell e he v hv.1 with h2 | h2 | ⟨h2, -⟩
    · exact hv.2 (Or.inl h2)
    · exact hv.2 (Or.inr h2)
    · have h3 := hvQ.2
      omega
  · refine Set.disjoint_left.2 fun v hv hvf => hne ?_
    rcases hcell e he v hv.1 with h2 | h2 | ⟨-, h2⟩
    · exact absurd (Or.inl h2) hv.2
    · exact absurd (Or.inr h2) hv.2
    · rcases hcell f hf v hvf.1 with h3 | h3 | ⟨-, h3⟩
      · exact absurd (Or.inl h3) hvf.2
      · exact absurd (Or.inr h3) hvf.2
      · exact h2.trans h3.symm
  · refine Set.disjoint_left.2 fun g hg hg' => hne ?_
    obtain ⟨x, y, hl⟩ := Graph.exists_isLink_of_mem_edgeSet hg
    obtain ⟨x', y', hl'⟩ := Graph.exists_isLink_of_mem_edgeSet hg'
    have hxy := (ladder_finite h).ne hl.1
    have hxf : x ∈ cell f ∧ y ∈ cell f := by
      rcases hl.1.eq_and_eq_or_eq_and_eq hl'.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨hl'.2.1, hl'.2.2⟩, ⟨hl'.2.2, hl'.2.1⟩]
    have key : ∀ v, v ∈ cell e → v ∈ cell f → (v.2 = 2 ∨ v.2 = 3) → e = f := by
      have hends' : ∀ e ∈ E((decoratedLadder h).induce (ladderSet h)), ∀ v ∈ cell e, (v.2 = 2 ∨ v.2 = 3) → e = s((v.1, 0), (v.1, 1)) := by
        intro e he v hv h2
        rcases hcell e he v hv with rfl | rfl | ⟨-, h3⟩
        · have := (hst e he).2.1.2; omega
        · have := (hst e he).2.2.2; omega
        · exact h3
      exact fun v hv hv' h2 => (hends' e he v hv h2).trans (hends' f hf v hv' h2).symm
    rcases fin4_cases x.2 with hx | hx
    · rcases fin4_cases y.2 with hy | hy
      · have key2 : ∀ e ∈ E((decoratedLadder h).induce (ladderSet h)), x ∈ cell e → y ∈ cell e → e = s(x, y) := by
          rintro e he (h2 | ⟨h2, -⟩) (h3 | ⟨h3, -⟩)
          · exact ((Sym2.mem_and_mem_iff hxy).1 ⟨h2, h3⟩)
          · omega
          · omega
          · omega
        exact (key2 e he hl.2.1 hl.2.2).trans (key2 f hf hxf.1 hxf.2).symm
      · exact key y hl.2.2 hxf.2 hy
    · exact key x hl.2.1 hxf.1 hx
  · ext v
    constructor
    · intro hv
      rcases fin4_cases v.2 with h2 | h2
      · exact Or.inl ⟨hv, h2⟩
      · refine Or.inr (Set.mem_biUnion (x := s((v.1, 0), (v.1, 1))) ?_ (Or.inr ⟨h2, rfl⟩))
        have hl : (decoratedLadder h).IsLink s((v.1, (0 : Fin 4)), (v.1, 1)) (v.1, 0) (v.1, 1) := ladder_level hv (by simp) rfl
        exact (show ((decoratedLadder h).induce (ladderSet h)).IsLink _ _ _ from ⟨hl, ⟨hv, Or.inl rfl⟩, ⟨hv, Or.inr rfl⟩⟩).edge_mem
    · rintro (hv | hv)
      · exact hv.1
      · simp only [Set.mem_iUnion] at hv
        obtain ⟨e, he, hv⟩ := hv
        exact hsub e he hv
  · constructor
    · intro hl
      obtain ⟨h1, hxy, h2, hx, hy⟩ := ladder_link.1 hl
      by_cases h3 : x.1 = y.1
      · have hr : (decoratedLadder h).IsLink s((x.1, (0 : Fin 4)), (x.1, 1)) (x.1, 0) (x.1, 1) := ladder_level hx (by simp) rfl
        have hin : ∀ v : LV, v.1 = x.1 → v ∈ cell s((x.1, 0), (x.1, 1)) := by
          rintro ⟨u, i⟩ hv
          dsimp only at hv; subst hv
          rcases fin4_cases i with (rfl | rfl) | h4
          · exact Or.inl (Sym2.mem_mk_left _ _)
          · exact Or.inl (Sym2.mem_mk_right _ _)
          · exact Or.inr ⟨h4, rfl⟩
        exact ⟨_, (show ((decoratedLadder h).induce (ladderSet h)).IsLink _ _ _ from ⟨hr, ⟨hx, Or.inl rfl⟩, ⟨hx, Or.inr rfl⟩⟩).edge_mem,
          hl, hin x rfl, hin y h3.symm⟩
      · have h4 : (x.2 = 0 ∨ x.2 = 1) ∧ (y.2 = 0 ∨ y.2 = 1) := by
          rcases h2 with h2 | ⟨h2, h4, -⟩ | ⟨h2, h4, -⟩
          · exact absurd h2 h3
          · exact ⟨h4, h2 ▸ h4⟩
          · exact ⟨h2 ▸ h4, h4⟩
        refine ⟨f, (show ((decoratedLadder h).induce (ladderSet h)).IsLink _ _ _ from ⟨hl, ⟨hx, h4.1⟩, ⟨hy, h4.2⟩⟩).edge_mem, hl, Or.inl ?_, Or.inl ?_⟩
        · rw [h1]; exact Sym2.mem_mk_left _ _
        · rw [h1]; exact Sym2.mem_mk_right _ _
    · rintro ⟨e, -, hl⟩; exact hl.1
  · rintro e he v ⟨hv, hv'⟩
    rcases hcell e he v hv with h2 | h2 | ⟨h2, h3⟩
    · exact absurd (Or.inl h2) hv'
    · exact absurd (Or.inr h2) hv'
    · have h4 : ∀ z, z ∈ e → z ∈ s((v.1, (0 : Fin 4)), (v.1, 1)) := fun z hz => by rw [← h3]; exact hz
      have h4 := h4 _ (hmem e he).1
      have h5 : (s e).1 = v.1 := by rcases Sym2.mem_iff.1 h4 with h | h <;> rw [h]
      rw [h5]
      exact h2.imp (fun h => Prod.ext rfl h) fun h => Prod.ext rfl h

/-! ### The part over a node -/

/-- The part of the decorated ladder over the node `u`. -/
def over (h : ℕ) (u : List Bool) : Set LV := {v | u <:+ v.1 ∧ v.1.length ≤ h}

theorem over_nonsep {u : List Bool} (hu : u.length ≤ h) : IsNonseparable ((decoratedLadder h).induce (over h u)) := by
  -- one of the two columns is not touched
  have key : ∀ (D : Set LV) (i : Fin 4), (i = 0 ∨ i = 1) → (∀ v, (v, i) ∉ D) → IsConn (((decoratedLadder h).induce (over h u)).deleteVerts D) := by
    intro D i hi hD
    have hmem : ∀ v : List Bool, u <:+ v → v.length ≤ h → (v, i) ∈ V(((decoratedLadder h).induce (over h u)).deleteVerts D) := fun v h1 h2 =>
      mem_deleteVerts.2 ⟨show (v, i) ∈ over h u from ⟨h1, h2⟩, hD v⟩
    have hcol : ∀ w : List Bool, (w ++ u).length ≤ h → Reach (((decoratedLadder h).induce (over h u)).deleteVerts D) (w ++ u, i) (u, i) := by
      intro w
      induction w with
      | nil => exact fun h1 => Reach.refl (hmem u List.suffix_rfl h1)
      | cons b w ih =>
        intro h1
        have h2 : (w ++ u).length + 1 ≤ h := by simpa using h1
        have h3 := hmem (w ++ u) (List.suffix_append w u) (by omega)
        have h4 := hmem (b :: (w ++ u)) (List.suffix_append (b :: w) u) h1
        refine Reach.trans (Reach.of_link (e := s((w ++ u, i), (b :: (w ++ u), i))) ?_) (ih (by omega))
        exact deleteVerts_link.2 ⟨⟨(ladder_rail hi h2).symm, (mem_deleteVerts.1 h4).1, (mem_deleteVerts.1 h3).1⟩, hD _, hD _⟩
    refine isConn_of_center (u, i) (hmem u List.suffix_rfl hu) fun x hx => ?_
    obtain ⟨⟨h1, h2⟩, h3⟩ := mem_deleteVerts.1 hx
    have h4 : Reach (((decoratedLadder h).induce (over h u)).deleteVerts D) (x.1, i) (u, i) := by
      obtain ⟨w, hw⟩ := h1
      rw [← hw]; exact hcol w (by rw [hw]; exact h2)
    by_cases h5 : x.2 = i
    · have : x = (x.1, i) := Prod.ext rfl h5
      rw [this]; exact h4
    · refine Reach.trans (Reach.of_link (e := s(x, (x.1, i))) (deleteVerts_link.2 ⟨⟨ladder_level h2 (fun h => h5 (congrArg Prod.snd h)) rfl, ⟨h1, h2⟩, ⟨h1, h2⟩⟩, h3, hD _⟩)) h4
  refine ⟨?_, ?_, fun x _ => ?_⟩
  · have h1 := key ∅ 0 (Or.inl rfl) fun _ => id
    refine h1.mono Graph.deleteVerts_le fun v hv => mem_deleteVerts.2 ⟨hv, id⟩
  · have hl : ((decoratedLadder h).induce (over h u)).IsLink s((u, (0 : Fin 4)), (u, 1)) (u, 0) (u, 1) :=
      ⟨ladder_level hu (by simp) rfl, ⟨List.suffix_rfl, hu⟩, ⟨List.suffix_rfl, hu⟩⟩
    exact ⟨_, hl.edge_mem⟩
  · by_cases hx : x.2 = 0
    · exact key {x} 1 (Or.inr rfl) fun v hv => by rw [Set.mem_singleton_iff] at hv; rw [← hv] at hx; simp at hx
    · exact key {x} 0 (Or.inl rfl) fun v hv => by rw [Set.mem_singleton_iff] at hv; rw [← hv] at hx; exact hx rfl

theorem over_K4 {u : List Bool} (hu : u.length ≤ h) : Mnr 2 (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))) ((decoratedLadder h).induce (over h u)) := by
  refine (mnr_one (G := (decoratedLadder h).induce (over h u)) (ofSimpleGraph_simple _) (ψ := fun i => (u, i)) (fun i _ => ⟨List.suffix_rfl, hu⟩) (fun i _ j _ hij => (Prod.mk.inj hij).2) fun e a b hl => ?_).weaken
  have hab : a ≠ b := by rintro rfl; exact (ofSimpleGraph_simple _).toLoopless.not_isLoopAt e a hl
  exact ⟨_, ladder_level hu (fun h => hab (Prod.mk.inj h).2) rfl, ⟨List.suffix_rfl, hu⟩, ⟨List.suffix_rfl, hu⟩⟩

/-! ### A path misses a part of the ladder -/

/-- A simple path as an injective sequence of vertices. -/
theorem path_sequence {α β : Type} {G : Graph α β} : ∀ {p : List (β × α)} {x y : α}, IsPath G x p y → ∃ (n : ℕ) (f : ℕ → α), f 0 = x ∧ f n = y ∧
    (∀ i < n, ∃ e, G.IsLink e (f i) (f (i + 1))) ∧ (∀ i ≤ n, ∀ j ≤ n, f i = f j → i = j) ∧ ∀ v, v ∈ walkSupport x p ↔ ∃ i ≤ n, f i = v
  | [], x, y, hp => ⟨0, fun _ => x, rfl, hp.1.2, fun i hi => by omega, fun i hi j hj _ => by omega, fun v => by
      simp only [walkSupport, List.map_nil, List.mem_singleton]
      exact ⟨fun h => ⟨0, le_rfl, h.symm⟩, fun ⟨_, _, h⟩ => h.symm⟩⟩
  | a :: p, x, y, hp => by
    obtain ⟨n, f, h0, hn, hl, hi, hs⟩ := path_sequence hp.tail
    have hx : x ∉ walkSupport a.2 p := by
      have := hp.2
      rw [walkSupport_cons, List.nodup_cons] at this
      exact this.1
    refine ⟨n + 1, fun i => Nat.casesOn i x f, rfl, hn, fun i hi' => ?_, fun i hi' j hj hij => ?_, fun v => ?_⟩
    · cases i with
      | zero => exact ⟨a.1, by simp only [h0]; exact hp.1.1⟩
      | succ i => exact hl i (by omega)
    · cases i with
      | zero =>
        cases j with
        | zero => rfl
        | succ j => exact absurd ((hs x).2 ⟨j, by omega, hij.symm⟩) hx
      | succ i =>
        cases j with
        | zero => exact absurd ((hs x).2 ⟨i, by omega, hij⟩) hx
        | succ j => rw [hi i (by omega) j (by omega) hij]
    · rw [walkSupport_cons, List.mem_cons, hs]
      constructor
      · rintro (rfl | ⟨i, hi', rfl⟩)
        exacts [⟨0, by omega, rfl⟩, ⟨i + 1, by omega, rfl⟩]
      · rintro ⟨i, hi', rfl⟩
        cases i with
        | zero => exact Or.inl rfl
        | succ i => exact Or.inr ⟨i, by omega, rfl⟩

/-- A path that starts and ends outside `W` and meets `W` enters `W` and leaves it later. -/
theorem enter_leave {α : Type} {f : ℕ → α} {n : ℕ} {W : Set α} (h0 : f 0 ∉ W) (hn : f n ∉ W) {m : ℕ} (hm : m ≤ n) (hmW : f m ∈ W) :
    ∃ i j, i + 1 < j + 1 ∧ j + 1 ≤ n ∧ f i ∉ W ∧ f (i + 1) ∈ W ∧ f j ∈ W ∧ f (j + 1) ∉ W := by
  classical
  have h1 : ∃ k, f k ∈ W := ⟨m, hmW⟩
  obtain ⟨i, hi⟩ : ∃ i, Nat.find h1 = i + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h => h0 ?_
    have := Nat.find_spec h1; rwa [h] at this
  have h2 : f (i + 1) ∈ W := hi ▸ Nat.find_spec h1
  have h3 : f i ∉ W := Nat.find_min h1 (by omega)
  have him : i + 1 ≤ m := hi ▸ Nat.find_min' h1 hmW
  have h4 : ∃ k, i + 1 ≤ k ∧ f k ∉ W := ⟨n, by omega, hn⟩
  obtain ⟨h5, h6⟩ := Nat.find_spec h4
  have h7 : Nat.find h4 ≠ i + 1 := fun h => h6 (by rw [h]; exact h2)
  obtain ⟨j, hj⟩ : ∃ j, Nat.find h4 = j + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  have h8 : f j ∈ W := by
    by_contra h
    exact Nat.find_min h4 (m := j) (by omega) ⟨by omega, h⟩
  refine ⟨i, j, by omega, hj ▸ Nat.find_min' h4 ⟨by omega, hn⟩, h3, h2, h8, by rwa [hj] at h6⟩

/-- The claim in the proof of Proposition 6.4 (iii). -/
theorem path_misses {u : List Bool} {p : List (Sym2 LV × LV)} (hp : IsPath (decoratedLadder h) x p y) :
    ∃ c : List Bool, c.length = u.length + 3 ∧ u <:+ c ∧ ∀ v ∈ walkSupport x p, ¬ c <:+ v.1 := by
  classical
  -- a node two levels below without an end of the path
  obtain ⟨g, hg, hug, hgx, hgy⟩ : ∃ g : List Bool, g.length = u.length + 2 ∧ u <:+ g ∧ ¬ g <:+ x.1 ∧ ¬ g <:+ y.1 := by
    by_contra hcon
    push Not at hcon
    have h1 : ∀ a b : Bool, a :: b :: u <:+ x.1 ∨ a :: b :: u <:+ y.1 := fun a b => by
      by_cases h : a :: b :: u <:+ x.1
      · exact Or.inl h
      · exact Or.inr (hcon _ (by simp) (List.suffix_append [a, b] u) h)
    have h2 : ∀ (z : LV) (a b a' b' : Bool), a :: b :: u <:+ z.1 → a' :: b' :: u <:+ z.1 → a = a' ∧ b = b' := fun z a b a' b' h h' => by
      have := suffix_eq h h' rfl
      simpa using this
    have h3 := h2 x; have h4 := h2 y
    rcases h1 true true with a1 | a1 <;> rcases h1 true false with a2 | a2 <;> rcases h1 false true with a3 | a3
    · exact absurd (h3 _ _ _ _ a1 a2).2 (by simp)
    · exact absurd (h3 _ _ _ _ a1 a2).2 (by simp)
    · exact absurd (h3 _ _ _ _ a1 a3).1 (by simp)
    · exact absurd (h4 _ _ _ _ a2 a3).1 (by simp)
    · exact absurd (h3 _ _ _ _ a2 a3).1 (by simp)
    · exact absurd (h4 _ _ _ _ a1 a3).1 (by simp)
    · exact absurd (h4 _ _ _ _ a1 a2).2 (by simp)
    · exact absurd (h4 _ _ _ _ a1 a2).2 (by simp)
  by_contra hcon
  push Not at hcon
  obtain ⟨n, f, h0, hn, hl, hi, hs⟩ := path_sequence hp
  -- the path uses both rails to each of the two children
  have key : ∀ b : Bool, ∃ i j, i < j ∧ j ≤ n ∧ b :: g <:+ (f (i + 1)).1 ∧ (f i = (g, 0) ∨ f i = (g, 1)) ∧ (f j = (g, 0) ∨ f j = (g, 1)) := by
    intro b
    obtain ⟨v, hv, hbv⟩ := hcon (b :: g) (by rw [List.length_cons, hg]) (hug.trans (List.suffix_cons b g))
    obtain ⟨m, hm, rfl⟩ := (hs v).1 hv
    obtain ⟨i, j, h1, h2, h3, h4, h5, h6⟩ := enter_leave (W := {v : LV | b :: g <:+ v.1}) (f := f) (n := n)
      (fun h => hgx (h0 ▸ cons_suffix h)) (fun h => hgy (hn ▸ cons_suffix h)) hm hbv
    have hend : ∀ {k k' : ℕ} {e : Sym2 LV}, (decoratedLadder h).IsLink e (f k) (f k') → b :: g <:+ (f k).1 → ¬ b :: g <:+ (f k').1 →
        f k' = (g, 0) ∨ f k' = (g, 1) := fun hl h h' => by
      obtain ⟨-, h7, h8⟩ := exit_under hl h h'
      exact h8.imp (fun h => Prod.ext h7 h) fun h => Prod.ext h7 h
    obtain ⟨e, he⟩ := hl i (by omega)
    obtain ⟨e', he'⟩ := hl j (by omega)
    exact ⟨i, j + 1, by omega, h2, h4, hend he.symm h4 h3, hend he' h5 h6⟩
  obtain ⟨i, j, h1, h2, h3, h4, h5⟩ := key true
  obtain ⟨i', j', h1', h2', h3', h4', h5'⟩ := key false
  have hinj : ∀ {k k'}, k ≤ n → k' ≤ n → f k = f k' → k = k' := fun hk hk' h => hi _ hk _ hk' h
  have hii : i = i' := by
    rcases h4 with h4 | h4 <;> rcases h5 with h5 | h5 <;> rcases h4' with h4' | h4' <;> rcases h5' with h5' | h5' <;>
      first
      | exact hinj (by omega) (by omega) (h4.trans h4'.symm)
      | (have := hinj (by omega) (by omega) (h4.trans h5.symm); omega)
      | (have := hinj (by omega) (by omega) (h4'.trans h5'.symm); omega)
      | (have e1 := hinj (by omega) (by omega) (h4.trans h5'.symm); have e2 := hinj (by omega) (by omega) (h5.trans h4'.symm); omega)
  subst hii
  have := suffix_eq h3 h3' rfl
  simp at this

/-- Proposition 6.4 (iii) for all graphs between the part over a node and the ladder. -/
theorem not_pathDeletion : ∀ (r : ℕ) {G : Graph LV (Sym2 LV)} {u : List Bool}, G ≤ decoratedLadder h → u.length + 3 * r ≤ h →
    (decoratedLadder h).induce (over h u) ≤ G → ¬ pathDeletionClass r G
  | 0, G, u, _, hu, hle, hG => (classV_zero_iff.1 hG).2 ((over_K4 (by omega)).mono hle).isMinor
  | r + 1, G, u, hGZ, hu, hle, hG => by
    obtain ⟨B, hB, hle'⟩ := exists_block hG.1 (over_nonsep (by omega)) hle
    rcases hG.2 B hB with h1 | ⟨x, p, y, hp, h1⟩
    · exact not_pathDeletion r (hB.le.trans hGZ) (by omega) hle' h1
    · obtain ⟨c, hc, huc, hcp⟩ := path_misses (u := u) (h := h) ⟨hp.1.mono (hB.le.trans hGZ), hp.2⟩
      have hsub : over h c ⊆ over h u := fun v hv => ⟨huc.trans hv.1, hv.2⟩
      refine not_pathDeletion r (u := c) (Graph.deleteVerts_le.trans (hB.le.trans hGZ)) (by omega) ⟨fun v hv => ?_, fun e a b hl => ?_⟩ h1
      · exact mem_deleteVerts.2 ⟨hle'.vertexSet_mono (hsub hv), fun h => hcp v h hv.1⟩
      · exact deleteVerts_link.2 ⟨hle'.isLink_mono ((induce_mono hsub).isLink_mono hl), fun h => hcp a h hl.2.1.1, fun h => hcp b h hl.2.2.1⟩

/-- Part (III), decorated ladders. For every `h ≥ 0` the ladder `Z_h` is in `𝒱_1`, `τ*(Z_h) ≤ 8001 · 4002`,
`d(Z_h) ≤ 4 · 8001 · 4002`, and `Z_h` is not in `𝒫_r` for any `r ≥ 0` with `3 r ≤ h`. -/
theorem decorated_ladders
    (h : ℕ) :
    classV 1 (decoratedLadder h) ∧ treeStretchSup (decoratedLadder h) ≤ 8001 * 4002 ∧
      diamondHeight (decoratedLadder h) ≤ 4 * 8001 * 4002 ∧
      ∀ r : ℕ, 3 * r ≤ h → ¬ pathDeletionClass r (decoratedLadder h) := by
  classical
  have hf := ladder_finite h
  have hall : (decoratedLadder h).induce (over h []) = decoratedLadder h := by
    refine Graph.ext ?_ fun e x y => ⟨fun h => h.1, fun hl => ⟨hl, ⟨List.nil_suffix, hl.left_mem⟩, ⟨List.nil_suffix, hl.right_mem⟩⟩⟩
    ext v; exact ⟨fun h => h.2, fun h => ⟨List.nil_suffix, h⟩⟩
  have hns : IsNonseparable (decoratedLadder h) := hall ▸ over_nonsep (Nat.zero_le _)
  obtain ⟨s, t, hE, hcell⟩ := ladder_expansion h
  obtain ⟨X, hX, hR⟩ := ladder_real (h := h) h [] (by simp)
  rw [← ladderSet_eq] at hR
  have hQf : IsFiniteLoopless ((decoratedLadder h).induce (ladderSet h)) := ladder_wf h fun v hv => hv.1
  have hrest : ∀ e ∈ E((decoratedLadder h).induce (ladderSet h)), ∀ q, IsPath ((decoratedLadder h).induce (cell e)) (s e) q (t e) →
      classU 0 (((decoratedLadder h).induce (cell e)).deleteVerts {x | x ∈ walkSupport (s e) q}) := by
    intro e he q hq
    refine classU_zero_bundle ((hE.network e he).1.mono Graph.deleteVerts_le) (x := ((s e).1, 2)) (y := ((s e).1, 3)) fun v hv => hcell e he ?_
    obtain ⟨h1, h2⟩ := mem_deleteVerts.1 hv
    refine ⟨h1, ?_⟩
    rintro (rfl | rfl)
    · exact h2 start_mem_walkSupport
    · exact h2 hq.1.end_mem_walkSupport
  have hV : classV 1 (decoratedLadder h) := by
    rw [show classV 1 (decoratedLadder h) ↔ cls true (0 + 1) (decoratedLadder h) from Iff.rfl, cls_succ]
    refine ⟨hf, fun B hB => Or.inr ⟨0, 0, true, false, le_rfl, ⟨rfl, rfl⟩, ?_⟩⟩
    rw [hB.eq_self hns]
    exact ⟨_, _, _, s, t, hQf, hR.conn, hR.classV hQf, hE, fun e he q hq => hrest e he q hq⟩
  have hstr : ∀ ℓ : Sym2 LV → ℝ, (∀ e ∈ E(decoratedLadder h), 0 < ℓ e) → Str (decoratedLadder h) ℓ (171 * 91 * 1) := by
    intro ℓ hℓ
    refine Str.substitute hf hQf hR.conn hE hℓ (by norm_num) le_rfl (fun l hl => ?_) fun e he q hq F hF => ?_
    · have := hR.str (ℓ := l) hQf hl hX
      norm_num at this; exact this
    · have h1 := hrest e he q hq
      have h2 := str_cls 0 0 false F ℓ (cls_sub (b := false) h1 hF.prop.1) hF.prop.2 (fun f hf => hℓ f ?_) (by simp)
      · simpa [base] using h2
      · exact ((hF.prop.1.trans Graph.deleteVerts_le).trans (hE.net_le he)).edgeSet_mono hf
  have hτ : treeStretchSup (decoratedLadder h) ≤ ((15561 : ℝ) : EReal) := treeStretchSup_le hf (by norm_num) fun ℓ hℓ => by
    have := hstr ℓ hℓ; norm_num at this; exact this
  refine ⟨hV, hτ.trans ?_, ?_, fun r hr => not_pathDeletion r (u := []) le_rfl (by simpa using hr) hall.le⟩
  · have : (8001 * 4002 : EReal) = ((8001 * 4002 : ℝ) : EReal) := by rw [EReal.coe_mul]; rfl
    rw [this]; exact EReal.coe_le_coe_iff.2 (by norm_num)
  · obtain ⟨d, hd, -⟩ := exists_height hf
    have h1 := (diamond_projection_stretch _ hf hns.1 hns.2.1).1.trans ((diamond_projection_stretch _ hf hns.1 hns.2.1).2.trans hτ)
    rw [hd] at h1 ⊢
    have e1 : (1 + ((d : ℕ) : EReal)) / 4 = (((1 + (d : ℝ)) / 4 : ℝ) : EReal) := by rw [EReal.coe_div, EReal.coe_add]; rfl
    rw [e1, EReal.coe_le_coe_iff] at h1
    have : (4 * 8001 * 4002 : EReal) = ((4 * 8001 * 4002 : ℝ) : EReal) := by rw [EReal.coe_mul, EReal.coe_mul]; rfl
    rw [this]
    exact EReal.coe_le_coe_iff.2 (by linarith)

end SpanningTreesIsometricSubgraphsNetwork
