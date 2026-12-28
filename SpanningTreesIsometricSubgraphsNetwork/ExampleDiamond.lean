/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpanningTreesIsometricSubgraphsNetwork.ExampleGraphs

/-!
# Path decompositions of an edge, and small diamonds

The pathwidth and the diamond height of a single edge, and the fact that `D_h` has diamond height at least `h`.
-/

@[expose] public section

open scoped Graph

noncomputable section

namespace SpanningTreesIsometricSubgraphsNetwork

theorem edge_decomposition : IsPathDecomposition edgeGraph (m := 1) fun _ => Set.univ :=
  ⟨fun _ => vertexSet_edge.ge, fun _ _ => ⟨0, trivial⟩, fun _ _ _ _ => ⟨0, trivial, trivial⟩, fun _ _ => by simpa using Set.ordConnected_univ⟩

theorem pathwidth_edge : pathwidth edgeGraph = 1 := by
  refine le_antisymm (Nat.sInf_le ⟨1, _, edge_decomposition, by simp⟩)
    (le_csInf ⟨1, 1, _, edge_decomposition, by simp⟩ ?_)
  rintro w ⟨m, X, hX, rfl⟩
  obtain ⟨j, h1, h2⟩ := hX.edge () false true ((isLink_edge _ _ _).2 (by simp))
  have h3 : X j = Set.univ := by ext b; cases b <;> simp [h1, h2]
  have h4 := Finset.le_sup (f := fun j => (X j).ncard) (Finset.mem_univ j)
  simp only [h3, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_bool] at h4
  omega

theorem diamondStart_eq_mid {w u : List (Bool × Bool)} {b : Bool} (h : diamondStart w = .mid u b) :
    ∃ v, w = v ++ (b, true) :: u := by
  induction w with
  | nil => simp [diamondStart] at h
  | cons a w ih =>
    obtain ⟨c, _ | _⟩ := a
    · obtain ⟨v, rfl⟩ := ih (by simpa [diamondStart] using h)
      exact ⟨(c, false) :: v, rfl⟩
    · simp only [diamondStart, DiamondVertex.mid.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], rfl⟩

theorem diamondStop_eq_mid {w u : List (Bool × Bool)} {b : Bool} (h : diamondStop w = .mid u b) :
    ∃ v, w = v ++ (b, false) :: u := by
  induction w with
  | nil => simp [diamondStop] at h
  | cons a w ih =>
    obtain ⟨c, _ | _⟩ := a
    · simp only [diamondStop, DiamondVertex.mid.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], rfl⟩
    · obtain ⟨v, rfl⟩ := ih (by simpa [diamondStop] using h)
      exact ⟨(c, true) :: v, rfl⟩

theorem diamondStart_ne_sink (w : List (Bool × Bool)) : diamondStart w ≠ .sink := by
  induction w with
  | nil => simp [diamondStart]
  | cons a w ih => obtain ⟨c, _ | _⟩ := a <;> simp [diamondStart, ih]

theorem diamondStop_ne_source (w : List (Bool × Bool)) : diamondStop w ≠ .source := by
  induction w with
  | nil => simp [diamondStop]
  | cons a w ih => obtain ⟨c, _ | _⟩ := a <;> simp [diamondStop, ih]

theorem diamondStart_ne_stop (w : List (Bool × Bool)) : diamondStart w ≠ diamondStop w := by
  intro h
  cases h1 : diamondStart w with
  | source => exact diamondStop_ne_source w (h ▸ h1)
  | sink => exact diamondStart_ne_sink w h1
  | mid u b =>
    obtain ⟨v, hv⟩ := diamondStart_eq_mid h1
    obtain ⟨v', hv'⟩ := diamondStop_eq_mid (h ▸ h1)
    have := (List.append_inj' (hv.symm.trans hv') (by simp)).2
    simp at this

theorem mem_diamond {h : ℕ} {v : DiamondVertex} :
    v ∈ V(diamond h) ↔ v = .source ∨ v = .sink ∨ ∃ w b, w.length < h ∧ v = .mid w b := by
  simp [diamond, or_assoc]

theorem isLink_diamond (w : List (Bool × Bool)) :
    (diamond w.length).IsLink s(diamondStart w, diamondStop w) (diamondStart w) (diamondStop w) := by
  have h1 : diamondStart w ∈ V(diamond w.length) := by
    rw [mem_diamond]
    cases h : diamondStart w with
    | source => simp
    | sink => simp
    | mid u b =>
      obtain ⟨v, hv⟩ := diamondStart_eq_mid h
      exact .inr (.inr ⟨u, b, by rw [hv]; simp; omega, rfl⟩)
  have h2 : diamondStop w ∈ V(diamond w.length) := by
    rw [mem_diamond]
    cases h : diamondStop w with
    | source => simp
    | sink => simp
    | mid u b =>
      obtain ⟨v, hv⟩ := diamondStop_eq_mid h
      exact .inr (.inr ⟨u, b, by rw [hv]; simp; omega, rfl⟩)
  refine ⟨⟨rfl, ?_⟩, h1, h2⟩
  rw [SimpleGraph.mem_edgeSet, SimpleGraph.fromRel_adj]
  exact ⟨diamondStart_ne_stop w, .inl ⟨w, rfl, rfl, rfl⟩⟩

/-- For `h ≥ 1` the diamond `D_h` has two different edges at its first terminal. -/
theorem diamond_two_edges (h : ℕ) : ∃ e ∈ E(diamond (h + 1)), ∃ f ∈ E(diamond (h + 1)), e ≠ f := by
  have key : ∀ b : Bool, s(DiamondVertex.source, .mid (List.replicate h (true, false)) b) ∈ E(diamond (h + 1)) := by
    intro b
    have h1 := (isLink_diamond ((b, false) :: List.replicate h (true, false))).edge_mem
    have h2 : ∀ n : ℕ, diamondStart (List.replicate n (true, false)) = .source := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => simpa [List.replicate_succ, diamondStart] using ih
    simpa [diamondStart, diamondStop, h2] using h1
  exact ⟨_, key true, _, key false, by simp⟩

theorem diamond_simple (h : ℕ) : (diamond h).Simple where
  not_isLoopAt e x h := (ofSimpleGraph_simple _).not_isLoopAt e x h.1
  eq_of_isLink _ _ _ _ h h' := (ofSimpleGraph_simple _).eq_of_isLink h.1 h'.1

/-- A simple graph is a minor of its underlying simple graph. -/
theorem minor_simplification {α β : Type} (G : Graph α β) [hG : G.Simple] : IsMinor G (simplification G) := by
  choose s t hst using fun e : E(G) => Graph.exists_isLink_of_mem_edgeSet e.2
  have key : ∀ (e : E(G)) (z w : α) (h : G.IsLink e z w),
      s((⟨s e, (hst e).left_mem⟩ : V(G)), ⟨t e, (hst e).right_mem⟩) = s(⟨z, h.left_mem⟩, ⟨w, h.right_mem⟩) := by
    intro e z w h
    rcases (hst e).eq_and_eq_or_eq_and_eq h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [h1, h2]
    · simp [h1, h2]
  refine ⟨hG.toLoopless, fun z => {v | v.1 = z},
    fun e => s(⟨s e, (hst e).left_mem⟩, ⟨t e, (hst e).right_mem⟩), fun z hz => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · exact fun _ _ => trivial
  · refine conn_of_vertexSet (v := (⟨z, hz⟩ : V(G))) ?_
    ext v
    simp [Subtype.ext_iff]
  · rintro z - w - h
    exact Set.disjoint_left.2 fun v h1 h2 => h (h1.symm.trans h2)
  · intro e f h
    have h1 := key f _ _ (hst f)
    rcases Sym2.eq_iff.1 h with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · refine Subtype.ext ((hst e).eq ?_)
      have h4 : s e = s f := congrArg Subtype.val h2
      have h5 : t e = t f := congrArg Subtype.val h3
      rw [h4, h5]
      exact hst f
    · refine Subtype.ext ((hst e).eq ?_)
      have h4 : s e = t f := congrArg Subtype.val h2
      have h5 : t e = s f := congrArg Subtype.val h3
      rw [h4, h5]
      exact (hst f).symm
  · intro e z w h
    refine ⟨⟨z, h.left_mem⟩, rfl, ⟨w, h.right_mem⟩, rfl, key e z w h, ?_⟩
    dsimp only
    rw [key e z w h]
    exact ⟨fun h' => h.ne (Subtype.ext_iff.1 h'), h.adj⟩

theorem one_le_diamondHeight_diamond (h : ℕ) : (h : EReal) ≤ diamondHeight (diamond h) :=
  le_iSup₂_of_le h (.inr (@minor_simplification _ _ _ (diamond_simple h))) le_rfl

theorem diamondHeight_edge : diamondHeight edgeGraph = 0 := by
  refine le_antisymm (iSup₂_le fun h hh => ?_) (le_iSup₂_of_le 0 (.inl rfl) (by simp))
  rcases hh with rfl | hh
  · simp
  · rcases h with _ | h
    · simp
    · exfalso
      obtain ⟨e, he, f, hf, hne⟩ := diamond_two_edges h
      obtain ⟨-, S, φ, -, -, hφ, hl⟩ := hh
      have key : ∀ e, φ e = s(edgeEnd false, edgeEnd true) := by
        intro e
        obtain ⟨z, w, hzw⟩ := Graph.exists_isLink_of_mem_edgeSet e.2
        obtain ⟨x, -, y, -, h1, h2⟩ := hl e z w hzw
        rw [h1] at h2 ⊢
        have h3 : x ≠ y := (SimpleGraph.mem_edgeSet _).1 h2 |>.ne
        obtain ⟨x, hx⟩ := x
        obtain ⟨y, hy⟩ := y
        cases x <;> cases y <;> first | exact absurd rfl h3 | rfl | exact Sym2.eq_swap
      exact hne (Subtype.ext_iff.1 (hφ ((key ⟨e, he⟩).trans (key ⟨f, hf⟩).symm)))

end SpanningTreesIsometricSubgraphsNetwork
