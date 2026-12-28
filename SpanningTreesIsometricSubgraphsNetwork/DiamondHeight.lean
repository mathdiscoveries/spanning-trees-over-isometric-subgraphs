/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import SpanningTreesIsometricSubgraphsNetwork.DiamondMinors

/-!
# The diamond height

The diamond `D_h` is a minor of `D_(h+1)`, and a graph with `n` vertices has no minor `D_h` with `h > n`. So the diamond
height of a finite loopless graph is a natural number `d`, and for `h ≥ 1` the diamond `D_h` is a minor of the underlying
simple graph if and only if `h ≤ d` (`diamond_height_attained`). The same equivalence holds for the graph itself
(`exists_height`). The diamond height does not increase under minors.
-/

@[expose] public section

open scoped Graph

noncomputable section

namespace SpanningTreesIsometricSubgraphsNetwork

variable {α β α' β' : Type} {G : Graph α β} {Z : Graph α' β'}

theorem diamond_succ (h : ℕ) : Mnr 2 (diamond h) (diamond (h + 1)) := by
  -- the vertex `mid u true` is contracted into the first terminal of the copy with address `u`
  let S : DiamondVertex → Set DiamondVertex := fun v => {v} ∪ {x | ∃ u, u.length = h ∧ diamondStart u = v ∧ x = .mid u true}
  have hmid : ∀ u : List (Bool × Bool), u.length = h → .mid u true ∈ V(diamond (h + 1)) := fun u hu =>
    mem_diamond.2 (Or.inr (Or.inr ⟨u, true, by omega, rfl⟩))
  have hup : ∀ v ∈ V(diamond h), v ∈ V(diamond (h + 1)) := fun v hv => by
    rcases mem_diamond.1 hv with rfl | rfl | ⟨w, b, hw, rfl⟩
    · exact mem_diamond.2 (Or.inl rfl)
    · exact mem_diamond.2 (Or.inr (Or.inl rfl))
    · exact mem_diamond.2 (Or.inr (Or.inr ⟨w, b, by omega, rfl⟩))
  have hold : ∀ v ∈ V(diamond h), ∀ u : List (Bool × Bool), u.length = h → v ≠ .mid u true := by
    rintro v hv u hu rfl
    rcases mem_diamond.1 hv with h1 | h1 | ⟨w, b, hw, h1⟩
    · cases h1
    · cases h1
    · cases h1; omega
  have hl1 : ∀ u : List (Bool × Bool), u.length = h → ∃ e, (diamond (h + 1)).IsLink e (diamondStart u) (.mid u true) := fun u hu => by
    have := isLink_diamond ((true, false) :: u)
    rw [List.length_cons, hu] at this
    exact ⟨_, this⟩
  have hl2 : ∀ u : List (Bool × Bool), u.length = h → ∃ e, (diamond (h + 1)).IsLink e (.mid u true) (diamondStop u) := fun u hu => by
    have := isLink_diamond ((true, true) :: u)
    rw [List.length_cons, hu] at this
    exact ⟨_, this⟩
  refine mnr_of_sets (S := S) (diamond_simple h) ?_ ?_ ?_ ?_
  · rintro v hv x (hx | ⟨u, hu, -, rfl⟩)
    · exact (Set.mem_singleton_iff.1 hx) ▸ hup v hv
    · exact hmid u hu
  · intro v hv
    refine isConn_of_center v (Or.inl rfl) ?_
    rintro x (hx | ⟨u, hu, h1, rfl⟩)
    · rw [Set.mem_singleton_iff] at hx; subst hx; exact Reach.refl (Or.inl rfl)
    · obtain ⟨e, he⟩ := hl1 u hu
      rw [h1] at he
      exact (Reach.of_link (G := (diamond (h + 1)).induce (S v)) ⟨he, Or.inl rfl, Or.inr ⟨u, hu, h1, rfl⟩⟩).symm
  · intro v hv v' hv' hne
    refine Set.disjoint_left.2 ?_
    rintro x (hx | ⟨u, hu, h1, rfl⟩) (hx' | ⟨u', hu', h1', h2⟩)
    · exact hne ((Set.mem_singleton_iff.1 hx).symm.trans (Set.mem_singleton_iff.1 hx'))
    · exact hold v hv u' hu' ((Set.mem_singleton_iff.1 hx).symm.trans h2)
    · exact hold v' hv' u hu (Set.mem_singleton_iff.1 hx').symm
    · cases h2; exact hne (h1.symm.trans h1')
  · intro e a b hl
    have h1 := hl.1.2
    rw [hl.1.1, SimpleGraph.mem_edgeSet, SimpleGraph.fromRel_adj] at h1
    rcases h1.2 with ⟨w, hw, rfl, rfl⟩ | ⟨w, hw, rfl, rfl⟩
    · obtain ⟨f, hf⟩ := hl2 w hw
      exact ⟨_, Or.inr ⟨w, hw, rfl, rfl⟩, _, Or.inl rfl, f, hf⟩
    · obtain ⟨f, hf⟩ := hl2 w hw
      exact ⟨_, Or.inl rfl, _, Or.inr ⟨w, hw, rfl, rfl⟩, f, hf.symm⟩

theorem diamond_mono {h h' : ℕ} (hh : h ≤ h') : Mnr 2 (diamond h) (diamond h') := by
  induction hh with
  | refl => exact Mnr.weaken (@Mnr.of_le _ _ _ _ _ (diamond_simple h).toLoopless le_rfl)
  | step _ ih => exact ih.trans (diamond_succ _)

theorem diamond_card (hG : IsFiniteLoopless G) {h : ℕ} (hm : Mnr 2 (diamond h) G) : h ≤ V(G).ncard := by
  obtain ⟨-, S, φ, hS, -⟩ := hm
  have hv : ∀ i : Fin h, DiamondVertex.mid (List.replicate i (true, true)) true ∈ V(diamond h) := fun i =>
    mem_diamond.2 (Or.inr (Or.inr ⟨_, _, by simp, rfl⟩))
  choose f hf using fun i : Fin h => hS.nonempty (hv i)
  have hinj : Function.Injective f := fun i j hij => by
    by_contra hne
    refine Set.disjoint_left.1 (hS.disj _ (hv i) _ (hv j) fun h1 => hne ?_) (hf i) (hij ▸ hf j)
    have h2 := congrArg List.length (DiamondVertex.mid.inj h1).1
    simp only [List.length_replicate] at h2
    exact Fin.ext h2
  have h1 : (Set.range f).ncard = h := by
    rw [← Set.image_univ, hinj.injOn.ncard_image, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [← h1]
  exact Set.ncard_le_ncard (Set.range_subset_iff.2 fun i => hS.sub _ (hv i) (hf i)) hG.1

/-- The diamond height of a finite loopless graph is a natural number `d`, and for `h ≥ 1` the diamond `D_h` is a minor of the
underlying simple graph if and only if `h ≤ d`. -/
theorem diamond_height_attained
    {α β : Type} (G : Graph α β) (hG : IsFiniteLoopless G) :
    ∃ d : ℕ, diamondHeight G = d ∧ ∀ h : ℕ, 1 ≤ h → (IsMinor (diamond h) (simplification G) ↔ h ≤ d) := by
  classical
  let A : Set ℕ := {h | h = 0 ∨ IsMinor (diamond h) (simplification G)}
  have hA : ∀ h ∈ A, h ≤ V(G).ncard := by
    rintro h (rfl | h1)
    · exact Nat.zero_le _
    · exact diamond_card hG ((mnr_simplification (diamond_simple h) hG.2.2).1 (isMinor_iff.1 h1))
  have hne : A.Nonempty := ⟨0, Or.inl rfl⟩
  have hmem : sSup A ∈ A := Nat.sSup_mem hne ⟨_, hA⟩
  have hle : ∀ h ∈ A, h ≤ sSup A := fun h hh => le_csSup ⟨_, hA⟩ hh
  refine ⟨sSup A, le_antisymm (iSup₂_le fun h hh => EReal.coe_le_coe_iff.2 (Nat.cast_le.2 (hle h hh)))
    (le_iSup₂_of_le (sSup A) hmem le_rfl), fun h hh => ⟨fun h1 => hle h (Or.inr h1), fun h1 => ?_⟩⟩
  rcases hmem with h0 | h2
  · omega
  · exact isMinor_iff.2 ((diamond_mono h1).trans (isMinor_iff.1 h2))

/-- The diamond height as a natural number, with the diamonds that are minors of the graph itself. -/
theorem exists_height (hG : IsFiniteLoopless G) : ∃ d : ℕ, diamondHeight G = d ∧ ∀ h : ℕ, 1 ≤ h → (Mnr 2 (diamond h) G ↔ h ≤ d) := by
  obtain ⟨d, h1, h2⟩ := diamond_height_attained G hG
  exact ⟨d, h1, fun h hh => by rw [← h2 h hh, isMinor_iff, mnr_simplification (diamond_simple h) hG.2.2]⟩

theorem diamondHeight_minor (hG : IsFiniteLoopless G) (hm : Mnr 2 Z G) : diamondHeight Z ≤ diamondHeight G := by
  obtain ⟨d, h1, h2⟩ := exists_height (hm.finite hG)
  obtain ⟨d', h1', h2'⟩ := exists_height hG
  rw [h1, h1']
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact EReal.coe_le_coe_iff.2 (Nat.cast_le.2 (Nat.zero_le _))
  · exact EReal.coe_le_coe_iff.2 (Nat.cast_le.2 ((h2' d hd).1 (((h2 d hd).2 le_rfl).trans hm)))

end SpanningTreesIsometricSubgraphsNetwork
