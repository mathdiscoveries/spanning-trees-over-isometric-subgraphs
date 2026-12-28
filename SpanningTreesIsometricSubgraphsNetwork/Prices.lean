/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import SpanningTreesIsometricSubgraphsNetwork.CrossingBound
public import SpanningTreesIsometricSubgraphsNetwork.NestedMinor
public import SpanningTreesIsometricSubgraphsNetwork.NestedCrossing
public import SpanningTreesIsometricSubgraphsNetwork.NestedProjection
public import SpanningTreesIsometricSubgraphsNetwork.SubdivisionPrice
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Recovery prices of minor-closed classes

Part (V) of the theorem and Section 9.3 of the written proof, with a restricted replacement for Proposition 9.4: the bounds of the two
prices of a minor-closed class inside `𝒱_k` that contains the one-vertex graph, and instances that attain the lower bounds. For the bounds
with a crossing graph, the finite simple graph `J` has a vertex or the class contains a graph with an edge. For a lower
bound `(1 + μ) / 18` the instance in `price_witness` is a nested word if `μ > 17`, and one of two instances with two unknowns if
`μ ≤ 17`.
-/

@[expose] public section

open scoped Graph

noncomputable section

namespace SpanningTreesIsometricSubgraphsNetwork

/-! ### Two instances with two unknowns -/

theorem full_acyclic : (intervalGraph ({(0, Fin.last 2)} : Finset (Fin (2 + 1) × Fin (2 + 1)))).IsAcyclic := by
  have h1 : ({(0, Fin.last 2)} : Finset (Fin (2 + 1) × Fin (2 + 1))) ⊆ starReports 2 := by decide
  exact (SimpleGraph.isAcyclic_starGraph 0).anti ((intervalGraph_mono h1).trans (intervalGraph_star 2).le)

/-- The instance with two unknowns whose reports are the atoms and the protected full span. -/
def bareInstance : RecoveryInstance :=
  mkInstance 2 le_rfl {(0, Fin.last 2)} (by decide) (by decide) full_acyclic

theorem bare_empty : IsEmpty {e : Fin (bareInstance.n + 1) × Fin (bareInstance.n + 1) // e ∈ bareInstance.guarded ∧ e ≠ (0, Fin.last bareInstance.n)} :=
  ⟨fun e => e.2.2 (Finset.mem_singleton.1 e.2.1)⟩

/-- The vertices of `H^s`. -/
def bv (j : Fin 3) : V(bareInstance.atomicGraph) := cv bareInstance j

theorem bare_cases (v : V(bareInstance.atomicGraph)) : v = bv 0 ∨ v = bv 1 := by
  obtain ⟨j, rfl⟩ := cv_surj v
  have h1 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases h1 j with h | h | h
  · exact Or.inl (congrArg (cv bareInstance) h)
  · exact Or.inr (congrArg (cv bareInstance) h)
  · refine Or.inl ((congrArg (cv bareInstance) h).trans (Subtype.ext (SimpleGraph.ConnectedComponent.sound ?_)))
    have h2 : (intervalGraph ({(0, Fin.last 2)} : Finset (Fin (2 + 1) × Fin (2 + 1)))).Adj 0 2 := intervalGraph_adj.2 ⟨by decide, Or.inl (by decide)⟩
    exact h2.symm.reachable

/-- The graph `H^s` of this instance is a single edge. -/
theorem bare_minor {α β : Type} {G : Graph α β} (hG : IsFiniteLoopless G) (he : E(G).Nonempty) : Mnr 2 (hs bareInstance) G := by
  classical
  obtain ⟨e, he⟩ := he
  obtain ⟨x, y, hl⟩ := Graph.exists_isLink_of_mem_edgeSet he
  have hL := hG.2.2
  have hxy : x ≠ y := hl.ne
  have hS : ∀ z w, z ≠ w → (z = bv 0 ∧ w ≠ bv 0) ∨ (z ≠ bv 0 ∧ w = bv 0) := fun z w hzw => by
    rcases bare_cases z with h | h <;> rcases bare_cases w with h' | h'
    · exact absurd (h.trans h'.symm) hzw
    · exact Or.inl ⟨h, fun h2 => hzw (h.trans h2.symm)⟩
    · exact Or.inr ⟨fun h2 => hzw (h2.trans h'.symm), h'⟩
    · exact absurd (h.trans h'.symm) hzw
  refine mnr_of_sets (simplification_simple _) (S := fun v => if v = bv 0 then {x} else {y}) (fun z _ => ?_) (fun z _ => ?_)
    (fun z _ w _ hzw => ?_) fun f a b hf => ?_
  · by_cases h : z = bv 0
    · rw [ite_eq_left h]; exact Set.singleton_subset_iff.2 hl.left_mem
    · rw [ite_eq_right h]; exact Set.singleton_subset_iff.2 hl.right_mem
  · by_cases h : z = bv 0
    · rw [ite_eq_left h]; exact conn_singleton
    · rw [ite_eq_right h]; exact conn_singleton
  · rcases hS z w hzw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [ite_eq_left h1, ite_eq_right h2]; exact Set.disjoint_singleton.2 hxy
    · rw [ite_eq_right h1, ite_eq_left h2]; exact Set.disjoint_singleton.2 hxy.symm
  · rcases hS a b (hs_link hf).2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [ite_eq_left h1, ite_eq_right h2]; exact ⟨x, rfl, y, rfl, e, hl⟩
    · rw [ite_eq_right h1, ite_eq_left h2]; exact ⟨y, rfl, x, rfl, e, hl.symm⟩

/-- The graph `H^s` of `smallInstance` is a single vertex. -/
theorem small_minor : Mnr 2 (hs smallInstance) (Graph.noEdge (Set.univ : Set Unit) Empty) := by
  refine mnr_of_sets (simplification_simple _) (S := fun _ => {()}) (fun _ _ => Set.subset_univ _) (fun _ _ => conn_singleton)
    (fun z _ w _ hzw => absurd (Subtype.ext (small_component _ _)) hzw) fun f a b hf => absurd hf small_simplification_not_isLink

/-! ### The instances that attain the lower bounds -/

variable {CC : GraphClass}

theorem diamond_mem {k m : ℕ} (hC : IsMinorClosed CC) (hV : ∀ (α β : Type) (G : Graph α β), CC G → classV k G) (hm : 1 ≤ m)
    (h : ((m : ℕ) : EReal) ≤ supOver CC diamondHeight) : CC (diamond m) := by
  by_contra hc
  have h1 : supOver CC diamondHeight ≤ (((m : ℝ) - 1 : ℝ) : EReal) := by
    refine sSup_le ?_
    rintro _ ⟨α, β, G, hG, rfl⟩
    obtain ⟨d, h2, h3⟩ := exists_height (cls_fin (b := true) (k := k) (hV _ _ G hG))
    have h4 : ¬ m ≤ d := fun h4 => hc (hC G _ hG (isMinor_iff.2 ((h3 m hm).2 h4)))
    rw [h2]
    refine EReal.coe_le_coe_iff.2 ?_
    have : ((d + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast (by omega : d + 1 ≤ m)
    push_cast at this; linarith
  have h2 : (m : ℝ) ≤ (m : ℝ) - 1 := EReal.coe_le_coe_iff.1 (h.trans h1)
  linarith

theorem nested_price {h : ℕ} (hh : 1 ≤ h) : ((((h : ℝ) - 1) / 6 : ℝ) : EReal) ≤ (nested h hh).price := by
  have h1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have h2 := price_ge (I := nested h hh) (m := 2 * ((h : ℝ) - 1) / 3) mk_unit mk_atomic (fun r => mk_atoms r) (nested_uprop hh) (fun c hc => nested_proj_lower hh hc) (by linarith)
  convert h2 using 2
  ring

theorem six_pow_le {h ν : ℕ} (hh : 2 * (h : ℝ) + 1 ≤ Real.log (1 + ν)) : 6 ^ h ≤ 5 * ν + 1 := by
  have h1 : Real.exp (2 * (h : ℝ) + 1) ≤ 1 + ν := (Real.le_log_iff_exp_le (by positivity)).1 hh
  have h2 : (6 : ℝ) ≤ Real.exp 2 := by
    have := Real.exp_one_gt_d9
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
  have h3 : (6 : ℝ) ^ h ≤ Real.exp (2 * (h : ℝ) + 1) := by
    calc (6 : ℝ) ^ h ≤ Real.exp 2 ^ h := pow_le_pow_left₀ (by norm_num) h2 h
      _ = Real.exp (2 * h) := by rw [← Real.exp_nat_mul, mul_comm]
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  have h4 : ((6 ^ h : ℕ) : ℝ) ≤ ((1 + ν : ℕ) : ℝ) := by push_cast; exact h3.trans h1
  have := Nat.cast_le.1 h4
  omega

/-- The instance for both displays: `μ` is a real number at most the supremum of the diamond heights in the class. -/
theorem price_witness {k : ℕ} (hC : IsMinorClosed CC) (hV : ∀ (α β : Type) (G : Graph α β), CC G → classV k G)
    (h1 : CC (Graph.noEdge (Set.univ : Set Unit) Empty)) {μ : ℝ} (hμ : (μ : EReal) ≤ supOver CC diamondHeight) :
    ∃ I : RecoveryInstance, I.IsUnitWidth ∧ I.IsAtomicOrGuarded ∧ I.HasMatchingCrossings ∧ CC (simplification I.atomicGraph) ∧
      (((1 + μ) / 18 : ℝ) : EReal) ≤ I.price ∧ ∀ {W : Type} [Finite W] (J : SimpleGraph W), (Nonempty W ∨ ∃ (α β : Type) (G : Graph α β), CC G ∧ E(G).Nonempty) →
        μ ≤ Real.log (1 + matchingNumber J) → I.crossingGraph.IsContained J := by
  by_cases h17 : μ ≤ 17
  · have h2 : (((1 + μ) / 18 : ℝ) : EReal) ≤ 1 := EReal.coe_le_coe_iff.2 (by linarith)
    by_cases hE : ∃ (α β : Type) (G : Graph α β), CC G ∧ E(G).Nonempty
    · obtain ⟨α, β, G, hG, he⟩ := hE
      have := bare_empty
      refine ⟨bareInstance, mk_unit, mk_atomic, Or.inr inferInstance, hC G _ hG (isMinor_iff.2 (bare_minor (cls_fin (b := true) (k := k) (hV _ _ G hG)) he)),
        h2.trans (recovery_errors_finite _).2.2.2.1, fun J _ _ => ?_⟩
      exact ⟨⟨⟨fun e => (bare_empty.false e).elim, fun {e} => (bare_empty.false e).elim⟩, fun e => (bare_empty.false e).elim⟩⟩
    · refine ⟨smallInstance, small_unit, fun e he => Or.inr he, Or.inr small_crossing_subsingleton, hC _ _ h1 (isMinor_iff.2 small_minor),
        h2.trans (recovery_errors_finite _).2.2.2.1, fun J hJ _ => ?_⟩
      obtain ⟨w⟩ := hJ.resolve_right hE
      have := small_crossing_subsingleton
      exact ⟨⟨⟨fun _ => w, fun {e f} hef => absurd (Subsingleton.elim e f) hef.ne⟩, fun e f _ => Subsingleton.elim e f⟩⟩
  · push Not at h17
    set h := ⌊(μ - 1) / 2⌋₊
    have a1 : (h : ℝ) ≤ (μ - 1) / 2 := Nat.floor_le (by linarith)
    have a2 : (μ - 1) / 2 < h + 1 := Nat.lt_floor_add_one _
    have hh : 1 ≤ h := by
      have : (1 : ℝ) < h := by linarith
      exact_mod_cast this.le
    have a3 : 2 * (h : ℝ) + 1 ≤ μ := by linarith
    have a4 : CC (diamond (2 * h + 1)) := diamond_mem hC hV (by omega) (le_trans (EReal.coe_le_coe_iff.2 (by push_cast; exact a3)) hμ)
    refine ⟨nested h hh, mk_unit, mk_atomic, nested_matching hh, hC _ _ a4 (isMinor_iff.2 (nested_minor hh)),
      le_trans (EReal.coe_le_coe_iff.2 (by linarith)) (nested_price hh), fun J _ hJ => nested_contained hh J (six_pow_le (a3.trans hJ))⟩

/-! ### The upper bounds -/

theorem price_upper {I : RecoveryInstance} {k : ℕ} (hV : classV k (hs I)) {μ : ℝ} (hμ : 0 ≤ μ) (h : ∀ h : ℕ, diamondHeight (hs I) = h → 
    (∀ d : ℕ, 1 ≤ d → (Mnr 2 (diamond d) (hs I) ↔ d ≤ h)) → (h : ℝ) ≤ 9 + μ) : I.price ≤ (((10 ^ 5) ^ (k + 1) * (1 + μ) : ℝ) : EReal) := by
  obtain ⟨d, h1, h2, h3⟩ := price_height hV
  have h4 := h d h1 h2
  refine h3.trans (EReal.coe_le_coe_iff.2 ?_)
  have h5 : (171 : ℝ) ^ k ≤ (10 ^ 5) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have h6 : (1 : ℝ) ≤ 171 ^ k := one_le_pow₀ (by norm_num)
  have h7 : 1 + 122 * 171 ^ k * (1 + (d : ℝ)) ≤ 1221 * 171 ^ k * (1 + μ) := by nlinarith [mul_nonneg (zero_le_one.trans h6) hμ, mul_le_mul_of_nonneg_left h4 (zero_le_one.trans h6)]
  refine h7.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
  rw [pow_succ]; nlinarith

theorem height_log {I : RecoveryInstance} {W : Type} [Finite W] {J : SimpleGraph W} (hJ : I.crossingGraph.IsContained J) {h : ℕ}
    (h1 : ∀ d : ℕ, 1 ≤ d → (Mnr 2 (diamond d) (hs I) ↔ d ≤ h)) : (h : ℝ) ≤ 9 + Real.log (1 + matchingNumber J) := by
  have h0 : 0 ≤ Real.log (1 + (matchingNumber J : ℝ)) := Real.log_nonneg (by linarith [(Nat.cast_nonneg (matchingNumber J) : (0 : ℝ) ≤ _)])
  by_cases h8 : h < 8
  · have : (h : ℝ) < 8 := by exact_mod_cast h8
    linarith
  · obtain ⟨m, rfl⟩ : ∃ m, h = m + 8 := ⟨h - 8, by omega⟩
    have h2 := height_matching (I := I) (ν := matchingNumber J) (m := m) (fun M hM => matching_le hJ hM) ((h1 _ (by omega)).2 le_rfl)
    have h3 : (4 : ℝ) ^ m ≤ 2 * (1 + matchingNumber J) := by
      have : ((4 ^ m : ℕ) : ℝ) ≤ ((2 * matchingNumber J : ℕ) : ℝ) := Nat.cast_le.2 h2
      push_cast at this; linarith
    have h4 := Real.log_le_log (by positivity) h3
    rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity)] at h4
    have h5 : (1 : ℝ) ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; have := Real.log_two_gt_d9; push_cast; linarith
    have h6 := Real.log_two_lt_d9
    push_cast
    nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

/-! ### The four theorems -/

theorem sup_nonneg (h1 : CC (Graph.noEdge (Set.univ : Set Unit) Empty)) : 0 ≤ supOver CC diamondHeight :=
  le_trans (le_iSup₂_of_le (f := fun (h : ℕ) (_ : h = 0 ∨ IsMinor (diamond h) (simplification (Graph.noEdge (Set.univ : Set Unit) Empty))) => (h : EReal)) 0 (Or.inl rfl) (by simp))
    (le_sSup ⟨_, _, _, h1, rfl⟩)

theorem min_real {D : EReal} (hD : 0 ≤ D) {x : ℝ} (hx : 0 ≤ x) : ∃ μ : ℝ, 0 ≤ μ ∧ min D (x : EReal) = μ := by
  induction D with
  | bot => simp at hD
  | coe d => exact ⟨min d x, le_min (EReal.coe_nonneg.1 hD) hx, (EReal.coe_strictMono.monotone.map_min).symm⟩
  | top => exact ⟨x, hx, min_eq_right le_top⟩

theorem coe_lower (μ : ℝ) : (1 / 18 : EReal) * (1 + (μ : EReal)) = (((1 + μ) / 18 : ℝ) : EReal) := by
  rw [show (1 + μ) / 18 = 1 / 18 * (1 + μ) by ring, EReal.coe_mul, EReal.coe_add, EReal.coe_div]; rfl

theorem coe_upper (k : ℕ) (μ : ℝ) : (10 ^ 5 : EReal) ^ (k + 1) * (1 + (μ : EReal)) = (((10 ^ 5) ^ (k + 1) * (1 + μ) : ℝ) : EReal) := by
  rw [EReal.coe_mul, EReal.coe_add, coe_pow', coe_pow']; rfl

/-- Part (V), attainment for the first display. Under the hypotheses of `crossing_price_bounds` a single recovery instance with
unit widths, all of whose reports are atoms or protected, with `H^s` in `CC` and with a crossing graph isomorphic to a
subgraph of `J`, has price at least `(1 + min {d(CC), log (1 + ν(J))}) / 18`. Its crossing graph is a perfect matching or has
at most one vertex. -/
theorem crossing_price_attained
    (k : ℕ) (CC : GraphClass) {W : Type} [Finite W] (J : SimpleGraph W) (hC : IsMinorClosed CC)
    (hV : ∀ (α β : Type) (G : Graph α β), CC G → classV k G) (h1 : CC (Graph.noEdge (Set.univ : Set Unit) Empty))
    (hJ : Nonempty W ∨ ∃ (α β : Type) (G : Graph α β), CC G ∧ E(G).Nonempty) :
    ∃ I : RecoveryInstance, I.IsUnitWidth ∧ I.IsAtomicOrGuarded ∧ I.HasMatchingCrossings ∧
      CC (simplification I.atomicGraph) ∧ I.crossingGraph.IsContained J ∧
      (1 / 18) * (1 + min (supOver CC diamondHeight) (Real.log (1 + matchingNumber J) : ℝ)) ≤ I.price := by
  have hlog : 0 ≤ Real.log (1 + (matchingNumber J : ℝ)) := Real.log_nonneg (by linarith [(Nat.cast_nonneg (matchingNumber J) : (0 : ℝ) ≤ _)])
  obtain ⟨μ, -, h2⟩ := min_real (sup_nonneg h1) hlog
  obtain ⟨I, a1, a2, a3, a4, a5, a6⟩ := price_witness hC hV h1 (μ := μ) (h2 ▸ min_le_left _ _)
  refine ⟨I, a1, a2, a3, a4, a6 J hJ (EReal.coe_le_coe_iff.1 (h2 ▸ min_le_right _ _)), ?_⟩
  rw [h2, coe_lower]; exact a5

/-- Part (V), first display. Let `k ≥ 0`, let `CC` be a minor-closed class of graphs that is contained in `𝒱_k` and contains the
graph with one vertex, and let `J` be a finite simple graph. Assume that `J` has a vertex or that `CC` contains a graph with
at least one edge. With `m = min {d(CC), log (1 + ν(J))}` the price satisfies
`(1 + m) / 18 ≤ R(CC, J) ≤ (10^5)^(k+1) (1 + m)`. -/
theorem crossing_price_bounds
    (k : ℕ) (CC : GraphClass) {W : Type} [Finite W] (J : SimpleGraph W) (hC : IsMinorClosed CC)
    (hV : ∀ (α β : Type) (G : Graph α β), CC G → classV k G) (h1 : CC (Graph.noEdge (Set.univ : Set Unit) Empty))
    (hJ : Nonempty W ∨ ∃ (α β : Type) (G : Graph α β), CC G ∧ E(G).Nonempty) :
    (1 / 18) * (1 + min (supOver CC diamondHeight) (Real.log (1 + matchingNumber J) : ℝ)) ≤ crossingPrice CC J ∧
    crossingPrice CC J ≤ (10 ^ 5) ^ (k + 1) * (1 + min (supOver CC diamondHeight) (Real.log (1 + matchingNumber J) : ℝ)) := by
  constructor
  · obtain ⟨I, -, -, -, a4, a5, a6⟩ := crossing_price_attained k CC J hC hV h1 hJ
    exact a6.trans (le_max_of_le_right
      (le_iSup₂_of_le (f := fun (I : RecoveryInstance) (_ : CC (simplification I.atomicGraph) ∧ I.crossingGraph.IsContained J) => I.price) I ⟨a4, a5⟩ le_rfl))
  · have hlog : 0 ≤ Real.log (1 + (matchingNumber J : ℝ)) := Real.log_nonneg (by linarith [(Nat.cast_nonneg (matchingNumber J) : (0 : ℝ) ≤ _)])
    obtain ⟨μ, h0, h2⟩ := min_real (sup_nonneg h1) hlog
    rw [h2, coe_upper]
    refine max_le (EReal.coe_nonneg.2 (by positivity)) (iSup₂_le fun I hI => price_upper (hV _ _ _ hI.1) h0 fun h h3 h4 => ?_)
    have h5 : ((h : ℕ) : EReal) ≤ supOver CC diamondHeight := h3 ▸ le_sSup ⟨_, _, _, hI.1, rfl⟩
    have h6 : (((h : ℝ) - 9 : ℝ) : EReal) ≤ μ := by
      rw [← h2]
      refine le_min (le_trans (EReal.coe_le_coe_iff.2 (by linarith)) h5) (EReal.coe_le_coe_iff.2 ?_)
      linarith [height_log hI.2 h4]
    linarith [EReal.coe_le_coe_iff.1 h6]

/-- Part (V), attainment for the second display. Let `k ≥ 0`, and let `CC` be a minor-closed class of graphs that is contained in
`𝒱_k` and contains the graph with one vertex. Consider the recovery instances with unit widths, all of whose reports are atoms
or protected, with `H^s` in `CC` and with a crossing graph that is a perfect matching or has at most one vertex. If `d(CC)` is
finite, one of them has price at least `(1 + d(CC)) / 18`. If `d(CC)` is infinite, their prices are arbitrarily large. -/
theorem class_price_attained
    (k : ℕ) (CC : GraphClass) (hC : IsMinorClosed CC) (hV : ∀ (α β : Type) (G : Graph α β), CC G → classV k G)
    (h1 : CC (Graph.noEdge (Set.univ : Set Unit) Empty)) :
    (supOver CC diamondHeight < ⊤ → ∃ I : RecoveryInstance, I.IsUnitWidth ∧ I.IsAtomicOrGuarded ∧ I.HasMatchingCrossings ∧
      CC (simplification I.atomicGraph) ∧ (1 / 18) * (1 + supOver CC diamondHeight) ≤ I.price) ∧
    (supOver CC diamondHeight = ⊤ → ∀ r : ℝ, ∃ I : RecoveryInstance, I.IsUnitWidth ∧ I.IsAtomicOrGuarded ∧ I.HasMatchingCrossings ∧
      CC (simplification I.atomicGraph) ∧ (r : EReal) ≤ I.price) := by
  constructor
  · intro ht
    obtain ⟨μ, h2⟩ : ∃ μ : ℝ, supOver CC diamondHeight = μ :=
      ⟨_, (EReal.coe_toReal ht.ne (ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (sup_nonneg h1)))).symm⟩
    obtain ⟨I, a1, a2, a3, a4, a5, -⟩ := price_witness hC hV h1 (μ := μ) h2.ge
    refine ⟨I, a1, a2, a3, a4, ?_⟩
    rw [h2, coe_lower]; exact a5
  · intro ht r
    obtain ⟨I, a1, a2, a3, a4, a5, -⟩ := price_witness hC hV h1 (μ := 18 * r - 1) (ht ▸ le_top)
    exact ⟨I, a1, a2, a3, a4, le_trans (EReal.coe_le_coe_iff.2 (by linarith)) a5⟩

/-- Part (V), second display. Let `k ≥ 0`, and let `CC` be a minor-closed class of graphs that is contained in `𝒱_k` and contains
the graph with one vertex. Then `(1 + d(CC)) / 18 ≤ R(CC) ≤ (10^5)^(k+1) (1 + d(CC))` in the extended real numbers, and
`R(CC)` is infinite if and only if `d(CC)` is infinite. -/
theorem class_price_bounds
    (k : ℕ) (CC : GraphClass) (hC : IsMinorClosed CC) (hV : ∀ (α β : Type) (G : Graph α β), CC G → classV k G)
    (h1 : CC (Graph.noEdge (Set.univ : Set Unit) Empty)) :
    (1 / 18) * (1 + supOver CC diamondHeight) ≤ classPrice CC ∧
    classPrice CC ≤ (10 ^ 5) ^ (k + 1) * (1 + supOver CC diamondHeight) ∧
    (classPrice CC = ⊤ ↔ supOver CC diamondHeight = ⊤) := by
  have hle : ∀ I : RecoveryInstance, CC (simplification I.atomicGraph) → I.price ≤ classPrice CC := fun I hI =>
    le_max_of_le_right (le_iSup₂_of_le (f := fun (I : RecoveryInstance) (_ : CC (simplification I.atomicGraph)) => I.price) I hI le_rfl)
  obtain ⟨b1, b2⟩ := class_price_attained k CC hC hV h1
  rcases eq_or_ne (supOver CC diamondHeight) ⊤ with ht | ht
  · have h2 : classPrice CC = ⊤ := by
      refine EReal.eq_top_iff_forall_lt _ |>.2 fun r => ?_
      obtain ⟨I, -, -, -, a4, a5⟩ := b2 ht (r + 1)
      exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (lt_add_one r)) (a5.trans (hle I a4))
    refine ⟨h2 ▸ le_top, ?_, by simp [h2, ht]⟩
    have h3 : (1 : EReal) + ⊤ = ⊤ := rfl
    have h4 : (10 ^ 5 : EReal) ^ (k + 1) = (((10 ^ 5) ^ (k + 1) : ℝ) : EReal) := by rw [coe_pow', coe_pow']; rfl
    rw [ht, h3, h4, EReal.coe_mul_top_of_pos (by positivity)]
    exact le_top
  · have ht' := lt_top_iff_ne_top.2 ht
    obtain ⟨I, -, -, -, a4, a5⟩ := b1 ht'
    obtain ⟨μ, h2⟩ : ∃ μ : ℝ, supOver CC diamondHeight = μ :=
      ⟨_, (EReal.coe_toReal ht (ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (sup_nonneg h1)))).symm⟩
    have h0 : 0 ≤ μ := EReal.coe_nonneg.1 (h2 ▸ sup_nonneg h1)
    have h3 : classPrice CC ≤ (((10 ^ 5) ^ (k + 1) * (1 + μ) : ℝ) : EReal) := by
      refine max_le (EReal.coe_nonneg.2 (by positivity)) (iSup₂_le fun I hI => price_upper (hV _ _ _ hI) h0 fun h h3 h4 => ?_)
      have h5 : ((h : ℕ) : EReal) ≤ supOver CC diamondHeight := h3 ▸ le_sSup ⟨_, _, _, hI, rfl⟩
      rw [h2] at h5
      linarith [EReal.coe_le_coe_iff.1 (show ((h : ℝ) : EReal) ≤ μ from h5)]
    refine ⟨a5.trans (hle I a4), by rw [h2, coe_upper]; exact h3, fun h => ?_, fun h => absurd h ht⟩
    exact absurd (h ▸ h3) (not_le.2 (EReal.coe_lt_top _))

end SpanningTreesIsometricSubgraphsNetwork
