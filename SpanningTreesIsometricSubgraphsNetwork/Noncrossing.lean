/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import SpanningTreesIsometricSubgraphsNetwork.Instances
public import SpanningTreesIsometricSubgraphsNetwork.DiamondLower
public import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
# Protected intervals without crossings

This file replaces Lemma 9.1 of the written proof. If no two protected intervals cross, the atoms are divided into classes: two
atoms are in the same class if the smallest protected interval around them is the same. For all positive lengths of the atoms the map that
subtracts from each class its sum, spread in proportion to the lengths, is a projection onto the gradient space of norm at most
two. So the graph `H^s` has no minor `D_6`.
-/

@[expose] public section

open scoped Graph

noncomputable section

namespace SpanningTreesIsometricSubgraphsNetwork

variable {I : RecoveryInstance}

/-- No two protected intervals cross. -/
def Noncrossing (I : RecoveryInstance) : Prop :=
  ∀ e ∈ I.guarded, ∀ f ∈ I.guarded, ¬ (e.1 < f.1 ∧ f.1 < e.2 ∧ e.2 < f.2)

/-- The atom `r` lies in the interval `e`. -/
def Inside {n : ℕ} (r : Fin n) (e : Fin (n + 1) × Fin (n + 1)) : Prop := (e.1 : ℕ) ≤ r ∧ (r : ℕ) < e.2

theorem exists_smallest (I : RecoveryInstance) (r : Fin I.n) : ∃ e ∈ I.guarded, Inside r e ∧ ∀ f ∈ I.guarded, Inside r f → (e.2 : ℕ) - e.1 ≤ f.2 - f.1 := by
  classical
  have h : (I.guarded.filter fun e => Inside r e).Nonempty := ⟨_, Finset.mem_filter.2 ⟨I.full, by simp [Inside]⟩⟩
  obtain ⟨e, he, h1⟩ := Finset.exists_min_image _ (fun e : Fin (I.n + 1) × Fin (I.n + 1) => (e.2 : ℕ) - e.1) h
  obtain ⟨h2, h3⟩ := Finset.mem_filter.1 he
  exact ⟨e, h2, h3, fun f hf hr => h1 f (Finset.mem_filter.2 ⟨hf, hr⟩)⟩

/-- The smallest protected interval around an atom. -/
def small (I : RecoveryInstance) (r : Fin I.n) : Fin (I.n + 1) × Fin (I.n + 1) := (exists_smallest I r).choose

theorem small_mem (r : Fin I.n) : small I r ∈ I.guarded := (exists_smallest I r).choose_spec.1

theorem small_inside (r : Fin I.n) : Inside r (small I r) := (exists_smallest I r).choose_spec.2.1

/-- The smallest interval around an atom lies in every protected interval around the atom. -/
theorem small_le (h : Noncrossing I) {r : Fin I.n} {e : Fin (I.n + 1) × Fin (I.n + 1)} (he : e ∈ I.guarded) (hr : Inside r e) :
    (e.1 : ℕ) ≤ (small I r).1 ∧ ((small I r).2 : ℕ) ≤ e.2 := by
  have h1 := (exists_smallest I r).choose_spec.2.2 e he hr
  change ((small I r).2 : ℕ) - (small I r).1 ≤ _ at h1
  have h2 := h e he _ (small_mem r)
  have h3 := h _ (small_mem r) e he
  have h4 := small_inside r
  simp only [Fin.lt_def] at h2 h3
  unfold Inside at hr h4
  omega

/-- The vectors of the gradient space are those whose sum over each class vanishes. -/
theorem noncrossing_iff (h : Noncrossing I) [DecidableEq (Fin (I.n + 1) × Fin (I.n + 1))] (x : Fin I.n → ℝ) :
    x ∈ atomGrad I ↔ ∀ r, ∑ s with small I s = small I r, x s = 0 := by
  classical
  -- an interval is a union of classes
  have key : ∀ e ∈ I.guarded, intervalSum x e = ∑ f ∈ I.guarded with (e.1 : ℕ) ≤ f.1 ∧ (f.2 : ℕ) ≤ e.2, ∑ s with small I s = f, x s := by
    intro e he
    rw [intervalSum, ← Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to (t := I.guarded.filter fun f => (e.1 : ℕ) ≤ f.1 ∧ (f.2 : ℕ) ≤ e.2) (g := small I)]
    · refine Finset.sum_congr rfl fun f hf => Finset.sum_congr ?_ fun _ _ => rfl
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hf
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      rintro rfl
      have := small_inside s
      unfold Inside at this
      omega
    · intro s hs
      exact Finset.mem_filter.2 ⟨small_mem s, small_le h he (Finset.mem_filter.1 hs).2⟩
  rw [mem_atomGrad]
  constructor
  · intro hx
    have hall : ∀ (k : ℕ) (e : _), e ∈ I.guarded → (e.2 : ℕ) - e.1 = k → ∑ s with small I s = e, x s = 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro e he hk
        have h1 := hx e he
        rw [key e he, Finset.sum_eq_single e] at h1
        · exact h1
        · intro f hf hne
          obtain ⟨h2, h3, h4⟩ := Finset.mem_filter.1 hf
          have h5 := I.lt f (guarded_mem h2)
          have h6 : ¬ ((f.1 : ℕ) = e.1 ∧ (f.2 : ℕ) = e.2) := fun h => hne (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
          simp only [Fin.lt_def] at h5
          exact ih _ (by omega) f h2 rfl
        · intro h2
          exact absurd (Finset.mem_filter.2 ⟨he, le_rfl, le_rfl⟩) h2
    exact fun r => hall _ _ (small_mem r) rfl
  · intro hx e he
    rw [key e he]
    refine Finset.sum_eq_zero fun f _ => ?_
    by_cases hf : ∃ r, small I r = f
    · obtain ⟨r, rfl⟩ := hf; exact hx r
    · refine Finset.sum_eq_zero fun s hs => absurd ⟨s, (Finset.mem_filter.1 hs).2⟩ hf

/-- Lemma 9.1, replaced: the projection of norm at most two for all lengths. -/
theorem noncrossing_proj (h : Noncrossing I) {ℓ : Fin I.n → ℝ} (hℓ : ∀ r, 0 < ℓ r) : Proj (atomGrad I) ℓ 2 := by
  classical
  let O : Fin I.n → Finset (Fin I.n) := fun r => Finset.univ.filter fun s => small I s = small I r
  have hO : ∀ r, r ∈ O r := fun r => by simp [O]
  have hOe : ∀ {r s}, s ∈ O r → O s = O r := fun {r s} hs => by simp only [O, (Finset.mem_filter.1 hs).2]
  have hL : ∀ r, 0 < ∑ s ∈ O r, ℓ s := fun r => Finset.sum_pos (fun s _ => hℓ s) ⟨r, hO r⟩
  let P : (Fin I.n → ℝ) →ₗ[ℝ] (Fin I.n → ℝ) := LinearMap.pi fun r => LinearMap.proj r - (ℓ r / ∑ s ∈ O r, ℓ s) • ∑ s ∈ O r, LinearMap.proj s
  have hP : ∀ x r, P x r = x r - ℓ r / (∑ s ∈ O r, ℓ s) * ∑ s ∈ O r, x s := fun x r => by simp [P]
  refine ⟨P, fun x => ?_, fun x hx => funext fun r => ?_, fun x hx r => ?_⟩
  · refine (noncrossing_iff h _).2 fun r => ?_
    change ∑ s ∈ O r, P x s = 0
    have h1 : ∀ s ∈ O r, P x s = x s - ℓ s * ((∑ s ∈ O r, ℓ s)⁻¹ * ∑ s ∈ O r, x s) := fun s hs => by rw [hP, hOe hs]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.sum_mul, ← mul_assoc, mul_inv_cancel₀ (hL r).ne', one_mul, sub_self]
  · have h1 : ∑ s ∈ O r, x s = 0 := (noncrossing_iff h x).1 hx r
    rw [hP, h1, mul_zero, sub_zero]
  · have h1 : |∑ s ∈ O r, x s| ≤ ∑ s ∈ O r, ℓ s := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => hx s)
    have h2 : |ℓ r / (∑ s ∈ O r, ℓ s) * ∑ s ∈ O r, x s| ≤ ℓ r := by
      rw [abs_mul, abs_of_pos (div_pos (hℓ r) (hL r))]
      calc ℓ r / (∑ s ∈ O r, ℓ s) * |∑ s ∈ O r, x s| ≤ ℓ r / (∑ s ∈ O r, ℓ s) * ∑ s ∈ O r, ℓ s :=
            mul_le_mul_of_nonneg_left h1 (div_pos (hℓ r) (hL r)).le
        _ = ℓ r := div_mul_cancel₀ _ (hL r).ne'
    rw [hP]
    exact (abs_sub _ _).trans (by linarith [hx r])

/-- Projections for all lengths of the atoms give projections for all lengths on `H^s`. -/
theorem proj_simple_all {tl hd : E(hs I) → V(I.atomicGraph)} (ho : IsOrientation (hs I) tl hd) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ ℓ : Fin I.n → ℝ, (∀ r, 0 < ℓ r) → Proj (atomGrad I) ℓ c) (ℓ' : E(hs I) → ℝ) (hℓ' : ∀ e, 0 < ℓ' e) : Proj (grad tl hd) ℓ' c := by
  classical
  let ℓ : Fin I.n → ℝ := fun r => if h : cv I r.castSucc ≠ cv I r.succ then ℓ' ⟨_, (link_hs h).edge_mem⟩ else 1
  have hℓ : ∀ r, 0 < ℓ r := fun r => by simp only [ℓ]; split_ifs; exacts [hℓ' _, one_pos]
  rw [← grad_injective (t := tl) (h := hd) (Subtype.val_injective (p := fun v => v ∈ V(I.atomicGraph)))]
  refine (h ℓ hℓ).of_functionals hc (fun k => ?_) fun r => ?_
  · obtain ⟨h0, hne, r, hr⟩ := hs_link (ho k)
    have h1 : cv I r.castSucc ≠ cv I r.succ := by rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [← h1, ← h2] <;> [exact hne; exact hne.symm]
    have h2 : ℓ r = ℓ' k := by
      simp only [ℓ, h1, ne_eq, not_false_eq_true, dite_true]
      refine congrArg ℓ' (Subtype.ext ?_)
      dsimp only
      rw [h0]
      rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
      exact Sym2.eq_swap
    rcases hr with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact ⟨LinearMap.proj r, fun p => by rw [h3, h4]; rfl, fun x hx => h2 ▸ hx r⟩
    · refine ⟨-LinearMap.proj r, fun p => by rw [h3, h4]; simp [cv], fun x hx => ?_⟩
      rw [LinearMap.neg_apply, abs_neg]; exact h2 ▸ hx r
  · by_cases h : cv I r.castSucc = cv I r.succ
    · have h' : comp I r.castSucc = comp I r.succ := congrArg Subtype.val h
      exact ⟨0, fun p => by rw [h']; simp, fun x _ => by simpa using (hℓ r).le⟩
    · have hl := link_hs h
      have h5 : ℓ r = ℓ' ⟨_, hl.edge_mem⟩ := by simp only [ℓ, h, ne_eq, not_false_eq_true, dite_true]
      rcases (ho ⟨_, hl.edge_mem⟩).eq_and_eq_or_eq_and_eq hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨LinearMap.proj ⟨_, hl.edge_mem⟩, fun p => by rw [LinearMap.proj_apply, h1, h2]; rfl, fun x hx => h5 ▸ hx _⟩
      · refine ⟨-LinearMap.proj ⟨_, hl.edge_mem⟩, fun p => by rw [LinearMap.neg_apply, LinearMap.proj_apply, h1, h2]; simp [cv], fun x hx => ?_⟩
        rw [LinearMap.neg_apply, abs_neg]; exact h5 ▸ hx _

/-- Without crossings the diamond `D_6` is not a minor of `H^s`. -/
theorem noncrossing_diamond (h : Noncrossing I) : ¬ Mnr 2 (diamond 6) (hs I) := by
  intro hm
  obtain ⟨tl, hd, ho⟩ := exists_orientation (hs I)
  have hf := hs_finite I
  have h1 := diamond_bound hf.1 hf.2.1 (hs_conn I) (by norm_num) (isMinor_iff.2 hm) ho zero_le_two
    fun ℓ hℓ => proj_simple_all ho zero_le_two (fun ℓ' hℓ' => noncrossing_proj h hℓ') ℓ hℓ
  norm_num at h1

/-! ### A maximal matching of the crossing graph -/

/-- A maximal matching meets every edge; its vertices are at most twice as many as its edges. -/
theorem exists_maximal_matching {W : Type} [Finite W] (X : SimpleGraph W) :
    ∃ M : X.Subgraph, M.IsMatching ∧ (∀ u v, X.Adj u v → u ∈ M.verts ∨ v ∈ M.verts) ∧ M.verts.ncard ≤ 2 * M.edgeSet.ncard := by
  classical
  have : Fintype W := Fintype.ofFinite W
  let A : Set ℕ := {k | ∃ M : X.Subgraph, M.IsMatching ∧ M.verts.ncard = k}
  have hA : A.Nonempty := ⟨_, ⊥, fun v hv => by simp at hv, rfl⟩
  have hb : BddAbove A := ⟨Nat.card W, by rintro _ ⟨M, -, rfl⟩; exact Set.ncard_le_card _⟩
  obtain ⟨M, hM, hk⟩ := Nat.sSup_mem hA hb
  refine ⟨M, hM, fun u v huv => ?_, ?_⟩
  · by_contra hno
    push Not at hno
    have h1 : (M ⊔ X.subgraphOfAdj huv).IsMatching := hM.sup (SimpleGraph.Subgraph.IsMatching.subgraphOfAdj huv) (by
      rw [hM.support_eq_verts, (SimpleGraph.Subgraph.IsMatching.subgraphOfAdj huv).support_eq_verts, SimpleGraph.subgraphOfAdj_verts,
        Set.disjoint_right]
      rintro w (rfl | rfl)
      exacts [hno.1, hno.2])
    have h2 : (M ⊔ X.subgraphOfAdj huv).verts.ncard ≤ sSup A := le_csSup hb ⟨_, h1, rfl⟩
    rw [← hk] at h2
    have h3 : M.verts ⊂ (M ⊔ X.subgraphOfAdj huv).verts := by
      rw [SimpleGraph.Subgraph.verts_sup]
      exact ⟨Set.subset_union_left, fun h => hno.1 (h (Or.inr (by simp)))⟩
    exact absurd (Set.ncard_lt_ncard h3) (not_lt.2 h2)
  · have h1 : M.verts.toFinset ⊆ M.edgeSet.toFinset.biUnion fun e => e.toFinset := by
      intro v hv
      obtain ⟨w, hw, -⟩ := hM (Set.mem_toFinset.1 hv)
      exact Finset.mem_biUnion.2 ⟨s(v, w), Set.mem_toFinset.2 hw, by simp⟩
    rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card', mul_comm]
    refine (Finset.card_le_card h1).trans (Finset.card_biUnion_le_card_mul _ _ _ fun e _ => ?_)
    induction e using Sym2.ind with
    | _ a b => rw [Sym2.toFinset_mk_eq]; exact Finset.card_le_two

/-- Matchings are carried along injective homomorphisms. -/
theorem matching_le {W W' : Type} [Finite W'] {X : SimpleGraph W} {J : SimpleGraph W'} (h : X.IsContained J) {M : X.Subgraph} (hM : M.IsMatching) :
    M.edgeSet.ncard ≤ matchingNumber J := by
  classical
  obtain ⟨f⟩ := h
  have : Finite (Sym2 W') := Quot.finite _
  have h1 : (M.map f.toHom).IsMatching := hM.map f.toHom f.injective
  have hb : BddAbove {m : ℕ | ∃ M : J.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = m} :=
    ⟨Nat.card (Sym2 W'), by rintro _ ⟨M, -, rfl⟩; exact Set.ncard_le_card _⟩
  refine le_csSup hb ⟨_, h1, ?_⟩
  rw [SimpleGraph.Subgraph.edgeSet_map]
  exact Set.ncard_image_of_injective _ (Sym2.map.injective f.injective)

end SpanningTreesIsometricSubgraphsNetwork
