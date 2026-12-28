/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import SpanningTreesIsometricSubgraphsNetwork.NestedWords
public import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
# The crossing graph of the nested words

Lemma 9.5 (i) of the written proof: two protected intervals of `𝒲_h` cross exactly if they are the two intervals of one node. So the
crossing graph is a perfect matching. It has `(6^h - 1) / 5` edges, and it is isomorphic to a subgraph of every finite graph with a
matching of at least this size.
-/

@[expose] public section

noncomputable section

namespace SpanningTreesIsometricSubgraphsNetwork

/-- The interval `b` of the node with the number `k` and level `t + 1`. -/
def IsIv (t k : ℕ) (b : Bool) (x y : ℕ) : Prop := if b then IsSecond t k x y else IsFirst t k x y

theorem iv_iff {t k x y : ℕ} {b : Bool} : IsIv t k b x y ↔ x = 6 ^ t * (6 * k + 2 * b.toNat) ∧ y = 6 ^ t * (6 * k + 4 + 2 * b.toNat) := by
  cases b <;> simp [IsIv, IsFirst, IsSecond]

/-- A multiple of a power of six is not strictly inside a smaller node. -/
theorem no_multiple {t s k j : ℕ} (h : t < s) (h1 : 6 ^ t * (6 * k) < 6 ^ s * j) (h2 : 6 ^ s * j < 6 ^ t * (6 * k + 6)) : False := by
  obtain ⟨d, rfl⟩ : ∃ d, s = t + 1 + d := ⟨s - t - 1, by omega⟩
  have e1 : 6 ^ (t + 1 + d) * j = 6 ^ t * (6 * (6 ^ d * j)) := by ring
  rw [e1] at h1 h2
  have h3 := Nat.lt_of_mul_lt_mul_left h1
  have h4 := Nat.lt_of_mul_lt_mul_left h2
  omega

/-- Crossing intervals belong to the same node. -/
theorem iv_cross {t k s j : ℕ} {b c : Bool} {x y x' y' : ℕ} (h : IsIv t k b x y) (h' : IsIv s j c x' y') (h1 : x < x') (h2 : x' < y) (h3 : y < y') :
    t = s ∧ k = j ∧ b = false ∧ c = true := by
  rw [iv_iff] at h h'
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨rfl, rfl⟩ := h'
  have hb : b.toNat ≤ 1 := Bool.toNat_le b
  have hc : c.toNat ≤ 1 := Bool.toNat_le c
  rcases lt_trichotomy t s with hts | rfl | hts
  · exact (no_multiple (k := k) hts (lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) h1) (lt_of_lt_of_le h2 (Nat.mul_le_mul_left _ (by omega)))).elim
  · have a1 := Nat.lt_of_mul_lt_mul_left h1
    have a2 := Nat.lt_of_mul_lt_mul_left h2
    have a3 := Nat.lt_of_mul_lt_mul_left h3
    cases b <;> cases c <;> simp at a1 a2 a3 ⊢ <;> omega
  · exact (no_multiple (k := j) hts (lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) h2) (lt_of_lt_of_le h3 (Nat.mul_le_mul_left _ (by omega)))).elim

theorem iv_cross' {t k : ℕ} {x y x' y' : ℕ} (h : IsIv t k false x y) (h' : IsIv t k true x' y') : x < x' ∧ x' < y ∧ y < y' := by
  rw [iv_iff] at h h'
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨rfl, rfl⟩ := h'
  have : 0 < 6 ^ t := by positivity
  refine ⟨?_, ?_, ?_⟩ <;> refine Nat.mul_lt_mul_of_pos_left ?_ this <;> simp

variable {h : ℕ} (hh : 1 ≤ h)

/-- The nodes of level at least one. -/
abbrev Node (h : ℕ) : Type := Σ t : Fin h, Fin (6 ^ (h - 1 - t))

theorem node_card (h : ℕ) : 5 * Fintype.card (Node h) + 1 = 6 ^ h := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun t => 6 ^ (h - 1 - t)), Finset.sum_range_reflect (fun t => 6 ^ t)]
  induction h with
  | zero => simp
  | succ h ih => rw [Finset.sum_range_succ, pow_succ]; omega

/-- The vertices of the crossing graph of `𝒲_h`. -/
abbrev IvVertex : Type := {e : Fin (6 ^ h + 1) × Fin (6 ^ h + 1) // e ∈ nestedB h ∧ e ≠ (0, Fin.last (6 ^ h))}

theorem vertex_iv (e : IvVertex (h := h)) : ∃ (a : Node h) (b : Bool), IsIv a.1 a.2 b e.1.1 e.1.2 := by
  rcases mem_nestedB.1 e.2.1 with h1 | ⟨t, k, ht, hk, h1 | h1⟩
  · exact absurd h1 e.2.2
  · exact ⟨⟨⟨t, ht⟩, ⟨k, hk⟩⟩, false, h1⟩
  · exact ⟨⟨⟨t, ht⟩, ⟨k, hk⟩⟩, true, h1⟩

theorem iv_vertex (a : Node h) (b : Bool) : ∃ e : IvVertex (h := h), IsIv a.1 a.2 b e.1.1 e.1.2 := by
  obtain ⟨⟨t, ht⟩, ⟨k, hk⟩⟩ := a
  have h1 := node_le ht hk
  have h0 : 0 < 6 ^ t := by positivity
  have h2 : ∀ m ≤ 6, 6 ^ t * (6 * k + m) ≤ 6 ^ h := fun m hm => (Nat.mul_le_mul_left _ (by omega)).trans h1
  have hb : b.toNat ≤ 1 := Bool.toNat_le b
  refine ⟨⟨(⟨6 ^ t * (6 * k + 2 * b.toNat), Nat.lt_succ_of_le (h2 _ (by omega))⟩,
    ⟨6 ^ t * (6 * k + 4 + 2 * b.toNat), Nat.lt_succ_of_le (by rw [add_assoc]; exact h2 _ (by omega))⟩), ?_, fun h3 => ?_⟩, iv_iff.2 ⟨rfl, rfl⟩⟩
  · refine mem_nestedB.2 (Or.inr ⟨t, k, ht, hk, ?_⟩)
    have h4 : IsIv t k b (6 ^ t * (6 * k + 2 * b.toNat)) (6 ^ t * (6 * k + 4 + 2 * b.toNat)) := iv_iff.2 ⟨rfl, rfl⟩
    cases b
    · exact Or.inl h4
    · exact Or.inr h4
  · have h4 := congrArg (fun e => (e.1 : ℕ)) h3
    have h5 := congrArg (fun e => (e.2 : ℕ)) h3
    simp only [Fin.val_zero, Fin.val_last] at h4 h5
    cases b
    · have h6 : 6 ^ t * (6 * k + 4 + 2 * false.toNat) < 6 ^ t * (6 * k + 6) := Nat.mul_lt_mul_of_pos_left (by simp) h0
      omega
    · have h6 := Nat.mul_pos h0 (show 0 < 6 * k + 2 * true.toNat by simp)
      omega

theorem iv_unique {t k : ℕ} {b : Bool} {e f : Fin (6 ^ h + 1) × Fin (6 ^ h + 1)} (he : IsIv t k b e.1 e.2) (hf : IsIv t k b f.1 f.2) : e = f := by
  rw [iv_iff] at he hf
  exact Prod.ext (Fin.ext (he.1.trans hf.1.symm)) (Fin.ext (he.2.trans hf.2.symm))

/-- Adjacency in the crossing graph. -/
theorem nested_adj {e f : IvVertex (h := h)} {a a' : Node h} {b b' : Bool} (he : IsIv a.1 a.2 b e.1.1 e.1.2) (hf : IsIv a'.1 a'.2 b' f.1.1 f.1.2) :
    (nested h hh).crossingGraph.Adj e f ↔ a = a' ∧ b ≠ b' := by
  have hnode : (a.1 : ℕ) = a'.1 → (a.2 : ℕ) = a'.2 → a = a' := fun h1 h2 => by
    obtain ⟨t, k⟩ := a
    obtain ⟨t', k'⟩ := a'
    obtain rfl : t = t' := Fin.ext h1
    rw [show k = k' from Fin.ext h2]
  have hdef : (nested h hh).crossingGraph.Adj e f ↔ e ≠ f ∧ ((e.1.1 < f.1.1 ∧ f.1.1 < e.1.2 ∧ e.1.2 < f.1.2) ∨ (f.1.1 < e.1.1 ∧ e.1.1 < f.1.2 ∧ f.1.2 < e.1.2)) := by
    rw [RecoveryInstance.crossingGraph]; exact SimpleGraph.fromRel_adj _ _ _
  rw [hdef]
  constructor
  · rintro ⟨-, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩
    · obtain ⟨h4, h5, rfl, rfl⟩ := iv_cross he hf h1 h2 h3
      exact ⟨hnode h4 h5, by simp⟩
    · obtain ⟨h4, h5, rfl, rfl⟩ := iv_cross hf he h1 h2 h3
      exact ⟨hnode h4.symm h5.symm, by simp⟩
  · rintro ⟨rfl, hbb⟩
    cases b <;> cases b' <;> simp only [ne_eq, not_true_eq_false, reduceCtorEq, not_false_eq_true] at hbb
    · have h1 := iv_cross' he hf
      exact ⟨fun h2 => by rw [h2] at h1; exact lt_irrefl _ h1.1, Or.inl h1⟩
    · have h1 := iv_cross' hf he
      exact ⟨fun h2 => by rw [h2] at h1; exact lt_irrefl _ h1.1, Or.inr h1⟩

/-- Lemma 9.5 (i): the crossing graph is a perfect matching. -/
theorem nested_matching : (nested h hh).HasMatchingCrossings := by
  refine Or.inl ?_
  change ∀ e : IvVertex (h := h), ∃! f : IvVertex (h := h), (nested h hh).crossingGraph.Adj e f
  intro e
  obtain ⟨a, b, he⟩ := vertex_iv e
  obtain ⟨f, hf⟩ := iv_vertex a (!b)
  refine ⟨f, (nested_adj hh he hf).2 ⟨rfl, by cases b <;> simp⟩, fun g hg => ?_⟩
  obtain ⟨a', b', hg'⟩ := vertex_iv g
  obtain ⟨rfl, hbb⟩ := (nested_adj hh he hg').1 hg
  have h1 : b' = !b := by cases b <;> cases b' <;> simp_all
  subst h1
  exact Subtype.ext (iv_unique hg' hf)

theorem matchingNumber_spec {W : Type} [Finite W] (J : SimpleGraph W) : ∃ M : J.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = matchingNumber J := by
  have : Finite (Sym2 W) := Quot.finite _
  exact Nat.sSup_mem (s := {m : ℕ | ∃ M : J.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = m}) ⟨_, ⊥, fun v hv => by simp at hv, rfl⟩
    ⟨Nat.card (Sym2 W), by rintro _ ⟨M, -, rfl⟩; exact Set.ncard_le_card _⟩

/-- A graph with a large enough matching contains the crossing graph of the nested instance. -/
theorem nested_contained {W : Type} [Finite W] (J : SimpleGraph W) (hJ : 6 ^ h ≤ 5 * matchingNumber J + 1) :
    (nested h hh).crossingGraph.IsContained J := by
  classical
  have : Finite (Sym2 W) := Quot.finite _
  obtain ⟨M, hM, hcard⟩ := matchingNumber_spec J
  have : Fintype M.edgeSet := Fintype.ofFinite _
  have h1 : Fintype.card (Node h) ≤ Fintype.card M.edgeSet := by
    rw [← Nat.card_eq_fintype_card (α := M.edgeSet)]
    have h2 : Nat.card M.edgeSet = matchingNumber J := hcard
    have := node_card h
    omega
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le h1
  have h2 : ∀ e : M.edgeSet, ∃ p : Bool → W, M.Adj (p false) (p true) ∧ (e : Sym2 W) = s(p false, p true) := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y => exact ⟨fun b => if b then y else x, he, rfl⟩
  choose p hp hpe using h2
  choose a b hab using fun e : IvVertex (h := h) => vertex_iv e
  have hpb : ∀ e c c', c ≠ c' → M.Adj (p e c) (p e c') := fun e c c' hc => by
    cases c <;> cases c' <;> simp only [ne_eq, not_true_eq_false] at hc
    · exact hp e
    · exact (hp e).symm
  have hpinj : ∀ e e' c c', p e c = p e' c' → e = e' ∧ c = c' := by
    intro e e' c c' h3
    have h4 : M.Adj (p e c) (p e (!c)) := hpb e _ _ (by cases c <;> simp)
    have h5 : M.Adj (p e' c') (p e' (!c')) := hpb e' _ _ (by cases c' <;> simp)
    have h6 : p e (!c) = p e' (!c') := hM.eq_of_adj_left h4 (h3 ▸ h5)
    have hs : ∀ (e : M.edgeSet) c, (e : Sym2 W) = s(p e c, p e (!c)) := fun e c => by
      cases c
      · exact hpe e
      · exact (hpe e).trans Sym2.eq_swap
    obtain rfl : e = e' := Subtype.ext (by rw [hs e c, hs e' c', h3, h6])
    refine ⟨rfl, ?_⟩
    by_contra hc
    exact (hpb e c c' hc).ne h3
  let F : IvVertex (h := h) → W := fun e => p (g (a e)) (b e)
  refine ⟨⟨⟨F, ?_⟩, ?_⟩⟩
  · intro e f hef
    obtain ⟨h3, h4⟩ := (nested_adj hh (hab e) (hab f)).1 hef
    change J.Adj (p (g (a e)) (b e)) (p (g (a f)) (b f))
    rw [← h3]
    exact (hpb _ _ _ h4).adj_sub
  · intro e f hef
    obtain ⟨h3, h4⟩ := hpinj _ _ _ _ hef
    have h5 := hab f
    rw [← g.injective h3, ← h4] at h5
    exact Subtype.ext (iv_unique (hab e) h5)

end SpanningTreesIsometricSubgraphsNetwork
