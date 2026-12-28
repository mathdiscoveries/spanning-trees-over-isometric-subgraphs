/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import SpanningTreesIsometricSubgraphsNetwork.LowerBound

/-!
# Addresses in recursive networks

The edges of a recursive network with parallel branches indexed by `M`, each formed by two copies in series, are addressed by
words of letters `(l, i)`, where `l : M` is a branch and `i` says which of the two copies; the last letter of a word is the
outermost choice, as in the definition of the diamonds. `ws x t w` is the sum of `x` over the edges below the address `w`, `t` levels
deeper, and `Bl x t w` says that parallel branches have equal sums at all levels below `w`. `wd` identifies the edges of a pair
with words, and `good_iff` translates `GoodP` into `Bl`. The nested words of Section 9.2 of the written proof and the diamonds of
Section 7 use these addresses with three and with two branches.
-/

@[expose] public section

noncomputable section

namespace SpanningTreesIsometricSubgraphsNetwork

variable {M : Type}

/-- The word of an edge of the pair that forms the branch `l`. -/
def wd : ∀ t : ℕ, Pr M t → M → List (M × Bool)
  | 0, (i : Bool), l => [(l, i)]
  | t + 1, (((k, l'), p) : (Bool × M) × Pr M t), l => wd t p l' ++ [(l, k)]

theorem wd_length : ∀ (t : ℕ) (p : Pr M t) (l : M), (wd t p l).length = t + 1
  | 0, _, _ => rfl
  | t + 1, ((_, l'), p), _ => by simp only [wd, List.length_append, wd_length t p l', List.length_singleton]

theorem wd_surj : ∀ (t : ℕ) (w : List (M × Bool)), w.length = t + 1 → ∃ p l, wd t p l = w
  | 0, w, h => by
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 h
    exact ⟨(a.2 : Bool), a.1, rfl⟩
  | t + 1, w, h => by
    have hne : w ≠ [] := fun h' => by simp [h'] at h
    obtain ⟨p, l, hp⟩ := wd_surj t w.dropLast (by simp [h])
    refine ⟨(((w.getLast hne).2, l), p), (w.getLast hne).1, ?_⟩
    simp only [wd, hp]
    exact List.dropLast_append_getLast hne

theorem wd_inj : ∀ (t : ℕ) (p q : Pr M t) (l l' : M), wd t p l = wd t q l' → l = l' ∧ p = q
  | 0, p, q, l, l', h => by
    simp only [wd, List.cons.injEq, and_true] at h
    exact Prod.mk.inj h
  | t + 1, ((k, m), p), ((k', m'), q), l, l', h => by
    simp only [wd] at h
    obtain ⟨h1, h2⟩ := List.append_inj' h rfl
    simp only [List.cons.injEq, Prod.mk.injEq, and_true] at h2
    obtain ⟨rfl, rfl⟩ := wd_inj t p q m m' h1
    obtain ⟨rfl, rfl⟩ := h2
    exact ⟨rfl, rfl⟩

variable [Fintype M]

/-- The sum of `x` over the words that arise from `w` by adding `t` letters in front. -/
def ws (x : List (M × Bool) → ℝ) : ℕ → List (M × Bool) → ℝ
  | 0, w => x w
  | t + 1, w => ∑ a : M × Bool, ws x t (a :: w)

theorem ws_succ (x : List (M × Bool) → ℝ) (t : ℕ) (w : List (M × Bool)) :
    ws x (t + 1) w = ∑ l, (ws x t ((l, false) :: w) + ws x t ((l, true) :: w)) := by
  rw [ws, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun l _ => by rw [Fintype.sum_bool, add_comm]

/-- Parallel branches have equal sums at the address `w` and at all addresses below it, down to `t` levels. -/
def Bl (x : List (M × Bool) → ℝ) : ℕ → List (M × Bool) → Prop
  | 0, _ => True
  | t + 1, w => (∀ a, Bl x t (a :: w)) ∧ ∀ l l', ws x t ((l, false) :: w) + ws x t ((l, true) :: w) = ws x t ((l', false) :: w) + ws x t ((l', true) :: w)

theorem wd_sum (x : List (M × Bool) → ℝ) : ∀ (t : ℕ) (l : M) (w : List (M × Bool)),
    ∑ p : Pr M t, x (wd t p l ++ w) = ws x t ((l, false) :: w) + ws x t ((l, true) :: w)
  | 0, l, w => by
    have : ∑ p : Pr M 0, x (wd 0 p l ++ w) = ∑ i : Bool, x ((l, i) :: w) := rfl
    rw [this, Fintype.sum_bool, add_comm]; rfl
  | t + 1, l, w => by
    rw [pr_sum, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    have h : ∀ k : Bool, ∑ l' : M, ∑ p : Pr M t, x (wd (t + 1) ((k, l'), p) l ++ w) = ws x (t + 1) ((l, k) :: w) := fun k => by
      rw [ws_succ]
      refine Finset.sum_congr rfl fun l' _ => ?_
      rw [← wd_sum x t l' ((l, k) :: w)]
      exact Finset.sum_congr rfl fun p _ => by rw [wd, List.append_assoc]; rfl
    rw [h, h]

theorem good_iff (x : List (M × Bool) → ℝ) : ∀ (t : ℕ) (l : M) (w : List (M × Bool)),
    GoodP t (fun p => x (wd t p l ++ w)) ↔ ∀ k, Bl x t ((l, k) :: w)
  | 0, _, _ => ⟨fun _ _ => trivial, fun _ => trivial⟩
  | t + 1, l, w => by
    have h1 : ∀ (k : Bool) (l' : M) (p : Pr M t), wd (t + 1) ((k, l'), p) l ++ w = wd t p l' ++ (l, k) :: w := fun k l' p => by
      rw [wd, List.append_assoc]; rfl
    constructor
    · rintro ⟨h2, h3⟩ k
      refine ⟨fun a => ?_, fun l' l'' => ?_⟩
      · have h4 := h2 (k, a.1)
        simp only [h1] at h4
        exact (good_iff x t a.1 _).1 h4 a.2
      · have h4 := h3 k l' l''
        simp only [h1] at h4
        rwa [wd_sum, wd_sum] at h4
    · intro h
      refine ⟨fun a => ?_, fun k l' l'' => ?_⟩
      · obtain ⟨k, l'⟩ := a
        simp only [h1]
        exact (good_iff x t l' _).2 fun i => (h k).1 (l', i)
      · simp only [h1]
        rw [wd_sum, wd_sum]
        exact (h k).2 l' l''

theorem Bl.at {x : List (M × Bool) → ℝ} {H : ℕ} (h : Bl x H []) : ∀ (w : List (M × Bool)) (n : ℕ), w.length + n = H → Bl x n w
  | [], n, hn => by simp only [List.length_nil, zero_add] at hn; rwa [hn]
  | a :: w, n, hn => (Bl.at h w (n + 1) (by rw [List.length_cons] at hn; omega)).1 a

/-- A balanced function on one pair with sum zero, extended by zero, is balanced. -/
theorem exists_bl (t : ℕ) (l : M) (y : Pr M t → ℝ) (hy : GoodP t y) (hy0 : ∑ p, y p = 0) : ∃ x : List (M × Bool) → ℝ,
    (∀ p, x (wd t p l) = y p) ∧ (∀ p l', l' ≠ l → x (wd t p l') = 0) ∧ Bl x (t + 1) [] ∧ ws x (t + 1) [] = 0 := by
  classical
  let x : List (M × Bool) → ℝ := fun w => if h : ∃ p, wd t p l = w then y h.choose else 0
  have hx1 : ∀ p, x (wd t p l) = y p := fun p => by
    have h : ∃ q, wd t q l = wd t p l := ⟨p, rfl⟩
    simp only [x, h, dite_true]
    rw [(wd_inj t _ _ _ _ h.choose_spec).2]
  have hx2 : ∀ p l', l' ≠ l → x (wd t p l') = 0 := fun p l' hl => by
    have h : ¬ ∃ q, wd t q l = wd t p l' := fun ⟨q, hq⟩ => hl (wd_inj t _ _ _ _ hq).1.symm
    simp only [x, h, dite_false]
  have hs : ∀ l', ws x t [(l', false)] + ws x t [(l', true)] = 0 := fun l' => by
    rw [← wd_sum x t l' []]
    simp only [List.append_nil]
    by_cases hl : l' = l
    · subst hl; simp only [hx1]; exact hy0
    · exact Finset.sum_eq_zero fun p _ => hx2 p l' hl
  refine ⟨x, hx1, hx2, ⟨fun a => ?_, fun l' l'' => (hs l').trans (hs l'').symm⟩, ?_⟩
  · refine (good_iff x t a.1 []).1 ?_ a.2
    simp only [List.append_nil]
    by_cases hl : a.1 = l
    · rw [hl]; simp only [hx1]; exact hy
    · simp only [hx2 _ _ hl]; exact goodP_const t 0
  · rw [ws_succ]; exact Finset.sum_eq_zero fun l' _ => hs l'

end SpanningTreesIsometricSubgraphsNetwork
