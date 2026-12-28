/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import SpanningTreesIsometricSubgraphsNetwork.Instances
public import SpanningTreesIsometricSubgraphsNetwork.AddressWords

/-!
# The nested words

The instances `𝒲_h` of Section 9.2 of the written proof, for `h ≥ 1`, with `n = 6^h` unknowns. A node of level `t + 1` consists of the atoms
between `6^t * (6 k)` and `6^t * (6 k + 6)`, and it protects the two intervals from `6^t * (6 k)` to `6^t * (6 k + 4)` and from
`6^t * (6 k + 2)` to `6^t * (6 k + 6)`. The nodes are addressed by words of letters `(c, i)`, where `c` is one of the three pairs of
children and `i` one of the two children of the pair; the first letter of a word is the innermost one. The file proves that the protected
set is a forest and that the number `U` is at most `2` (Lemma 9.5).
-/

@[expose] public section

noncomputable section

namespace SpanningTreesIsometricSubgraphsNetwork

/-- A choice of one of the six children. -/
abbrev Child : Type := Fin 3 × Bool

/-- The letter with a given number below six. -/
def dg (m : ℕ) : Child := (Fin.ofNat 3 (m / 2), m % 2 == 1)

/-- The number of a letter. -/
def dn (a : Child) : ℕ := 2 * a.1 + a.2.toNat

theorem dn_lt (a : Child) : dn a < 6 := by revert a; decide

theorem dn_dg {m : ℕ} (hm : m < 6) : dn (dg m) = m := by interval_cases m <;> rfl

theorem dg_dn (a : Child) : dg (dn a) = a := by revert a; decide

/-- The word of length `L` that represents `k` modulo `6^L` in base six, with the least significant digit first. -/
def wo : ℕ → ℕ → List Child
  | 0, _ => []
  | L + 1, k => dg (k % 6) :: wo L (k / 6)

/-- The number of a word. -/
def val : List Child → ℕ
  | [] => 0
  | a :: w => dn a + 6 * val w

theorem wo_child {L k m : ℕ} (hm : m < 6) : wo (L + 1) (6 * k + m) = dg m :: wo L k := by
  rw [wo, show (6 * k + m) % 6 = m by omega, show (6 * k + m) / 6 = k by omega]

theorem wo_length : ∀ L k, (wo L k).length = L
  | 0, _ => rfl
  | L + 1, k => by rw [wo, List.length_cons, wo_length]

theorem val_lt : ∀ w : List Child, val w < 6 ^ w.length
  | [] => by simp [val]
  | a :: w => by have := val_lt w; have := dn_lt a; rw [val, List.length_cons, pow_succ]; omega

theorem val_wo : ∀ (L : ℕ) {k : ℕ}, k < 6 ^ L → val (wo L k) = k
  | 0, k, h => by simp at h; simp [wo, val, h]
  | L + 1, k, h => by
    rw [pow_succ] at h
    rw [wo, val, val_wo L (by omega), dn_dg (by omega)]; omega

theorem wo_val : ∀ w : List Child, wo w.length (val w) = w
  | [] => rfl
  | a :: w => by
    rw [val, List.length_cons, add_comm (dn a), wo_child (dn_lt a), wo_val w, dg_dn]

theorem dg_vals : dg 0 = (0, false) ∧ dg 1 = (0, true) ∧ dg 2 = (1, false) ∧ dg 3 = (1, true) ∧ dg 4 = (2, false) ∧ dg 5 = (2, true) := by
  decide

theorem sum_child (f : Child → ℝ) : ∑ a, f a = f (dg 0) + f (dg 1) + f (dg 2) + f (dg 3) + f (dg 4) + f (dg 5) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := dg_vals
  rw [h0, h1, h2, h3, h4, h5]; ring

/-- The potential with given differences along the words of length `h`. -/
def Φ (h : ℕ) (v : List Child → ℝ) (j : ℕ) : ℝ := ∑ r ∈ Finset.range j, v (wo h r)

/-- The sum over a node, as a difference of the potential. -/
theorem node_sum (h : ℕ) (φ : ℕ → ℝ) (v : List Child → ℝ) (hv : ∀ r < 6 ^ h, φ (r + 1) - φ r = v (wo h r)) :
    ∀ (t L k : ℕ), L + t = h → k < 6 ^ L → φ (6 ^ t * (k + 1)) - φ (6 ^ t * k) = ws v t (wo L k)
  | 0, L, k, hL, hk => by
    obtain rfl : L = h := by omega
    simp only [pow_zero, one_mul]; exact hv k hk
  | t + 1, L, k, hL, hk => by
    have h1 : ∀ m < 6, φ (6 ^ t * (6 * k + m + 1)) - φ (6 ^ t * (6 * k + m)) = ws v t (dg m :: wo L k) := fun m hm => by
      rw [← wo_child hm]
      exact node_sum h φ v hv t (L + 1) (6 * k + m) (by omega) (by rw [pow_succ]; omega)
    have e1 : 6 ^ (t + 1) * (k + 1) = 6 ^ t * (6 * k + 5 + 1) := by ring
    have e2 : 6 ^ (t + 1) * k = 6 ^ t * (6 * k + 0) := by ring
    rw [e1, e2, ws, sum_child, ← h1 0 (by norm_num), ← h1 1 (by norm_num), ← h1 2 (by norm_num), ← h1 3 (by norm_num), ← h1 4 (by norm_num), ← h1 5 (by norm_num)]
    simp only [add_assoc]; norm_num

/-- The first interval of a node. -/
def IsFirst (t k a b : ℕ) : Prop := a = 6 ^ t * (6 * k) ∧ b = 6 ^ t * (6 * k + 4)

/-- The second interval of a node. -/
def IsSecond (t k a b : ℕ) : Prop := a = 6 ^ t * (6 * k + 2) ∧ b = 6 ^ t * (6 * k + 6)

open Classical in
/-- The protected intervals of the nested words. -/
def nestedB (h : ℕ) : Finset (Fin (6 ^ h + 1) × Fin (6 ^ h + 1)) := Finset.univ.filter fun e =>
  e = (0, Fin.last (6 ^ h)) ∨ ∃ t k, t < h ∧ k < 6 ^ (h - 1 - t) ∧ (IsFirst t k e.1 e.2 ∨ IsSecond t k e.1 e.2)

theorem mem_nestedB {h : ℕ} {e : Fin (6 ^ h + 1) × Fin (6 ^ h + 1)} : e ∈ nestedB h ↔ e = (0, Fin.last (6 ^ h)) ∨
    ∃ t k, t < h ∧ k < 6 ^ (h - 1 - t) ∧ (IsFirst t k e.1 e.2 ∨ IsSecond t k e.1 e.2) := by simp [nestedB]

theorem node_le {h t k : ℕ} (ht : t < h) (hk : k < 6 ^ (h - 1 - t)) : 6 ^ t * (6 * k + 6) ≤ 6 ^ h := by
  obtain ⟨s, rfl⟩ : ∃ s, h = t + (s + 1) := ⟨h - 1 - t, by omega⟩
  rw [show t + (s + 1) - 1 - t = s by omega] at hk
  rw [pow_add, pow_succ]
  exact Nat.mul_le_mul_left _ (by omega)

theorem nestedB_lt {h : ℕ} {e : Fin (6 ^ h + 1) × Fin (6 ^ h + 1)} (he : e ∈ nestedB h) : e.1 < e.2 := by
  rcases mem_nestedB.1 he with rfl | ⟨t, k, -, -, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · exact Fin.lt_def.2 (by simp)
  · rw [Fin.lt_def, h1, h2]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  · rw [Fin.lt_def, h1, h2]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)

section Totals

variable (h : ℕ) (ξ : ℕ → ℕ → ℝ)

/-- The totals of the nodes in the proof of Lemma 9.5: each child gets half of the total of its pair. -/
def total : List Child → ℝ
  | [] => ξ 0 (6 ^ h)
  | a :: w =>
    let t := h - 1 - w.length
    let d := ξ (6 ^ t * (6 * val w)) (6 ^ t * (6 * val w + 4))
    let e := ξ (6 ^ t * (6 * val w + 2)) (6 ^ t * (6 * val w + 6))
    (if a.1 = 0 then total w - e else if a.1 = 1 then d + e - total w else total w - d) / 2

theorem ws_total : ∀ t w, ws (total h ξ) t w = total h ξ w
  | 0, _ => rfl
  | t + 1, w => by
    rw [ws]
    simp only [ws_total t]
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := dg_vals
    rw [sum_child, h0, h1, h2, h3, h4, h5]
    simp only [total, ite_true, one_ne_zero, ite_false, Fin.reduceEq]
    ring

/-- The potential whose differences along the protected intervals are prescribed. -/
def nestedPot : ℕ → ℝ := Φ h (total h ξ)

theorem nestedPot_step (r : ℕ) : nestedPot h ξ (r + 1) - nestedPot h ξ r = total h ξ (wo h r) := by
  rw [nestedPot, Φ, Φ, Finset.sum_range_succ, add_sub_cancel_left]

theorem nestedPot_node {t L k m : ℕ} (hL : L + 1 + t = h) (hk : k < 6 ^ L) (hm : m < 6) :
    nestedPot h ξ (6 ^ t * (6 * k + m + 1)) - nestedPot h ξ (6 ^ t * (6 * k + m)) = total h ξ (dg m :: wo L k) := by
  rw [node_sum h (nestedPot h ξ) (total h ξ) (fun r _ => nestedPot_step h ξ r) t (L + 1) (6 * k + m) hL (by rw [pow_succ]; omega), ws_total, wo_child hm]

theorem nestedPot_full : nestedPot h ξ (6 ^ h) - nestedPot h ξ 0 = ξ 0 (6 ^ h) := by
  have := node_sum h (nestedPot h ξ) (total h ξ) (fun r _ => nestedPot_step h ξ r) h 0 0 (by omega) (by simp)
  rw [ws_total, wo, total] at this
  simpa using this

theorem nestedPot_guarded {t k : ℕ} (ht : t < h) (hk : k < 6 ^ (h - 1 - t)) :
    nestedPot h ξ (6 ^ t * (6 * k + 4)) - nestedPot h ξ (6 ^ t * (6 * k)) = ξ (6 ^ t * (6 * k)) (6 ^ t * (6 * k + 4)) ∧
    nestedPot h ξ (6 ^ t * (6 * k + 6)) - nestedPot h ξ (6 ^ t * (6 * k + 2)) = ξ (6 ^ t * (6 * k + 2)) (6 ^ t * (6 * k + 6)) := by
  have hn : ∀ m < 6, _ := fun m hm => nestedPot_node h ξ (t := t) (L := h - 1 - t) (k := k) (m := m) (by omega) hk hm
  have e0 : h - 1 - (wo (h - 1 - t) k).length = t := by rw [wo_length]; omega
  have a0 := hn 0 (by norm_num)
  have a1 := hn 1 (by norm_num)
  have a2 := hn 2 (by norm_num)
  have a3 := hn 3 (by norm_num)
  have a4 := hn 4 (by norm_num)
  have a5 := hn 5 (by norm_num)
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := dg_vals
  rw [h0] at a0; rw [h1] at a1; rw [h2] at a2; rw [h3] at a3; rw [h4] at a4; rw [h5] at a5
  simp only [total, e0, val_wo _ hk, add_assoc, ite_true, one_ne_zero, ite_false, Fin.reduceEq, Nat.reduceAdd, add_zero] at a0 a1 a2 a3 a4 a5
  constructor <;> linarith

theorem total_bound (hξ0 : |ξ 0 (6 ^ h)| ≤ 1) (hξ : ∀ t k, t < h → k < 6 ^ (h - 1 - t) →
    |ξ (6 ^ t * (6 * k)) (6 ^ t * (6 * k + 4))| ≤ 1 ∧ |ξ (6 ^ t * (6 * k + 2)) (6 ^ t * (6 * k + 6))| ≤ 1) :
    ∀ w : List Child, w.length ≤ h → |total h ξ w| ≤ 2
  | [], _ => by rw [total]; linarith
  | a :: w, hw => by
    rw [List.length_cons] at hw
    have h1 := abs_le.1 (total_bound hξ0 hξ w (by omega))
    obtain ⟨h2, h3⟩ := hξ (h - 1 - w.length) (val w) (by omega) (by
      rw [show h - 1 - (h - 1 - w.length) = w.length by omega]; exact val_lt w)
    rw [abs_le] at h2 h3
    rw [total, abs_le]
    split_ifs <;> constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

end Totals

/-- A function on pairs of positions as a function on pairs of numbers. -/
def ext {h : ℕ} (ξ : Fin (6 ^ h + 1) × Fin (6 ^ h + 1) → ℝ) (a b : ℕ) : ℝ := ξ (Fin.ofNat _ a, Fin.ofNat _ b)

theorem ext_eq {h : ℕ} (ξ : Fin (6 ^ h + 1) × Fin (6 ^ h + 1) → ℝ) (e : Fin (6 ^ h + 1) × Fin (6 ^ h + 1)) : ext ξ e.1 e.2 = ξ e := by
  simp [ext]

theorem nested_solve {h : ℕ} (ξ : Fin (6 ^ h + 1) × Fin (6 ^ h + 1) → ℝ) (e) (he : e ∈ nestedB h) :
    nestedPot h (ext ξ) e.2 - nestedPot h (ext ξ) e.1 = ξ e := by
  rw [← ext_eq ξ e]
  rcases mem_nestedB.1 he with rfl | ⟨t, k, ht, hk, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · simpa using nestedPot_full h (ext ξ)
  · rw [h1, h2]; exact (nestedPot_guarded h (ext ξ) ht hk).1
  · rw [h1, h2]; exact (nestedPot_guarded h (ext ξ) ht hk).2

/-- The instance `𝒲_h`. -/
def nested (h : ℕ) (hh : 1 ≤ h) : RecoveryInstance :=
  mkInstance (6 ^ h) (le_trans (by norm_num) (Nat.pow_le_pow_right (n := 6) (by norm_num) hh)) (nestedB h) (fun _ he => nestedB_lt he)
    (mem_nestedB.2 (Or.inl rfl)) (acyclic_of_solve fun ξ => ⟨fun j => nestedPot h (ext ξ) j, fun e he => nested_solve ξ e he⟩)

/-- Lemma 9.5 (ii). -/
theorem nested_uprop {h : ℕ} (hh : 1 ≤ h) : UProp (nested h hh) 2 := by
  refine uprop_of_potential mk_unit ?_
  change ∀ ξ : Fin (6 ^ h + 1) × Fin (6 ^ h + 1) → ℝ, (∀ e ∈ nestedB h, |ξ e| ≤ 1) → ∃ φ : Fin (6 ^ h + 1) → ℝ,
    (∀ e ∈ nestedB h, φ e.2 - φ e.1 = ξ e) ∧ ∀ r : Fin (6 ^ h), |φ r.succ - φ r.castSucc| ≤ 2
  intro ξ hξ
  refine ⟨fun j => nestedPot h (ext ξ) j, fun e he => nested_solve ξ e he, fun r => ?_⟩
  simp only [Fin.val_succ, Fin.val_castSucc]
  rw [nestedPot_step]
  have key : ∀ a b : ℕ, (ha : a ≤ 6 ^ h) → (hb : b ≤ 6 ^ h) → (⟨a, by omega⟩, ⟨b, by omega⟩) ∈ nestedB h → |ext ξ a b| ≤ 1 := fun a b ha hb hab => by
    have h1 := hξ _ hab
    rwa [← ext_eq ξ] at h1
  refine total_bound h (ext ξ) ?_ (fun t k ht hk => ?_) _ (wo_length _ _).le
  · exact key 0 (6 ^ h) (Nat.zero_le _) le_rfl (mem_nestedB.2 (Or.inl rfl))
  · have h1 := node_le ht hk
    have h2 : ∀ m ≤ 6, 6 ^ t * (6 * k + m) ≤ 6 ^ h := fun m hm => (Nat.mul_le_mul_left _ (by omega)).trans h1
    exact ⟨key _ _ (h2 0 (by norm_num)) (h2 4 (by norm_num)) (mem_nestedB.2 (Or.inr ⟨t, k, ht, hk, Or.inl ⟨rfl, rfl⟩⟩)),
      key _ _ (h2 2 (by norm_num)) (h2 6 le_rfl) (mem_nestedB.2 (Or.inr ⟨t, k, ht, hk, Or.inr ⟨rfl, rfl⟩⟩))⟩

end SpanningTreesIsometricSubgraphsNetwork
