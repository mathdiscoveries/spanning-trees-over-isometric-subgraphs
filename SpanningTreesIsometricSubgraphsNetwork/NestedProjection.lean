/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import SpanningTreesIsometricSubgraphsNetwork.NestedWords
public import SpanningTreesIsometricSubgraphsNetwork.LowerBound

/-!
# Projections for the nested words

Lemma 9.7 of the written proof. After a change of signs the gradient space of the instance `𝒲_h` becomes the space of functions on the edges of
the network with three parallel branches at each level that have equal sums along parallel branches and total sum zero. So the
averaging argument of `pair_lower`, which also covers the diamonds, applies with three branches.
-/

@[expose] public section

noncomputable section

namespace SpanningTreesIsometricSubgraphsNetwork

/-- The sum over the pair `c` of children of the node `w`. -/
def pairSum (v : List Child → ℝ) (t : ℕ) (w : List Child) (c : Fin 3) : ℝ := ws v t ((c, false) :: w) + ws v t ((c, true) :: w)

/-- The homogeneous conditions of all intervals of the nodes inside the node `w` of level `t`. -/
def Cn (v : List Child → ℝ) : ℕ → List Child → Prop
  | 0, _ => True
  | t + 1, w => (∀ a, Cn v t (a :: w)) ∧ pairSum v t w 0 + pairSum v t w 1 = 0 ∧ pairSum v t w 1 + pairSum v t w 2 = 0

/-- The sign of a word: the middle pair is traversed in the opposite direction. -/
def sg : List Child → ℝ
  | [] => 1
  | a :: w => (if a.1 = 1 then -1 else 1) * sg w

theorem sg_abs : ∀ w, |sg w| = 1
  | [] => abs_one
  | a :: w => by rw [sg, abs_mul, sg_abs w, mul_one]; split_ifs <;> simp

theorem sg_sq (w : List Child) : sg w * sg w = 1 := by
  rw [← abs_mul_abs_self, sg_abs, one_mul]

/-- The change of signs. -/
def tw (v : List Child → ℝ) (w : List Child) : ℝ := sg w * v w

theorem ws_pairs (v : List Child → ℝ) (t : ℕ) (w : List Child) : ws v (t + 1) w = pairSum v t w 0 + pairSum v t w 1 + pairSum v t w 2 := by
  rw [ws_succ, Fin.sum_univ_three]; rfl

theorem cn_iff (v : List Child → ℝ) : ∀ t w, (Cn v t w ↔ Bl (tw v) t w) ∧ (Cn v t w → ws (tw v) t w = sg w * 3 ^ t * ws v t w)
  | 0, w => ⟨Iff.rfl, fun _ => by simp [ws, tw]⟩
  | t + 1, w => by
    have hp : (∀ a, Cn v t (a :: w)) → ∀ c, pairSum (tw v) t w c = (if c = 1 then -1 else 1) * (sg w * 3 ^ t) * pairSum v t w c := fun h c => by
      rw [pairSum, pairSum, (cn_iff v t _).2 (h _), (cn_iff v t _).2 (h _)]
      simp only [sg]; ring
    have h0 : sg w * 3 ^ t ≠ 0 := mul_ne_zero (fun h => by have := sg_sq w; rw [h] at this; simp at this) (by positivity)
    have e0 : ((0 : Fin 3) = 1) = False := by simp
    have e2 : ((2 : Fin 3) = 1) = False := by simp
    refine ⟨⟨fun ⟨h1, h2, h3⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩, fun ⟨h1, h2, h3⟩ => ?_⟩
    · refine ⟨fun a => (cn_iff v t _).1.1 (h1 a), ?_⟩
      have key : ∀ c, pairSum (tw v) t w c = sg w * 3 ^ t * pairSum v t w 0 := fun c => by
        rw [hp h1 c]
        fin_cases c
        · simp
        · simp only [Fin.mk_one, ite_true]; linear_combination (-(sg w * 3 ^ t)) * h2
        · simp only [Fin.reduceFinMk, e2, ite_false]; linear_combination (sg w * 3 ^ t) * (h3 - h2)
      exact fun l l' => (key l).trans (key l').symm
    · have h1' : ∀ a, Cn v t (a :: w) := fun a => (cn_iff v t _).1.2 (h1 a)
      have k1 : pairSum (tw v) t w 0 = pairSum (tw v) t w 1 := h2 0 1
      have k2 : pairSum (tw v) t w 1 = pairSum (tw v) t w 2 := h2 1 2
      rw [hp h1', hp h1'] at k1 k2
      simp only [e0, e2, ite_true, ite_false] at k1 k2
      exact ⟨h1', mul_left_cancel₀ h0 (by linear_combination k1), mul_left_cancel₀ h0 (by linear_combination -k2)⟩
    · rw [ws_pairs, ws_pairs, hp h1, hp h1, hp h1]
      simp only [e0, e2, ite_true, ite_false]
      rw [pow_succ]
      linear_combination (sg w * 3 ^ t) * (-2 * h2 - 2 * h3)

/-- The conditions node by node. -/
theorem cn_local (v : List Child → ℝ) (h : ℕ) (hloc : ∀ t k, t < h → k < 6 ^ (h - 1 - t) →
    pairSum v t (wo (h - 1 - t) k) 0 + pairSum v t (wo (h - 1 - t) k) 1 = 0 ∧ pairSum v t (wo (h - 1 - t) k) 1 + pairSum v t (wo (h - 1 - t) k) 2 = 0) :
    ∀ t w, w.length + t = h → Cn v t w
  | 0, _, _ => trivial
  | t + 1, w, hw => by
    refine ⟨fun a => cn_local v h hloc t (a :: w) (by rw [List.length_cons]; omega), ?_⟩
    have h1 : h - 1 - t = w.length := by omega
    have h2 := hloc t (val w) (by omega) (by rw [h1]; exact val_lt w)
    rwa [h1, wo_val] at h2

theorem local_cn (v : List Child → ℝ) (h : ℕ) (hc : Cn v h []) : ∀ (w : List Child) (t : ℕ), w.length + t = h → Cn v t w
  | [], t, ht => by
    simp only [List.length_nil, zero_add] at ht; rw [ht]; exact hc
  | a :: w, t, ht => (local_cn v h hc w (t + 1) (by rw [List.length_cons] at ht; omega)).1 a

/-- The potential has equal values at the two ends of each protected interval if and only if the word function of its successive
differences satisfies `Cn v h []` and has total sum zero. -/
theorem potential_iff {h : ℕ} {φ : ℕ → ℝ} {v : List Child → ℝ} (hv : ∀ r < 6 ^ h, φ (r + 1) - φ r = v (wo h r)) :
    (∀ e ∈ nestedB h, φ e.2 - φ e.1 = 0) ↔ Cn v h [] ∧ ws v h [] = 0 := by
  have hfull : φ (6 ^ h) - φ 0 = ws v h [] := by
    have := node_sum h φ v hv h 0 0 (by omega) (by simp)
    rw [wo] at this
    simpa using this
  have hnode : ∀ t k, t < h → k < 6 ^ (h - 1 - t) →
      φ (6 ^ t * (6 * k + 4)) - φ (6 ^ t * (6 * k)) = pairSum v t (wo (h - 1 - t) k) 0 + pairSum v t (wo (h - 1 - t) k) 1 ∧
      φ (6 ^ t * (6 * k + 6)) - φ (6 ^ t * (6 * k + 2)) = pairSum v t (wo (h - 1 - t) k) 1 + pairSum v t (wo (h - 1 - t) k) 2 := by
    intro t k ht hk
    have hn : ∀ m < 6, φ (6 ^ t * (6 * k + m + 1)) - φ (6 ^ t * (6 * k + m)) = ws v t (dg m :: wo (h - 1 - t) k) := fun m hm => by
      rw [← wo_child hm]
      exact node_sum h φ v hv t (h - 1 - t + 1) (6 * k + m) (by omega) (by rw [pow_succ]; omega)
    have a0 := hn 0 (by norm_num)
    have a1 := hn 1 (by norm_num)
    have a2 := hn 2 (by norm_num)
    have a3 := hn 3 (by norm_num)
    have a4 := hn 4 (by norm_num)
    have a5 := hn 5 (by norm_num)
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := dg_vals
    rw [h0] at a0; rw [h1] at a1; rw [h2] at a2; rw [h3] at a3; rw [h4] at a4; rw [h5] at a5
    simp only [add_assoc, Nat.reduceAdd, add_zero] at a0 a1 a2 a3 a4 a5
    simp only [pairSum]
    constructor <;> linarith
  constructor
  · intro H
    have key : ∀ a b : ℕ, (ha : a ≤ 6 ^ h) → (hb : b ≤ 6 ^ h) → ((⟨a, by omega⟩, ⟨b, by omega⟩) : Fin (6 ^ h + 1) × Fin (6 ^ h + 1)) ∈ nestedB h → φ b - φ a = 0 :=
      fun a b ha hb hab => H _ hab
    refine ⟨cn_local v h (fun t k ht hk => ?_) h [] (by simp), ?_⟩
    · have h1 := node_le ht hk
      have h2 : ∀ m ≤ 6, 6 ^ t * (6 * k + m) ≤ 6 ^ h := fun m hm => (Nat.mul_le_mul_left _ (by omega)).trans h1
      rw [← (hnode t k ht hk).1, ← (hnode t k ht hk).2]
      exact ⟨key _ _ (h2 0 (by norm_num)) (h2 4 (by norm_num)) (mem_nestedB.2 (Or.inr ⟨t, k, ht, hk, Or.inl ⟨rfl, rfl⟩⟩)),
        key _ _ (h2 2 (by norm_num)) (h2 6 le_rfl) (mem_nestedB.2 (Or.inr ⟨t, k, ht, hk, Or.inr ⟨rfl, rfl⟩⟩))⟩
    · rw [← hfull]; exact key 0 (6 ^ h) (Nat.zero_le _) le_rfl (mem_nestedB.2 (Or.inl rfl))
  · rintro ⟨hc, h0⟩ e he
    rcases mem_nestedB.1 he with rfl | ⟨t, k, ht, hk, h3⟩
    · simpa [hfull] using h0
    · have h1 := (local_cn v h hc (wo (h - 1 - t) k) (t + 1) (by rw [wo_length]; omega)).2
      rcases h3 with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rw [h2, h3]
      · rw [(hnode t k ht hk).1]; exact h1.1
      · rw [(hnode t k ht hk).2]; exact h1.2

/-- A vector as a function on words. -/
def onw {h : ℕ} (x : Fin (6 ^ h) → ℝ) (w : List Child) : ℝ := if hw : val w < 6 ^ h then x ⟨val w, hw⟩ else 0

theorem onw_wo {h : ℕ} (x : Fin (6 ^ h) → ℝ) (r : Fin (6 ^ h)) : onw x (wo h r) = x r := by
  simp only [onw, val_wo h r.2, r.2, dite_true]

/-- The gradient space of `𝒲_h`. -/
def nestedW (h : ℕ) (hh : 1 ≤ h) : Submodule ℝ (Fin (6 ^ h) → ℝ) := atomGrad (nested h hh)

theorem nested_grad {h : ℕ} (hh : 1 ≤ h) (x : Fin (6 ^ h) → ℝ) : x ∈ nestedW h hh ↔ Cn (onw x) h [] ∧ ws (onw x) h [] = 0 := by
  let φ : ℕ → ℝ := fun j => pot x (Fin.ofNat _ j)
  have hφ : ∀ j : Fin (6 ^ h + 1), φ j = pot x j := fun j => by simp [φ]
  have hv : ∀ r < 6 ^ h, φ (r + 1) - φ r = onw x (wo h r) := fun r hr => by
    have h1 := pot_step x ⟨r, hr⟩
    rw [← hφ, ← hφ] at h1
    rw [onw_wo x ⟨r, hr⟩, ← h1]; rfl
  rw [← potential_iff hv]
  refine (mem_atomGrad (I := nested h hh) (v := x)).trans ?_
  change (∀ e ∈ nestedB h, intervalSum x e = 0) ↔ _
  refine forall₂_congr fun e he => ?_
  rw [intervalSum_eq x (nestedB_lt he).le, hφ, hφ]

/-- Lemma 9.7. -/
theorem nested_proj_lower {h : ℕ} (hh : 1 ≤ h) {c : ℝ} (hP : Proj (atomGrad (nested h hh)) (fun _ => 1) c) : 2 * ((h : ℝ) - 1) / 3 ≤ c := by
  classical
  obtain ⟨t, rfl⟩ : ∃ t, h = t + 1 := ⟨h - 1, by omega⟩
  have hP' : Proj (nestedW (t + 1) hh) (fun _ => 1) c := hP
  have hc : 0 ≤ c := by
    obtain ⟨P, hP⟩ := hP'
    have := (abs_nonneg _).trans (hP.bound 0 (fun e => by simp) ⟨0, by positivity⟩)
    simpa using this
  have hlen : ∀ (p : Pr (Fin 3) t) l, (wd t p l).length = t + 1 := fun p l => wd_length t p l
  have hval : ∀ (a : Fin 3 × Pr (Fin 3) t), val (wd t a.2 a.1) < 6 ^ (t + 1) := fun a => (hlen a.2 a.1) ▸ val_lt _
  have hsurj : ∀ r : Fin (6 ^ (t + 1)), ∃ a : Fin 3 × Pr (Fin 3) t, wd t a.2 a.1 = wo (t + 1) r := fun r => by
    obtain ⟨p, l, h⟩ := wd_surj t (wo (t + 1) r) (wo_length _ _); exact ⟨(l, p), h⟩
  choose a ha using hsurj
  let A : (Fin (6 ^ (t + 1)) → ℝ) →ₗ[ℝ] (Fin 3 × Pr (Fin 3) t → ℝ) := LinearMap.pi fun b => sg (wd t b.2 b.1) • LinearMap.proj ⟨_, hval b⟩
  let B : (Fin 3 × Pr (Fin 3) t → ℝ) →ₗ[ℝ] (Fin (6 ^ (t + 1)) → ℝ) := LinearMap.pi fun r => sg (wo (t + 1) r) • LinearMap.proj (a r)
  have hA : ∀ x b, A x b = sg (wd t b.2 b.1) * x ⟨_, hval b⟩ := fun x b => rfl
  have hB : ∀ y r, B y r = sg (wo (t + 1) r) * y (a r) := fun y r => rfl
  have hwo : ∀ b : Fin 3 × Pr (Fin 3) t, wo (t + 1) (val (wd t b.2 b.1)) = wd t b.2 b.1 := fun b => by
    conv_lhs => rw [← hlen b.2 b.1]
    exact wo_val _
  have hab : ∀ b, a ⟨_, hval b⟩ = b := fun b => by
    have h1 := ha ⟨_, hval b⟩
    dsimp only at h1
    rw [hwo b] at h1
    obtain ⟨h2, h3⟩ := wd_inj t _ _ _ _ h1
    exact Prod.ext h2 h3
  have hBA : ∀ x, B (A x) = x := fun x => funext fun r => by
    rw [hB, hA]
    have h1 : (⟨_, hval (a r)⟩ : Fin (6 ^ (t + 1))) = r := Fin.ext (by dsimp only; rw [ha, val_wo _ r.2])
    rw [h1, ha, ← mul_assoc, sg_sq, one_mul]
  have hAB : ∀ y, A (B y) = y := fun y => funext fun b => by
    rw [hA, hB, hab]
    dsimp only
    rw [hwo b, ← mul_assoc, sg_sq, one_mul]
  let W : Submodule ℝ (Fin (6 ^ (t + 1)) → ℝ) := nestedW (t + 1) hh
  have hP2 : Proj (W.comap B) (fun _ => 1) c := by
    have h1 := Proj.transfer (W := W) (W' := W.comap B) (ℓ' := fun _ => 1) hP' A B (fun x hx => by rw [Submodule.mem_comap, hBA]; exact hx) (fun y hy => hy)
      (fun y _ => hAB y) (a := 1) (b := 1) hc zero_le_one (fun x hx b => ?_) fun y hy r => ?_
    · simpa using h1
    · rw [hA, abs_mul, sg_abs, one_mul, mul_one]; exact hx _
    · rw [hB, abs_mul, sg_abs, one_mul, mul_one]; exact hy _
  have h2 := proj_lower (t := t) (by simp) ?_ ?_ hP2
  · rw [Fintype.card_fin] at h2
    push_cast at h2 ⊢
    linarith
  · intro y hy l
    obtain ⟨h1, -⟩ := (nested_grad hh _).1 (Submodule.mem_comap.1 hy)
    have h3 := ((cn_iff _ (t + 1) []).1.1 h1).1
    have h4 := (good_iff (tw (onw (B y))) t l []).2 fun k => h3 (l, k)
    simp only [List.append_nil] at h4
    convert h4 using 2 with p
    have h5 : onw (B y) (wd t p l) = B y ⟨_, hval (l, p)⟩ := by simp only [onw, hval (l, p), dite_true]
    rw [tw, h5]
    exact (congrFun (hAB y) (l, p)).symm
  · intro l y hy hy0
    obtain ⟨X, hX1, hX2, hX, hX0⟩ := exists_bl t l y hy hy0
    let v : List Child → ℝ := tw X
    have hv : tw v = X := funext fun w => by simp only [v, tw]; rw [← mul_assoc, sg_sq, one_mul]
    have hc1 : Cn v (t + 1) [] := (cn_iff v (t + 1) []).1.2 (by rw [hv]; exact hX)
    have hc2 : ws v (t + 1) [] = 0 := by
      have := (cn_iff v (t + 1) []).2 hc1
      rw [hv, hX0, sg, one_mul] at this
      exact (mul_eq_zero.1 this.symm).resolve_left (by positivity)
    refine Submodule.mem_comap.2 ((nested_grad hh _).2 ?_)
    have h1 : ∀ r : Fin (6 ^ (t + 1)), B (fun a => if a.1 = l then y a.2 else 0) r = v (wo (t + 1) r) := fun r => by
      rw [hB]
      simp only [v, tw]
      congr 1
      rw [← ha r]
      by_cases hl : (a r).1 = l
      · rw [ite_eq_left hl, hl, hX1]
      · rw [ite_eq_right hl, hX2 _ _ hl]
    have h3 := potential_iff (h := t + 1) (φ := Φ (t + 1) v) (v := v) fun r _ => by rw [Φ, Φ, Finset.sum_range_succ, add_sub_cancel_left]
    have h4 := potential_iff (h := t + 1) (φ := Φ (t + 1) v) (v := onw (B fun a => if a.1 = l then y a.2 else 0)) fun r hr => by
      rw [Φ, Φ, Finset.sum_range_succ, add_sub_cancel_left, onw_wo _ ⟨r, hr⟩, h1]
    exact h4.1 (h3.2 ⟨hc1, hc2⟩)

end SpanningTreesIsometricSubgraphsNetwork
