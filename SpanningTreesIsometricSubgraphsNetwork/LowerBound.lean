/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import SpanningTreesIsometricSubgraphsNetwork.Projections

/-!
# The averaging argument for recursive networks

The projection lower bounds for the diamonds (Lemma 7.4 of the written proof) and for the nested words (Lemma 9.7) have the same
combinatorial core, which is proved here once. Take the network of `m` parallel branches, each formed by two copies of the previous
network in series; the letters of an address are a branch in `M`, where `m` is the number of elements of `M`, and one of the two copies.
A *pair* of level `t` is one branch, that is, two consecutive copies of the network of level `t`. `Pr M t` is the set of the
edges of a pair, and `GoodP` says that inside each of the two copies the drops of a function along parallel branches agree at all
levels. `pair_lower` bounds the sum of the absolute values of the matrix of a projection from below, and `proj_lower` concludes for
the norm: if there is a projection of norm at most `c` onto a space `W` of vectors on the edges of `m ≥ 1` parallel pairs of level `t`
with unit lengths, then `m c ≥ (m - 1) t`. It assumes that every vector of `W` satisfies `GoodP` on each pair, and that `W` contains
every vector that vanishes outside one pair and on this pair satisfies `GoodP` and has sum zero.
-/

@[expose] public section

noncomputable section

namespace SpanningTreesIsometricSubgraphsNetwork

/-- The edges of a pair of level `t`. For `t = 0` these are the two edges of a path. An edge of a pair of level `t + 1` is given by
the copy that contains it, the branch of this copy, and an edge of the pair of level `t` that forms this branch. -/
def Pr (M : Type) : ℕ → Type
  | 0 => Bool
  | t + 1 => (Bool × M) × Pr M t

/-- There are finitely many edges in a pair. -/
instance instFintypePr (M : Type) [Fintype M] : ∀ t, Fintype (Pr M t)
  | 0 => inferInstanceAs (Fintype Bool)
  | t + 1 => @instFintypeProd (Bool × M) (Pr M t) _ (instFintypePr M t)

variable {M : Type} [Fintype M]

theorem pr_sum {t : ℕ} (f : Pr M (t + 1) → ℝ) : ∑ x, f x = ∑ a : Bool × M, ∑ p : Pr M t, f (a, p) :=
  @Fintype.sum_prod_type ℝ (Bool × M) (Pr M t) _ (instFintypePr M t) _ f

theorem pr_card (t : ℕ) : ∑ _p : Pr M t, (1 : ℝ) = 2 * (2 * (Fintype.card M : ℝ)) ^ t := by
  induction t with
  | zero =>
    have : ∑ _p : Pr M 0, (1 : ℝ) = ∑ _p : Bool, (1 : ℝ) := rfl
    rw [this]; simp
  | succ t ih =>
    rw [pr_sum]
    simp only [ih, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
    ring

/-- In each of the two copies of a pair the sums of `x` over the branches are equal, and the same holds inside the branches. -/
def GoodP : ∀ t, (Pr M t → ℝ) → Prop
  | 0, _ => True
  | t + 1, x => (∀ a : Bool × M, GoodP t fun p => x (a, p)) ∧ ∀ (k : Bool) (l l' : M), ∑ p : Pr M t, x ((k, l), p) = ∑ p : Pr M t, x ((k, l'), p)

theorem GoodP.sum {κ : Type} (s : Finset κ) : ∀ (t : ℕ) (x : κ → Pr M t → ℝ), (∀ i ∈ s, GoodP t (x i)) → GoodP t fun p => ∑ i ∈ s, x i p
  | 0, _, _ => trivial
  | t + 1, x, h => ⟨fun a => GoodP.sum s t (fun i p => x i (a, p)) fun i hi => (h i hi).1 a, fun k l l' => by
      rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := s)]
      exact Finset.sum_congr rfl fun i hi => (h i hi).2 k l l'⟩

theorem goodP_const : ∀ (t : ℕ) (c : ℝ), GoodP (M := M) t fun _ => c
  | 0, _ => trivial
  | t + 1, c => ⟨fun _ => goodP_const t c, fun _ _ _ => rfl⟩

theorem pair_lower [DecidableEq M] (hm : 1 ≤ Fintype.card M) : ∀ (t : ℕ) (A : Pr M t → Pr M t → ℝ), (∀ e, GoodP t fun f => A f e) →
    (∀ y, GoodP t y → ∑ e, y e = 0 → ∀ f, ∑ e, A f e * y e = y f) →
    2 * ((Fintype.card M : ℝ) - 1) * t * (2 * (Fintype.card M : ℝ)) ^ t ≤ Fintype.card M * ∑ f, ∑ e, |A f e| := by
  intro t
  have hm1 : (1 : ℝ) ≤ Fintype.card M := by exact_mod_cast hm
  induction t with
  | zero =>
    intro A _ _
    have h1 : 0 ≤ ∑ f, ∑ e, |A f e| := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    simpa using mul_nonneg (by linarith) h1
  | succ t ih =>
    intro A hR hF
    generalize hmdef : ((Fintype.card M : ℕ) : ℝ) = m at hm1 ih ⊢
    set K : ℝ := 2 * (2 * m) ^ t with hK
    have hK0 : 0 ≤ K := by positivity
    let T : Bool × M → Bool × M → ℝ := fun a b => ∑ p : Pr M t, ∑ q : Pr M t, |A (a, p) (b, q)|
    let B : Bool × M → Bool × M → ℝ := fun a b => ∑ p : Pr M t, ∑ q : Pr M t, A (a, p) (b, q)
    have hBT : ∀ a b, |B a b| ≤ T a b := fun a b =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => Finset.abs_sum_le_sum_abs _ _)
    have hS : ∑ f, ∑ e, |A f e| = ∑ a, ∑ b, T a b := by
      rw [pr_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [T]
      rw [Finset.sum_comm (s := Finset.univ (α := Bool × M))]
      exact Finset.sum_congr rfl fun p _ => pr_sum _
    -- the sub-pairs
    have hdiag : ∀ a, 2 * (m - 1) * t * (2 * m) ^ t ≤ m * T a a := by
      intro a
      refine ih (fun p q => A (a, p) (a, q)) (fun q => (hR (a, q)).1 a) fun y hy hy0 p => ?_
      have h1 := hF (fun e => if e.1 = a then y e.2 else 0) ⟨fun b => ?_, fun k l l' => ?_⟩ ?_ (a, p)
      · rw [pr_sum, Finset.sum_eq_single a] at h1
        · simpa using h1
        · intro b _ hb; simp [hb]
        · simp
      · by_cases hb : b = a
        · simp only [hb, ite_true]; exact hy
        · simp only [hb, ite_false]; exact goodP_const t 0
      · have h2 : ∀ b : Bool × M, ∑ p : Pr M t, (if b = a then y p else 0) = 0 := fun b => by
          by_cases hb : b = a <;> simp [hb, hy0]
        exact (h2 (k, l)).trans (h2 (k, l')).symm
      · rw [pr_sum]
        refine Finset.sum_eq_zero fun b _ => ?_
        by_cases hb : b = a <;> simp [hb, hy0]
    -- the entries in one column do not depend on the branch
    have hcol : ∀ k l l' b, B (k, l) b = B (k, l') b := by
      intro k l l' b
      simp only [B]
      rw [Finset.sum_comm, Finset.sum_comm (f := fun p q => A ((k, l'), p) (b, q))]
      exact Finset.sum_congr rfl fun q _ => (hR (b, q)).2 k l l'
    -- the rows
    have hrow : ∀ a, K ≤ ∑ b, |B a b| := by
      intro a
      let σ : Bool → ℝ := fun k => if k then -1 else 1
      have hσ : ∀ k, |σ k| = 1 := fun k => by cases k <;> simp [σ]
      have h1 : ∀ p : Pr M t, ∑ b : Bool × M, ∑ q : Pr M t, A (a, p) (b, q) * σ b.1 = σ a.1 := by
        intro p
        have h2 := hF (fun e => σ e.1.1) ⟨fun b => goodP_const t (σ b.1), fun k l l' => rfl⟩ ?_ (a, p)
        · rw [pr_sum] at h2; exact h2
        · rw [pr_sum, Fintype.sum_prod_type]
          simp [σ]
      have h2 : ∑ b, B a b * σ b.1 = σ a.1 * K := by
        calc ∑ b, B a b * σ b.1 = ∑ p : Pr M t, ∑ b : Bool × M, ∑ q : Pr M t, A (a, p) (b, q) * σ b.1 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ => ?_
              simp only [B, Finset.sum_mul]
          _ = ∑ _p : Pr M t, σ a.1 * 1 := Finset.sum_congr rfl fun p _ => by rw [h1, mul_one]
          _ = _ := by rw [← Finset.mul_sum, pr_card, hmdef]
      calc K = |σ a.1 * K| := by rw [abs_mul, hσ, one_mul, abs_of_nonneg hK0]
        _ = |∑ b, B a b * σ b.1| := by rw [h2]
        _ ≤ ∑ b, |B a b * σ b.1| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ b, |B a b| := Finset.sum_congr rfl fun b _ => by rw [abs_mul, hσ, mul_one]
    obtain ⟨l₀⟩ : Nonempty M := Fintype.card_pos_iff.1 hm
    let G : ℝ := ∑ k, ∑ b, |B (k, l₀) b|
    have hG : 2 * K ≤ G := by
      have := Finset.sum_le_sum fun (k : Bool) (_ : k ∈ Finset.univ) => hrow (k, l₀)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat] at this
      exact this
    have hall : ∑ a, ∑ b, |B a b| = m * G := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun b _ => by rw [hcol k l l₀ b]]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hmdef]
    have hd : ∑ a, |B a a| ≤ G := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [Finset.sum_congr rfl fun l _ => by rw [hcol k l l₀ (k, l)], Fintype.sum_prod_type]
      exact Finset.single_le_sum (f := fun k' => ∑ l, |B (k, l₀) (k', l)|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ k)
    have htot : ∑ a, T a a + (m * G - ∑ a, |B a a|) ≤ ∑ a, ∑ b, T a b := by
      rw [← hall, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ (fun b => T a b) (Finset.mem_univ a)]
      have := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ.erase a) => hBT a b
      linarith
    have hdiag' : (2 * m) * (2 * (m - 1) * t * (2 * m) ^ t) ≤ m * ∑ a, T a a := by
      rw [Finset.mul_sum]
      refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hdiag a)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_bool]
      push_cast; rw [hmdef]
    rw [hS]
    have h3 : (m - 1) * (2 * K) ≤ (m - 1) * G := mul_le_mul_of_nonneg_left hG (by linarith)
    have h4 : m * ((m - 1) * (2 * K)) ≤ m * (m * G - ∑ a, |B a a|) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h5 := mul_le_mul_of_nonneg_left htot (show 0 ≤ m by linarith)
    calc 2 * (m - 1) * ((t + 1 : ℕ) : ℝ) * (2 * m) ^ (t + 1) = (2 * m) * (2 * (m - 1) * t * (2 * m) ^ t) + m * ((m - 1) * (2 * K)) := by
          rw [hK]; push_cast; ring
      _ ≤ m * ∑ a, T a a + m * (m * G - ∑ a, |B a a|) := add_le_add hdiag' h4
      _ ≤ _ := by linarith

/-- The norm of a projection for a network that consists of parallel pairs of level `t`, one for each element of `M`. -/
theorem proj_lower [DecidableEq M] (hm : 1 ≤ Fintype.card M) {t : ℕ} {W : Submodule ℝ (M × Pr M t → ℝ)} {c : ℝ}
    (hW1 : ∀ x ∈ W, ∀ l, GoodP t fun p => x (l, p))
    (hW2 : ∀ l y, GoodP t y → ∑ p, y p = 0 → (fun a : M × Pr M t => if a.1 = l then y a.2 else 0) ∈ W)
    (h : Proj W (fun _ => 1) c) : ((Fintype.card M : ℝ) - 1) * t ≤ Fintype.card M * c := by
  classical
  obtain ⟨P, hP⟩ := h
  obtain ⟨l⟩ : Nonempty M := Fintype.card_pos_iff.1 hm
  have hm1 : (1 : ℝ) ≤ Fintype.card M := by exact_mod_cast hm
  have h1 := pair_lower hm t (fun f e => P (Pi.single (l, e) 1) (l, f)) (fun e => hW1 _ (hP.maps _) l) fun y hy hy0 f => by
    have h2 := congrFun (hP.fix _ (hW2 l y hy hy0)) (l, f)
    rw [apply_eq_sum, Fintype.sum_prod_type, Finset.sum_eq_single l] at h2
    · simp only [ite_true] at h2
      rw [← h2]
      exact Finset.sum_congr rfl fun e _ => mul_comm _ _
    · intro b _ hb; simp [hb]
    · simp
  have h2 : ∑ f : Pr M t, ∑ e : Pr M t, |P (Pi.single (l, e) 1) (l, f)| ≤ c * (2 * (2 * (Fintype.card M : ℝ)) ^ t) := by
    rw [← pr_card, Finset.mul_sum]
    refine Finset.sum_le_sum fun f _ => ?_
    have h3 := row_sum (fun _ => one_pos) hP.bound (l, f)
    rw [Fintype.sum_prod_type] at h3
    refine le_trans ?_ h3
    have h4 := Finset.single_le_sum (f := fun l' => ∑ e : Pr M t, |P (Pi.single (l', e) 1) (l, f)| * 1)
      (fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) zero_le_one) (Finset.mem_univ l)
    simpa using h4
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith))
  have h4 : 0 < 2 * (2 * (Fintype.card M : ℝ)) ^ t := by positivity
  refine le_of_mul_le_mul_right ?_ h4
  linarith

end SpanningTreesIsometricSubgraphsNetwork
