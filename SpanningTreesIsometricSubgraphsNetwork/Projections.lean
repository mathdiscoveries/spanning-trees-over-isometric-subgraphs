/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import SpanningTreesIsometricSubgraphsNetwork.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Projections onto spaces of gradients

The linear algebra of Section 7. The edges form a finite type `ι`, and `t e` and `h e` are the tail and the head of the edge
`e`; loops and parallel edges are allowed. The space `grad t h` consists of the differences `p (h e) - p (t e)` of potentials.
`Proj W ℓ c` says that there is a linear projection onto `W` with norm at most `c` for the maximum norm with the weights `1/ℓ`.
Limits of approximate projections are projections (`proj_of_approx`), and projections are transferred by pairs of linear maps
(`Proj.transfer`).
-/

@[expose] public section

noncomputable section

namespace SpanningTreesIsometricSubgraphsNetwork

variable {ι κ V V' : Type}

/-- The gradients: the differences of a potential along the edges. -/
def grad (t h : ι → V) : Submodule ℝ (ι → ℝ) where
  carrier := {x | ∃ p : V → ℝ, ∀ e, x e = p (h e) - p (t e)}
  add_mem' := by
    rintro x y ⟨p, hp⟩ ⟨q, hq⟩
    exact ⟨p + q, fun e => by simp only [Pi.add_apply, hp, hq]; ring⟩
  zero_mem' := ⟨0, fun e => by simp⟩
  smul_mem' := by
    rintro c x ⟨p, hp⟩
    exact ⟨c • p, fun e => by simp only [Pi.smul_apply, hp, smul_eq_mul]; ring⟩

theorem mem_grad {t h : ι → V} {x : ι → ℝ} : x ∈ grad t h ↔ ∃ p : V → ℝ, ∀ e, x e = p (h e) - p (t e) := Iff.rfl

/-- The unit ball of the maximum norm with the weights `1/ℓ`. -/
def InBall (ℓ x : ι → ℝ) : Prop := ∀ e, |x e| ≤ ℓ e

/-- `P` is a projection onto `W` with norm at most `c`. -/
structure IsProj (W : Submodule ℝ (ι → ℝ)) (ℓ : ι → ℝ) (c : ℝ) (P : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) : Prop where
  maps : ∀ x, P x ∈ W
  fix : ∀ x ∈ W, P x = x
  bound : ∀ x, InBall ℓ x → ∀ e, |P x e| ≤ c * ℓ e

/-- There is a projection onto `W` with norm at most `c`. -/
def Proj (W : Submodule ℝ (ι → ℝ)) (ℓ : ι → ℝ) (c : ℝ) : Prop := ∃ P, IsProj W ℓ c P

variable {W : Submodule ℝ (ι → ℝ)} {ℓ : ι → ℝ} {c : ℝ}

/-- The bound for all vectors, by scaling. -/
theorem bound_scale {P : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)} {ℓ' : κ → ℝ} (h : ∀ x, InBall ℓ x → ∀ e, |P x e| ≤ c * ℓ' e) {x : ι → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hx : ∀ e, |x e| ≤ B * ℓ e) (e : κ) : |P x e| ≤ c * B * ℓ' e := by
  rcases hB.eq_or_lt with rfl | hB
  · have : x = 0 := funext fun e => by simpa using hx e
    simp [this]
  · have h1 := h (B⁻¹ • x) (fun e => by
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hB)]
      calc B⁻¹ * |x e| ≤ B⁻¹ * (B * ℓ e) := mul_le_mul_of_nonneg_left (hx e) (inv_pos.2 hB).le
        _ = ℓ e := by field_simp) e
    rw [map_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hB)] at h1
    calc |P x e| = B * (B⁻¹ * |P x e|) := by field_simp
      _ ≤ B * (c * ℓ' e) := mul_le_mul_of_nonneg_left h1 hB.le
      _ = c * B * ℓ' e := by ring

theorem IsProj.scale {P : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)} (h : IsProj W ℓ c P) {x : ι → ℝ} {B : ℝ} (hB : 0 ≤ B) (hx : ∀ e, |x e| ≤ B * ℓ e) (e : ι) :
    |P x e| ≤ c * B * ℓ e := bound_scale h.bound hB hx e

theorem Proj.mono {c' : ℝ} (h : Proj W ℓ c) (hℓ : ∀ e, 0 < ℓ e) (hc : c ≤ c') : Proj W ℓ c' := by
  obtain ⟨P, hP⟩ := h
  exact ⟨P, hP.maps, hP.fix, fun x hx e => (hP.bound x hx e).trans (mul_le_mul_of_nonneg_right hc (hℓ e).le)⟩

/-- Projections are transferred by two linear maps that respect the subspaces. -/
theorem Proj.transfer {W' : Submodule ℝ (κ → ℝ)} {ℓ' : κ → ℝ} (h : Proj W ℓ c) (A : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) (B : (κ → ℝ) →ₗ[ℝ] (ι → ℝ))
    (hA : ∀ x ∈ W, A x ∈ W') (hB : ∀ y ∈ W', B y ∈ W) (hAB : ∀ y ∈ W', A (B y) = y) {a b : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b)
    (hAb : ∀ x, InBall ℓ x → ∀ k, |A x k| ≤ a * ℓ' k) (hBb : ∀ y, InBall ℓ' y → ∀ e, |B y e| ≤ b * ℓ e) : Proj W' ℓ' (a * (c * b)) := by
  obtain ⟨P, hP⟩ := h
  refine ⟨A ∘ₗ P ∘ₗ B, fun y => hA _ (hP.maps _), fun y hy => ?_, fun y hy k => ?_⟩
  · simp only [LinearMap.comp_apply]; rw [hP.fix _ (hB y hy), hAB y hy]
  · exact bound_scale hAb (mul_nonneg hc hb) (hP.scale hb (hBb y hy)) k

variable [Fintype ι]

theorem exists_scale (hℓ : ∀ e, 0 < ℓ e) (x : ι → ℝ) : ∃ s : ℝ, 0 < s ∧ InBall ℓ (s • x) := by
  classical
  let B : ℝ := 1 + ∑ e, |x e| / ℓ e
  have hB : 0 < B := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun e _ => div_nonneg (abs_nonneg _) (hℓ e).le)
  refine ⟨B⁻¹, inv_pos.2 hB, fun e => ?_⟩
  have h1 : |x e| / ℓ e ≤ B := by
    have := Finset.single_le_sum (f := fun e => |x e| / ℓ e) (fun e _ => div_nonneg (abs_nonneg _) (hℓ e).le) (Finset.mem_univ e)
    linarith
  rw [div_le_iff₀ (hℓ e)] at h1
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hB), inv_mul_le_iff₀ hB]
  exact h1

/-- A linear map is determined by its matrix. -/
theorem apply_eq_sum [DecidableEq ι] (P : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) (x : ι → ℝ) (e : κ) : P x e = ∑ f, x f * P (Pi.single f 1) e := by
  conv_lhs => rw [← Finset.univ_sum_single x]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun f _ => ?_
  have : (Pi.single f (x f) : ι → ℝ) = x f • Pi.single f 1 := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [this, map_smul, Pi.smul_apply, smul_eq_mul]

/-- The row sums of a bounded linear map. -/
theorem row_sum [DecidableEq ι] {P : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)} {ℓ' : κ → ℝ} (hℓ : ∀ e, 0 < ℓ e) (h : ∀ x, InBall ℓ x → ∀ e, |P x e| ≤ c * ℓ' e)
    (e : κ) : ∑ f, |P (Pi.single f 1) e| * ℓ f ≤ c * ℓ' e := by
  have h1 := h (fun f => if 0 ≤ P (Pi.single f 1) e then ℓ f else -ℓ f) (fun f => by
    dsimp only; split_ifs
    · rw [abs_of_pos (hℓ f)]
    · rw [abs_neg, abs_of_pos (hℓ f)]) e
  refine le_trans (le_of_eq ?_) ((le_abs_self _).trans h1)
  rw [apply_eq_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  split_ifs with h0
  · rw [abs_of_nonneg h0, mul_comm]
  · rw [abs_of_neg (not_le.1 h0)]; ring

/-- A limit point of approximate projections is a projection. -/
theorem proj_of_approx (hℓ : ∀ e, 0 < ℓ e)
    (h : ∀ η : ℝ, 0 < η → ∃ P : (ι → ℝ) →ₗ[ℝ] (ι → ℝ), (∀ x, InBall ℓ x → ∃ w ∈ W, ∀ e, |P x e - w e| ≤ η) ∧
      (∀ x ∈ W, InBall ℓ x → ∀ e, |P x e - x e| ≤ η) ∧ ∀ x, InBall ℓ x → ∀ e, |P x e| ≤ (c + η) * ℓ e) : Proj W ℓ c := by
  classical
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => Nat.one_div_pos_of_nat
  choose P h1 h2 h3 using fun n : ℕ => h (1 / ((n : ℝ) + 1)) (hpos n)
  have hle1 : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  let a : ℕ → ι → ι → ℝ := fun n e f => P n (Pi.single f 1) e
  let C : ι → ι → ℝ := fun e f => (c + 1) * ℓ e / ℓ f
  have hK : IsCompact (Set.pi Set.univ fun e : ι => Set.pi Set.univ fun f : ι => Set.Icc (-C e f) (C e f)) :=
    isCompact_univ_pi fun e => isCompact_univ_pi fun f => isCompact_Icc
  have haK : ∀ n, a n ∈ Set.pi Set.univ fun e : ι => Set.pi Set.univ fun f : ι => Set.Icc (-C e f) (C e f) := by
    intro n e _ f _
    have h4 := row_sum hℓ (h3 n) e
    have h5 := Finset.single_le_sum (f := fun f => |P n (Pi.single f 1) e| * ℓ f) (fun f _ => mul_nonneg (abs_nonneg _) (hℓ f).le) (Finset.mem_univ f)
    have h6 : (c + 1 / ((n : ℝ) + 1)) * ℓ e ≤ (c + 1) * ℓ e := mul_le_mul_of_nonneg_right (by linarith [hle1 n]) (hℓ e).le
    exact abs_le.1 ((le_div_iff₀ (hℓ f)).2 (h5.trans (h4.trans h6)))
  obtain ⟨a₀, -, φ, hφ, hlim⟩ := hK.tendsto_subseq haK
  let P₀ : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) := Matrix.mulVecLin (Matrix.of a₀)
  have hP₀ : ∀ x e, P₀ x e = ∑ f, x f * a₀ e f := fun x e => by
    change ∑ f, a₀ e f * x f = _
    exact Finset.sum_congr rfl fun f _ => mul_comm _ _
  have hPlim : ∀ x e, Filter.Tendsto (fun n => P (φ n) x e) Filter.atTop (nhds (P₀ x e)) := by
    intro x e
    rw [hP₀]
    have h4 : (fun n => P (φ n) x e) = fun n => ∑ f, x f * a (φ n) e f := funext fun n => apply_eq_sum _ x e
    rw [h4]
    refine tendsto_finsetSum _ fun f _ => Filter.Tendsto.const_mul _ ?_
    exact ((continuous_apply f).tendsto _).comp (((continuous_apply e).tendsto _).comp hlim)
  have hη : Filter.Tendsto (fun n => 1 / ((φ n : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hW : IsClosed (W : Set (ι → ℝ)) := W.closed_of_finiteDimensional
  have hmaps : ∀ x, InBall ℓ x → P₀ x ∈ W := by
    intro x hx
    choose w hw hwx using fun n => h1 (φ n) x hx
    refine hW.mem_of_tendsto (f := w) (b := Filter.atTop) ?_ (Filter.Eventually.of_forall hw)
    rw [tendsto_pi_nhds]
    intro e
    have h4 : Filter.Tendsto (fun n => P (φ n) x e - w n e) Filter.atTop (nhds 0) :=
      squeeze_zero_norm (fun n => hwx n e) hη
    have h5 := (hPlim x e).sub h4
    simpa using h5
  have hfix : ∀ x ∈ W, InBall ℓ x → P₀ x = x := by
    intro x hxW hx
    ext e
    have h4 : Filter.Tendsto (fun n => P (φ n) x e - x e) Filter.atTop (nhds 0) :=
      squeeze_zero_norm (fun n => h2 (φ n) x hxW hx e) hη
    have h5 := tendsto_nhds_unique h4 ((hPlim x e).sub_const (x e))
    linarith
  refine ⟨P₀, fun x => ?_, fun x hx => ?_, fun x hx e => ?_⟩
  · obtain ⟨s, hs, hsx⟩ := exists_scale hℓ x
    have h4 := W.smul_mem s⁻¹ (hmaps _ hsx)
    rwa [map_smul, smul_smul, inv_mul_cancel₀ hs.ne', one_smul] at h4
  · obtain ⟨s, hs, hsx⟩ := exists_scale hℓ x
    have h4 := hfix _ (W.smul_mem s hx) hsx
    rw [map_smul] at h4
    exact smul_right_injective _ hs.ne' h4
  · have h4 : Filter.Tendsto (fun n => (c + 1 / ((φ n : ℝ) + 1)) * ℓ e) Filter.atTop (nhds ((c + 0) * ℓ e)) :=
      (hη.const_add c).mul_const _
    have h5 := le_of_tendsto_of_tendsto' (hPlim x e).abs h4 fun n => h3 (φ n) x hx e
    simpa using h5

/-- The least norm is attained. -/
theorem proj_of_forall_gt (hℓ : ∀ e, 0 < ℓ e) (h : ∀ c' > c, Proj W ℓ c') : Proj W ℓ c := by
  refine proj_of_approx hℓ fun η hη => ?_
  obtain ⟨P, hP⟩ := h (c + η) (by linarith)
  exact ⟨P, fun x _ => ⟨P x, hP.maps x, fun e => by simp [hη.le]⟩, fun x hx _ e => by rw [hP.fix x hx]; simp [hη.le], hP.bound⟩

/-- Every subspace has a projection. -/
theorem exists_proj (W : Submodule ℝ (ι → ℝ)) (hℓ : ∀ e, 0 < ℓ e) : ∃ c, 0 ≤ c ∧ Proj W ℓ c := by
  classical
  obtain ⟨Q, hQ⟩ := W.exists_isCompl
  let P : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) := W.subtype ∘ₗ W.projectionOnto Q hQ
  let c : ℝ := ∑ e, (∑ f, |P (Pi.single f 1) e| * ℓ f) / ℓ e
  have h0 : ∀ e, 0 ≤ (∑ f, |P (Pi.single f 1) e| * ℓ f) / ℓ e := fun e =>
    div_nonneg (Finset.sum_nonneg fun f _ => mul_nonneg (abs_nonneg _) (hℓ f).le) (hℓ e).le
  refine ⟨c, Finset.sum_nonneg fun e _ => h0 e, P, fun x => (W.projectionOnto Q hQ x).2, fun x hx => ?_, fun x hx e => ?_⟩
  · exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hQ ⟨x, hx⟩)
  · rw [← div_le_iff₀ (hℓ e)]
    refine le_trans (div_le_div_of_nonneg_right ?_ (hℓ e).le) (Finset.single_le_sum (fun e _ => h0 e) (Finset.mem_univ e))
    rw [apply_eq_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f _ => ?_)
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (hx f) (abs_nonneg _)

/-- A projection onto a space with a nonzero vector has norm at least one. -/
theorem Proj.one_le (h : Proj W ℓ c) (hℓ : ∀ e, 0 < ℓ e) {x : ι → ℝ} (hx : x ∈ W) (hx0 : x ≠ 0) : 1 ≤ c := by
  classical
  obtain ⟨P, hP⟩ := h
  obtain ⟨e₀, he₀⟩ := Function.ne_iff.1 hx0
  have : Nonempty ι := ⟨e₀⟩
  obtain ⟨e, he⟩ := Finite.exists_max fun e => |x e| / ℓ e
  have hpos : 0 < |x e| / ℓ e := lt_of_lt_of_le (div_pos (abs_pos.2 he₀) (hℓ e₀)) (he e₀)
  have h1 := hP.scale hpos.le (fun f => (div_le_iff₀ (hℓ f)).1 (he f)) e
  rw [hP.fix x hx, mul_assoc, div_mul_cancel₀ _ (hℓ e).ne'] at h1
  have h2 : 0 < |x e| := by
    by_contra h; rw [le_antisymm (not_lt.1 h) (abs_nonneg _), zero_div] at hpos; exact lt_irrefl _ hpos
  by_contra hc
  nlinarith

omit [Fintype ι] in
/-- Used to show that the least norm does not depend on the chosen orientation of the edges. -/
theorem Proj.reorient {t h t' h' : ι → V} (hP : Proj (grad t h) ℓ c) (hc : 0 ≤ c)
    (hor : ∀ e, (t' e = t e ∧ h' e = h e) ∨ (t' e = h e ∧ h' e = t e)) : Proj (grad t' h') ℓ c := by
  classical
  let s : ι → ℝ := fun e => if t' e = t e ∧ h' e = h e then 1 else -1
  have hs : ∀ e, |s e| = 1 := fun e => by simp only [s]; split_ifs <;> simp
  let A : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) := LinearMap.pi fun e => s e • LinearMap.proj e
  have hA : ∀ x e, A x e = s e * x e := fun x e => rfl
  have hAb : ∀ x, InBall ℓ x → ∀ e, |A x e| ≤ 1 * ℓ e := fun x hx e => by rw [hA, abs_mul, hs]; simpa using hx e
  have h1 := hP.transfer (W' := grad t' h') (ℓ' := ℓ) A A ?_ ?_ ?_ hc zero_le_one hAb hAb
  · simpa using h1
  · rintro x ⟨p, hp⟩
    refine ⟨p, fun e => ?_⟩
    rw [hA, hp]; simp only [s]; split_ifs with h
    · rw [h.1, h.2, one_mul]
    · have := (hor e).resolve_left h
      rw [this.1, this.2]; ring
  · rintro x ⟨p, hp⟩
    refine ⟨p, fun e => ?_⟩
    rw [hA, hp]; simp only [s]; split_ifs with h
    · rw [h.1, h.2, one_mul]
    · have := (hor e).resolve_left h
      rw [this.1, this.2]; ring
  · intro x _
    ext e
    rw [hA, hA]; simp only [s]; split_ifs <;> ring

end SpanningTreesIsometricSubgraphsNetwork
