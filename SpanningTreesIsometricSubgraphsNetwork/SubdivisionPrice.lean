/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import SpanningTreesIsometricSubgraphsNetwork.WalkInstance
public import SpanningTreesIsometricSubgraphsNetwork.DiamondLower
public import SpanningTreesIsometricSubgraphsNetwork.ClassStretch

/-!
# Prices of subdivisions

Proposition 8.7 and Corollary 8.8 of the written proof. For a connected finite loopless graph `G` with an edge, `λ*(G)` is compared
with the supremum of the prices of the recovery instances with unit widths whose graph `H^s` is a subdivision of `G`. For a nonempty
family of connected graphs with an edge that lie in one class `𝒱_k`, the boundedness conditions for four quantities are equivalent.
-/

@[expose] public section

open scoped Graph

noncomputable section

namespace SpanningTreesIsometricSubgraphsNetwork

theorem Proj.nonneg {ι : Type} {W : Submodule ℝ (ι → ℝ)} {c : ℝ} (h : Proj W (fun _ => 1) c) (i : ι) : 0 ≤ c := by
  obtain ⟨P, hP⟩ := h
  have := (abs_nonneg _).trans (hP.bound 0 (fun e => by simp) i)
  simpa using this

variable {α β : Type} {G : Graph α β}

/-- For `1 ≤ r ≤ λ*(G)` there are integer lengths of at least `2` for which every projection onto the gradients, for the given
orientation, has norm at least `7 r / 8`. Here `G` is finite and loopless with an edge. This replaces the continuity statement of
Lemma 8.5. -/
theorem exists_integer_lengths (hG : IsFiniteLoopless G) (he : E(G).Nonempty) {r : ℝ} (hr : 1 ≤ r)
    (h : ∀ r' < r, ∃ ℓ : β → ℝ, (∀ e ∈ E(G), 0 < ℓ e) ∧ r' < projectionNorm G ℓ) {tl hd : E(G) → α} (ho : IsOrientation G tl hd) :
    ∃ m : E(G) → ℕ, (∀ e, 2 ≤ m e) ∧ ∀ c, 0 ≤ c → Proj (grad tl hd) (fun e => (m e : ℝ)) c → 7 / 8 * r ≤ c := by
  have : Fintype E(G) := hG.2.1.fintype
  have : Nonempty E(G) := he.to_subtype
  obtain ⟨ℓ, hℓ, h1⟩ := h (15 / 16 * r) (by linarith)
  obtain ⟨e₀, he₀⟩ := Finite.exists_min fun e : E(G) => ℓ e
  have h0 : 0 < ℓ e₀ := hℓ e₀ e₀.2
  obtain ⟨N, hN⟩ := exists_nat_ge (42 / ℓ e₀)
  have hN' : 42 ≤ N * ℓ e₀ := by rwa [div_le_iff₀ h0] at hN
  have hN0 : (0 : ℝ) < N := by
    by_contra h2
    have : (N : ℝ) * ℓ e₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h2) h0.le
    linarith
  refine ⟨fun e => ⌈N * ℓ e⌉₊ + 2, fun e => Nat.le_add_left _ _, fun c hc0 hP => ?_⟩
  obtain ⟨P, hP⟩ := hP
  have h2 : ∀ e : E(G), 42 ≤ N * ℓ e := fun e => hN'.trans (mul_le_mul_of_nonneg_left (he₀ e) hN0.le)
  have h3 : ∀ e : E(G), N * ℓ e ≤ ((⌈N * ℓ e⌉₊ + 2 : ℕ) : ℝ) := fun e => by push_cast; linarith [Nat.le_ceil (N * ℓ e)]
  have h4 : ∀ e : E(G), ((⌈N * ℓ e⌉₊ + 2 : ℕ) : ℝ) ≤ 15 / 14 * (N * ℓ e) := fun e => by
    push_cast; linarith [Nat.ceil_lt_add_one (show 0 ≤ N * ℓ e by linarith [h2 e]), h2 e]
  have h5 : Proj (grad tl hd) (eLen G ℓ) (15 / 14 * c) := by
    refine ⟨P, hP.maps, hP.fix, fun x hx e => ?_⟩
    have h6 := hP.scale (x := x) (B := (N : ℝ)⁻¹) (inv_nonneg.2 hN0.le) (fun f => ?_) e
    · refine h6.trans ?_
      calc c * (N : ℝ)⁻¹ * ((⌈N * ℓ e⌉₊ + 2 : ℕ) : ℝ) ≤ c * (N : ℝ)⁻¹ * (15 / 14 * (N * ℓ e)) := mul_le_mul_of_nonneg_left (h4 e) (by positivity)
        _ = 15 / 14 * c * ℓ e := by field_simp
    · rw [inv_mul_eq_div, le_div_iff₀ hN0, mul_comm]
      exact (mul_le_mul_of_nonneg_left (hx f) hN0.le).trans (h3 f)
  have h6 := (projectionNorm_le_iff hG.2.2 he hℓ ho).2 h5
  linarith

/-- Part (IV), second chain of inequalities, and its attainment. For every connected graph `G` with at least one edge,
`λ*(G) / 4 ≤ R_sub(G) ≤ 5 + 2 λ*(G)`. Moreover one recovery instance with unit widths, all of whose reports are atoms or
protected and for which `H^s` is a subdivision of `G`, has price at least `λ*(G) / 4` and at least `(1 + d(G)) / 16`. -/
theorem subdivision_price_bounds
    {α β : Type} (G : Graph α β) (hG : IsFiniteLoopless G) (hc : IsConn G) (he : E(G).Nonempty) :
    projectionNormSup G / 4 ≤ subdivisionPrice G ∧ subdivisionPrice G ≤ 5 + 2 * projectionNormSup G ∧
      ∃ I : RecoveryInstance, I.IsUnitWidth ∧ I.IsAtomicOrGuarded ∧ IsSubdivision (simplification I.atomicGraph) G ∧
        projectionNormSup G / 4 ≤ I.price ∧ (1 + diamondHeight G) / 16 ≤ I.price := by
  classical
  have : Fintype E(G) := hG.2.1.fintype
  obtain ⟨tl, hd, ho⟩ := exists_orientation G
  obtain ⟨r, hr1, hr, hle, hlt⟩ := exists_projectionNormSup hG hc he
  have hex : ∃ I : RecoveryInstance, I.IsUnitWidth ∧ I.IsAtomicOrGuarded ∧ IsSubdivision (simplification I.atomicGraph) G ∧
      projectionNormSup G / 4 ≤ I.price ∧ (1 + diamondHeight G) / 16 ≤ I.price := by
    obtain ⟨m, hm, hmc⟩ := exists_integer_lengths hG he hr1 hlt ho
    obtain ⟨I, h1, h2, h3, h4, D, hD⟩ := exists_walk_instance hG hc he m hm
    obtain ⟨tl', hd', ho'⟩ := exists_orientation (hs I)
    have hprice : ((r / 4 : ℝ) : EReal) ≤ I.price := by
      have h5 := price_ge h1 h2 h3 h4 (m := 7 / 8 * r) (fun c hP => ?_) (by linarith)
      · refine le_trans (EReal.coe_le_coe_iff.2 (le_of_eq ?_)) h5
        ring
      · have hc0 := hP.nonneg ⟨0, by have := I.two_le; omega⟩
        have h6 := D.proj_down ho ho' hc0 ((proj_simple ho' hc0).1 hP)
        rw [hD] at h6
        exact hmc c hc0 h6
    refine ⟨I, h1, h2, (isSubdivision_iff hG.2.2).2 ⟨D⟩, ?_, ?_⟩
    · rw [hr]; exact hprice
    · obtain ⟨h7, -⟩ := diamond_projection_stretch G hG hc he
      obtain ⟨d, hd, -⟩ := diamond_height_attained G hG
      rw [hr, hd] at h7
      have e1 : ((1 + ((d : ℕ) : EReal)) / 4 : EReal) = (((1 + (d : ℝ)) / 4 : ℝ) : EReal) := by rw [EReal.coe_div, EReal.coe_add]; rfl
      have e2 : ((1 + ((d : ℕ) : EReal)) / 16 : EReal) = (((1 + (d : ℝ)) / 16 : ℝ) : EReal) := by rw [EReal.coe_div, EReal.coe_add]; rfl
      rw [e1, EReal.coe_le_coe_iff] at h7
      rw [hd, e2]
      exact (EReal.coe_le_coe_iff.2 (by linarith)).trans hprice
  refine ⟨?_, ?_, hex⟩
  · obtain ⟨I, h1, -, h3, h4, -⟩ := hex
    exact h4.trans (le_max_of_le_right (le_iSup₂_of_le I ⟨h1, h3⟩ le_rfl))
  · have e1 : (5 + 2 * projectionNormSup G : EReal) = ((5 + 2 * r : ℝ) : EReal) := by rw [hr, EReal.coe_add, EReal.coe_mul]; rfl
    rw [e1]
    refine max_le (EReal.coe_nonneg.2 (by linarith)) (iSup₂_le fun I ⟨h1, h2⟩ => ?_)
    obtain ⟨D⟩ := (isSubdivision_iff hG.2.2).1 h2
    obtain ⟨tl', hd', ho'⟩ := exists_orientation (hs I)
    let ℓ : β → ℝ := fun e => if h : e ∈ E(G) then (D.m ⟨e, h⟩ : ℝ) else 1
    have hℓe : eLen G ℓ = fun e => (D.m e : ℝ) := funext fun e => by simp [eLen, ℓ, e.2]
    have hℓ : ∀ e ∈ E(G), 0 < ℓ e := fun e he => by simp only [ℓ, he, dite_true]; exact Nat.cast_pos.2 (D.pos _)
    have h3 := (projectionNorm_le_iff hG.2.2 he hℓ ho).1 (hle ℓ hℓ)
    rw [hℓe] at h3
    have h4 := D.proj_up ho ho' (by linarith) h3
    have h5 := price_le (by linarith) ((proj_simple ho' (by linarith)).2 h4)
    refine h5.trans (EReal.coe_le_coe_iff.2 (by linarith))

theorem supOver_lt_top {C : GraphClass} {f : ⦃α β : Type⦄ → Graph α β → EReal} : supOver C f < ⊤ ↔
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (α β : Type) (G : Graph α β), C G → f G ≤ c := by
  constructor
  · intro h
    obtain ⟨c, hc, -⟩ := EReal.lt_iff_exists_real_btwn.1 h
    refine ⟨max c 0, le_max_right _ _, fun α β G hG => le_trans ?_ (hc.le.trans (EReal.coe_le_coe_iff.2 (le_max_left _ _)))⟩
    exact le_sSup ⟨α, β, G, hG, rfl⟩
  · rintro ⟨c, -, hc⟩
    refine (sSup_le ?_ : supOver C f ≤ c).trans_lt (EReal.coe_lt_top c)
    rintro _ ⟨α, β, G, hG, rfl⟩
    exact hc α β G hG

/-- Part (IV), last sentence. Let `k ≥ 0` and let `KK` be a nonempty collection of connected graphs with at least one edge, all
of them in `𝒱_k`. Then the suprema over `KK` of the diamond height `d`, of `τ*`, of `λ*` and of `R_sub` are all finite or all
infinite. By `routing_duality`, `λ*` is the worst-length optimal linear oblivious routing ratio. -/
theorem four_bounded_quantities
    (k : ℕ) (KK : GraphClass) (hne : ∃ (α β : Type) (G : Graph α β), KK G)
    (hKK : ∀ (α β : Type) (G : Graph α β), KK G → classV k G ∧ IsConn G ∧ E(G).Nonempty) :
    List.TFAE [supOver KK diamondHeight < ⊤, supOver KK treeStretchSup < ⊤, supOver KK projectionNormSup < ⊤,
      supOver KK subdivisionPrice < ⊤] := by
  have _ := hne
  have hfin : ∀ {α β : Type} {G : Graph α β}, KK G → IsFiniteLoopless G := fun h => cls_fin (b := true) (k := k) (hKK _ _ _ h).1
  tfae_have 1 → 2 := by
    rw [supOver_lt_top, supOver_lt_top]
    rintro ⟨c, hc, h⟩
    refine ⟨24003 ^ k * 16002 * (1 + c), by positivity, fun α β G hG => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hKK α β G hG
    obtain ⟨d, hd, -⟩ := diamond_height_attained G (hfin hG)
    have h4 := h α β G hG
    refine ((class_stretch_bounds k G h2 h3).2 h1).1.trans ?_
    rw [hd] at h4 ⊢
    have h5 : (d : ℝ) ≤ c := EReal.coe_le_coe_iff.1 h4
    have e1 : (24003 : EReal) ^ k * 16002 * (1 + ((d : ℕ) : EReal)) = ((24003 ^ k * 16002 * (1 + (d : ℝ)) : ℝ) : EReal) := by
      rw [EReal.coe_mul, EReal.coe_mul, coe_pow', EReal.coe_add]; rfl
    rw [e1]
    exact EReal.coe_le_coe_iff.2 (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  tfae_have 2 → 3 := by
    rw [supOver_lt_top, supOver_lt_top]
    rintro ⟨c, hc, h⟩
    refine ⟨c, hc, fun α β G hG => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hKK α β G hG
    exact (projectionNormSup_le_treeStretchSup (hfin hG) h2 h3).trans (h α β G hG)
  tfae_have 3 → 1 := by
    rw [supOver_lt_top, supOver_lt_top]
    rintro ⟨c, hc, h⟩
    refine ⟨4 * c, by positivity, fun α β G hG => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hKK α β G hG
    obtain ⟨d, hd, -⟩ := diamond_height_attained G (hfin hG)
    have h4 := (diamond_projection_stretch G (hfin hG) h2 h3).1.trans (h α β G hG)
    have e1 : ((1 + ((d : ℕ) : EReal)) / 4 : EReal) = (((1 + (d : ℝ)) / 4 : ℝ) : EReal) := by rw [EReal.coe_div, EReal.coe_add]; rfl
    rw [hd, e1, EReal.coe_le_coe_iff] at h4
    rw [hd]
    exact EReal.coe_le_coe_iff.2 (by linarith)
  tfae_have 3 → 4 := by
    rw [supOver_lt_top, supOver_lt_top]
    rintro ⟨c, hc, h⟩
    refine ⟨5 + 2 * c, by positivity, fun α β G hG => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hKK α β G hG
    obtain ⟨r, -, hr, -⟩ := exists_projectionNormSup (hfin hG) h2 h3
    have h4 := h α β G hG
    refine (subdivision_price_bounds G (hfin hG) h2 h3).2.1.trans ?_
    rw [hr, EReal.coe_le_coe_iff] at h4
    have e1 : (5 + 2 * (r : EReal) : EReal) = ((5 + 2 * r : ℝ) : EReal) := by rw [EReal.coe_add, EReal.coe_mul]; rfl
    rw [hr, e1]
    exact EReal.coe_le_coe_iff.2 (by linarith)
  tfae_have 4 → 3 := by
    rw [supOver_lt_top, supOver_lt_top]
    rintro ⟨c, hc, h⟩
    refine ⟨4 * c, by positivity, fun α β G hG => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hKK α β G hG
    obtain ⟨r, -, hr, -⟩ := exists_projectionNormSup (hfin hG) h2 h3
    have h4 := (subdivision_price_bounds G (hfin hG) h2 h3).1.trans (h α β G hG)
    have e1 : ((r : EReal) / 4 : EReal) = ((r / 4 : ℝ) : EReal) := by rw [EReal.coe_div]; rfl
    rw [hr, e1, EReal.coe_le_coe_iff] at h4
    rw [hr]
    exact EReal.coe_le_coe_iff.2 (by linarith)
  tfae_finish

end SpanningTreesIsometricSubgraphsNetwork
