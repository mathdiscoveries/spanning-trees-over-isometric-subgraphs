/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import SpanningTreesIsometricSubgraphsNetwork.Projections
public import SpanningTreesIsometricSubgraphsNetwork.StretchFacts

/-!
# The projection norm of a graph, linear oblivious routings and random spanning trees

The equality of the two least values in Lemma 7.2, both of them attained, for connected finite loopless graphs with an edge and
positive edge lengths (`routing_duality`), and, for finite loopless graphs, the projection of Lemma 7.1 (`proj_of_str`). A random spanning tree gives a projection onto the gradients: for
each tree the values on its edges are the differences of a potential, which is chosen linearly, and the gradient of this
potential on the whole graph is averaged over the trees.
-/

@[expose] public section

open scoped Graph

noncomputable section

namespace SpanningTreesIsometricSubgraphsNetwork

variable {α β : Type} {G : Graph α β} {ℓ : β → ℝ} {tl hd : E(G) → α} {c : ℝ}

/-- The lengths of the edges of `G`, as a function on the type of these edges. -/
abbrev eLen (G : Graph α β) (ℓ : β → ℝ) (e : E(G)) : ℝ := ℓ e

theorem gradientSpace_eq (tl hd : E(G) → α) : gradientSpace tl hd = grad tl hd := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩; exact ⟨p, fun e => rfl⟩
  · rintro ⟨p, hp⟩; exact ⟨p, funext fun e => (hp e).symm⟩

theorem exists_orientation (G : Graph α β) : ∃ tl hd : E(G) → α, IsOrientation G tl hd := by
  choose tl hd h using fun e : E(G) => Graph.exists_isLink_of_mem_edgeSet e.2
  exact ⟨tl, hd, h⟩

theorem IsOrientation.compare {tl' hd' : E(G) → α} (h : IsOrientation G tl hd) (h' : IsOrientation G tl' hd') (e : E(G)) :
    (tl' e = tl e ∧ hd' e = hd e) ∨ (tl' e = hd e ∧ hd' e = tl e) := by
  rcases (h' e).eq_and_eq_or_eq_and_eq (h e) with h | h
  · exact Or.inl h
  · exact Or.inr h

/-- In a graph without loops an edge has a nonzero gradient. -/
theorem exists_gradient (hG : G.Loopless) (ho : IsOrientation G tl hd) (e : E(G)) : ∃ x ∈ grad tl hd, x ≠ 0 := by
  classical
  refine ⟨fun f => (if hd f = hd e then 1 else 0) - (if tl f = hd e then 1 else 0), ⟨fun v => if v = hd e then 1 else 0, fun f => rfl⟩, fun h => ?_⟩
  have h1 := congrFun h e
  have h2 : tl e ≠ hd e := fun h => hG.not_isLoopAt e (hd e) (by have := ho e; rw [h] at this; exact this)
  simp [h2] at h1

section Norms

variable [Fintype E(G)]

theorem maxNorm_le_iff {x : E(G) → ℝ} (hℓ : ∀ e ∈ E(G), 0 < ℓ e) {B : ℝ} (hB : 0 ≤ B) : maxNorm ℓ x ≤ B ↔ ∀ e, |x e| ≤ B * ℓ e := by
  constructor
  · intro h e
    rw [← div_le_iff₀ (hℓ e e.2)]
    exact (le_ciSup (f := fun e : E(G) => |x e| / ℓ e) (Set.finite_range _).bddAbove e).trans h
  · exact fun h => Real.iSup_le (fun e => (div_le_iff₀ (hℓ e e.2)).2 (h e)) hB

omit [Fintype E(G)] in
theorem maxNorm_nonneg (hℓ : ∀ e ∈ E(G), 0 < ℓ e) (x : E(G) → ℝ) : 0 ≤ maxNorm ℓ x :=
  Real.iSup_nonneg fun e => div_nonneg (abs_nonneg _) (hℓ e e.2).le

theorem mem_norms_iff {P : (E(G) → ℝ) →ₗ[ℝ] (E(G) → ℝ)} (hℓ : ∀ e ∈ E(G), 0 < ℓ e) (hc : 0 ≤ c) :
    (∀ x, maxNorm ℓ (P x) ≤ c * maxNorm ℓ x) ↔ ∀ x, InBall (eLen G ℓ) x → ∀ e, |P x e| ≤ c * ℓ e := by
  constructor
  · intro h x hx
    have h1 : maxNorm ℓ x ≤ 1 := (maxNorm_le_iff hℓ zero_le_one).2 fun e => by simpa using hx e
    exact (maxNorm_le_iff hℓ hc).1 ((h x).trans (mul_le_of_le_one_right hc h1))
  · intro h x
    exact (maxNorm_le_iff hℓ (mul_nonneg hc (maxNorm_nonneg hℓ x))).2
      (bound_scale h (maxNorm_nonneg hℓ x) ((maxNorm_le_iff hℓ (maxNorm_nonneg hℓ x)).1 le_rfl))

theorem operatorNorm_le {P : (E(G) → ℝ) →ₗ[ℝ] (E(G) → ℝ)} (hℓ : ∀ e ∈ E(G), 0 < ℓ e) (hc : 0 ≤ c)
    (h : ∀ x, InBall (eLen G ℓ) x → ∀ e, |P x e| ≤ c * ℓ e) : operatorNorm ℓ P ≤ c :=
  csInf_le ⟨0, fun _ h => h.1⟩ ⟨hc, (mem_norms_iff hℓ hc).2 h⟩

theorem operatorNorm_bound (P : (E(G) → ℝ) →ₗ[ℝ] (E(G) → ℝ)) (hℓ : ∀ e ∈ E(G), 0 < ℓ e) :
    0 ≤ operatorNorm ℓ P ∧ ∀ x, InBall (eLen G ℓ) x → ∀ e, |P x e| ≤ operatorNorm ℓ P * ℓ e := by
  classical
  have hℓ' : ∀ e : E(G), 0 < ℓ e := fun e => hℓ e e.2
  -- every linear map is bounded
  have hne : {c : ℝ | 0 ≤ c ∧ ∀ x, maxNorm ℓ (P x) ≤ c * maxNorm ℓ x}.Nonempty := by
    let C : ℝ := ∑ e : E(G), (∑ f : E(G), |P (Pi.single f 1) e| * ℓ f) / ℓ e
    have h0 : ∀ e : E(G), 0 ≤ (∑ f : E(G), |P (Pi.single f 1) e| * ℓ f) / ℓ e := fun e =>
      div_nonneg (Finset.sum_nonneg fun f _ => mul_nonneg (abs_nonneg _) (hℓ' f).le) (hℓ' e).le
    have hC : 0 ≤ C := Finset.sum_nonneg fun e _ => h0 e
    refine ⟨C, hC, (mem_norms_iff hℓ hC).2 fun x hx e => ?_⟩
    rw [← div_le_iff₀ (hℓ' e)]
    refine le_trans (div_le_div_of_nonneg_right ?_ (hℓ' e).le) (Finset.single_le_sum (fun e _ => h0 e) (Finset.mem_univ e))
    rw [apply_eq_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f _ => ?_)
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (hx f) (abs_nonneg _)
  refine ⟨le_csInf hne fun _ h => h.1, fun x hx e => ?_⟩
  rw [← div_le_iff₀ (hℓ' e)]
  exact le_csInf hne fun c hc => (div_le_iff₀ (hℓ' e)).2 ((mem_norms_iff hℓ hc.1).1 hc.2 x hx e)

omit [Fintype E(G)] in
theorem gradientProjection_iff {P : (E(G) → ℝ) →ₗ[ℝ] (E(G) → ℝ)} :
    IsGradientProjection tl hd P ↔ (∀ x, P x ∈ grad tl hd) ∧ ∀ x ∈ grad tl hd, P x = x := by
  rw [IsGradientProjection, gradientSpace_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun x => h2 ▸ LinearMap.mem_range_self P x, fun x hx => ?_⟩
    rw [← h2] at hx
    obtain ⟨y, rfl⟩ := hx
    exact LinearMap.congr_fun h1 y
  · rintro ⟨h1, h2⟩
    refine ⟨LinearMap.ext fun x => h2 _ (h1 x), le_antisymm ?_ fun x hx => ⟨x, h2 x hx⟩⟩
    rintro _ ⟨x, rfl⟩; exact h1 x

theorem isProj_of_projection {P : (E(G) → ℝ) →ₗ[ℝ] (E(G) → ℝ)} (h : IsGradientProjection tl hd P) (hℓ : ∀ e ∈ E(G), 0 < ℓ e) :
    IsProj (grad tl hd) (eLen G ℓ) (operatorNorm ℓ P) P :=
  ⟨(gradientProjection_iff.1 h).1, (gradientProjection_iff.1 h).2, (operatorNorm_bound P hℓ).2⟩

/-- The least norm of a projection, for a graph with an edge. -/
theorem projectionNorm_le_iff (hG : G.Loopless) (he : E(G).Nonempty) (hℓ : ∀ e ∈ E(G), 0 < ℓ e) (ho : IsOrientation G tl hd) :
    projectionNorm G ℓ ≤ c ↔ Proj (grad tl hd) (eLen G ℓ) c := by
  obtain ⟨e, he⟩ := he
  have hℓ' : ∀ e : E(G), 0 < ℓ e := fun e => hℓ e e.2
  have hbdd : BddBelow {r : ℝ | ∃ tl hd, IsOrientation G tl hd ∧ ∃ P, IsGradientProjection tl hd P ∧ r = operatorNorm ℓ P} :=
    ⟨0, fun _ ⟨_, _, _, P, _, hr⟩ => hr ▸ (operatorNorm_bound P hℓ).1⟩
  constructor
  · intro h
    refine proj_of_forall_gt hℓ' fun c' hc' => ?_
    have hne : {r : ℝ | ∃ tl hd, IsOrientation G tl hd ∧ ∃ P, IsGradientProjection tl hd P ∧ r = operatorNorm ℓ P}.Nonempty := by
      obtain ⟨c, -, P, hP⟩ := exists_proj (grad tl hd) hℓ'
      exact ⟨_, tl, hd, ho, P, gradientProjection_iff.2 ⟨hP.maps, hP.fix⟩, rfl⟩
    obtain ⟨_, ⟨tl', hd', ho', P, hP, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hne (h.trans_lt hc')
    have h1 : Proj (grad tl' hd') (eLen G ℓ) c' := Proj.mono ⟨P, isProj_of_projection hP hℓ⟩ hℓ' hr.le
    exact h1.reorient ((operatorNorm_bound P hℓ).1.trans hr.le) (ho'.compare ho)
  · intro h
    obtain ⟨x, hx, hx0⟩ := exists_gradient hG ho ⟨e, he⟩
    have hc := h.one_le hℓ' hx hx0
    obtain ⟨P, hP⟩ := h
    exact (csInf_le hbdd ⟨tl, hd, ho, P, gradientProjection_iff.2 ⟨hP.maps, hP.fix⟩, rfl⟩).trans (operatorNorm_le hℓ (by linarith) hP.bound)

theorem one_le_projectionNorm (hG : G.Loopless) (he : E(G).Nonempty) (hℓ : ∀ e ∈ E(G), 0 < ℓ e) : 1 ≤ projectionNorm G ℓ := by
  obtain ⟨tl, hd, ho⟩ := exists_orientation G
  have h := (projectionNorm_le_iff hG he hℓ ho).1 le_rfl
  obtain ⟨e, he⟩ := he
  obtain ⟨x, hx, hx0⟩ := exists_gradient hG ho ⟨e, he⟩
  exact h.one_le (fun e => hℓ e e.2) hx hx0

/-! ### Routings -/

variable [Fintype V(G)]

/-- The demand of one unit from `u` to `v`. -/
def unitPair [DecidableEq α] (u v : α) : V(G) → ℝ := fun w => (if v = w then 1 else 0) - (if u = w then 1 else 0)

omit [Fintype E(G)] in
theorem unitPair_mem [DecidableEq α] {u v : α} (hu : u ∈ V(G)) (hv : v ∈ V(G)) : unitPair u v ∈ zeroSumDemands G := by
  rw [zeroSumDemands, LinearMap.mem_ker, LinearMap.sum_apply]
  have h1 : ∀ x ∈ V(G), ∑ w : V(G), (if x = (w : α) then (1 : ℝ) else 0) = 1 := fun x hx => by
    rw [Finset.sum_eq_single ⟨x, hx⟩]
    · simp
    · intro b _ hb; exact ite_eq_right fun h => hb (Subtype.ext h.symm)
    · simp
  simp only [LinearMap.proj_apply, unitPair, Finset.sum_sub_distrib, h1 u hu, h1 v hv, sub_self]

omit [Fintype E(G)] in
theorem mem_demands {b : V(G) → ℝ} : b ∈ zeroSumDemands G ↔ ∑ v, b v = 0 := by
  rw [zeroSumDemands, LinearMap.mem_ker, LinearMap.sum_apply]; rfl

/-- The pairing of a potential with the boundary of a flow. -/
theorem incidence_pairing (p : α → ℝ) (ho : IsOrientation G tl hd) (f : E(G) → ℝ) :
    ∑ v : V(G), p v * (incidence tl hd).mulVec f v = ∑ e, (p (hd e) - p (tl e)) * f e := by
  classical
  have h1 : ∀ x ∈ V(G), ∑ w : V(G), p w * (if x = (w : α) then (1 : ℝ) else 0) = p x := fun x hx => by
    rw [Finset.sum_eq_single ⟨x, hx⟩]
    · simp
    · intro b _ hb; rw [ite_eq_right fun h => hb (Subtype.ext h.symm), mul_zero]
    · simp
  have h2 : ∀ v : V(G), p v * (incidence tl hd).mulVec f v =
      ∑ e, (p v * (if hd e = v then 1 else 0) - p v * (if tl e = v then 1 else 0)) * f e := fun v => by
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    have : incidence tl hd v e = (if hd e = v then 1 else 0) - (if tl e = v then 1 else 0) := by
      unfold incidence; congr
    rw [this]; ring
  simp only [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, h1 _ (ho e).right_mem, h1 _ (ho e).left_mem]

omit [Fintype V(G)] in
theorem incidence_single [DecidableEq α] [DecidableEq E(G)] (e : E(G)) : (incidence tl hd).mulVec (Pi.single e 1) = unitPair (tl e) (hd e) := by
  ext v
  rw [Matrix.mulVec_single_one]
  change incidence tl hd v e = _
  unfold incidence unitPair; congr

theorem incidence_mem (ho : IsOrientation G tl hd) (f : E(G) → ℝ) : (incidence tl hd).mulVec f ∈ zeroSumDemands G := by
  rw [mem_demands]
  have := incidence_pairing (fun _ => 1) ho f
  simpa using this

/-- The boundary of a flow, as a demand. -/
def bd (ho : IsOrientation G tl hd) : (E(G) → ℝ) →ₗ[ℝ] zeroSumDemands G :=
  (Matrix.mulVecLin (incidence tl hd)).codRestrict _ (incidence_mem ho)

theorem bd_apply (ho : IsOrientation G tl hd) (f : E(G) → ℝ) : (bd ho f : V(G) → ℝ) = (incidence tl hd).mulVec f := rfl

/-- In a connected graph every demand is the boundary of a flow. -/
theorem bd_surjective (hc : IsConn G) (ho : IsOrientation G tl hd) : Function.Surjective (bd ho) := by
  classical
  -- a flow along a walk
  have hw : ∀ (p : List (β × α)) (x y : α), IsWalk G x p y → ∃ f, (incidence tl hd).mulVec f = unitPair (G := G) x y := by
    intro p
    induction p with
    | nil => rintro x y ⟨-, rfl⟩; exact ⟨0, by ext v; simp [unitPair]⟩
    | cons a p ih =>
      rintro x y ⟨hl, hp⟩
      obtain ⟨f, hf⟩ := ih a.2 y hp
      have h1 := incidence_single (tl := tl) (hd := hd) ⟨a.1, hl.edge_mem⟩
      have h3 : ∀ u v w : α, unitPair (G := G) u v + unitPair v w = unitPair u w := fun u v w => by
        ext z; simp only [Pi.add_apply, unitPair]; ring
      rcases (ho ⟨a.1, hl.edge_mem⟩).eq_and_eq_or_eq_and_eq hl with ⟨h, h'⟩ | ⟨h, h'⟩
      · refine ⟨Pi.single ⟨a.1, hl.edge_mem⟩ 1 + f, ?_⟩
        rw [Matrix.mulVec_add, h1, hf, h, h', h3]
      · refine ⟨-Pi.single ⟨a.1, hl.edge_mem⟩ 1 + f, ?_⟩
        rw [Matrix.mulVec_add, Matrix.mulVec_neg, h1, hf, h, h', ← h3 x a.2 y]
        congr 1; ext z; simp only [Pi.neg_apply, unitPair]; ring
  obtain ⟨ρ, hρ⟩ := hc.1
  have hw' : ∀ v : V(G), ∃ f, (incidence tl hd).mulVec f = unitPair (G := G) ρ v := fun v => by
    obtain ⟨p, hp⟩ := hc.2 ρ hρ v v.2; exact hw p _ _ hp
  choose F hF using hw'
  rintro ⟨b, hb⟩
  refine ⟨∑ v, b v • F v, Subtype.ext ?_⟩
  rw [bd_apply]
  have h1 : (incidence tl hd).mulVec (∑ v, b v • F v) = ∑ v, b v • unitPair (G := G) ρ v := by
    rw [← Matrix.mulVecLin_apply, map_sum]
    exact Finset.sum_congr rfl fun v _ => by rw [map_smul, Matrix.mulVecLin_apply, hF]
  rw [h1]
  ext w
  rw [mem_demands] at hb
  simp only [Finset.sum_apply, Pi.smul_apply, unitPair, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hb, zero_mul, sub_zero]
  rw [Finset.sum_eq_single w]
  · simp
  · intro v _ hv; rw [ite_eq_right fun h => hv (Subtype.ext h), mul_zero]
  · simp

/-- The projection `P` and the routing `Q` correspond to each other: `Pᵀ = Q ∂`. -/
def Dual (ho : IsOrientation G tl hd) (P : (E(G) → ℝ) →ₗ[ℝ] (E(G) → ℝ)) (Q : zeroSumDemands G →ₗ[ℝ] (E(G) → ℝ)) : Prop :=
  ∀ x f, ∑ e, P x e * f e = ∑ e, x e * Q (bd ho f) e

omit [Fintype V(G)] in
theorem sumNorm_nonneg (hℓ : ∀ e ∈ E(G), 0 < ℓ e) (f : E(G) → ℝ) : 0 ≤ sumNorm ℓ f :=
  Finset.sum_nonneg fun e _ => mul_nonneg (hℓ e e.2).le (abs_nonneg _)

omit [Fintype V(G)] in
theorem routingCost_nonneg (hℓ : ∀ e ∈ E(G), 0 < ℓ e) (b : V(G) → ℝ) : 0 ≤ routingCost ℓ tl hd b :=
  Real.sInf_nonneg fun _ ⟨f, _, hr⟩ => hr ▸ sumNorm_nonneg hℓ f

theorem Dual.cost {ho : IsOrientation G tl hd} {P : (E(G) → ℝ) →ₗ[ℝ] (E(G) → ℝ)} {Q : zeroSumDemands G →ₗ[ℝ] (E(G) → ℝ)} (h : Dual ho P Q)
    (hc : IsConn G) (hℓ : ∀ e ∈ E(G), 0 < ℓ e) (h0 : 0 ≤ c) (hP : ∀ x, InBall (eLen G ℓ) x → ∀ e, |P x e| ≤ c * ℓ e) (b : zeroSumDemands G) :
    sumNorm ℓ (Q b) ≤ c * routingCost ℓ tl hd b := by
  have h1 : ∀ f, bd ho f = b → sumNorm ℓ (Q b) ≤ c * sumNorm ℓ f := by
    intro f hf
    have h2 := h (fun e => if 0 ≤ Q b e then ℓ e else -ℓ e) f
    have h3 := hP (fun e => if 0 ≤ Q b e then ℓ e else -ℓ e) fun e => by
      change |if 0 ≤ Q b e then ℓ e else -ℓ e| ≤ ℓ e
      split_ifs
      · rw [abs_of_pos (hℓ e e.2)]
      · rw [abs_neg, abs_of_pos (hℓ e e.2)]
    rw [hf] at h2
    calc sumNorm ℓ (Q b) = ∑ e, (if 0 ≤ Q b e then ℓ e else -ℓ e) * Q b e := by
          refine Finset.sum_congr rfl fun e _ => ?_
          split_ifs with h4
          · rw [abs_of_nonneg h4]
          · rw [abs_of_neg (not_le.1 h4)]; ring
      _ = _ := h2.symm
      _ ≤ ∑ e : E(G), c * ℓ e * |f e| := Finset.sum_le_sum fun e _ => (le_abs_self _).trans (by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (h3 e) (abs_nonneg _))
      _ = c * sumNorm ℓ f := by rw [sumNorm, Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ => by ring
  have hne : {r : ℝ | ∃ f : E(G) → ℝ, (incidence tl hd).mulVec f = b ∧ r = sumNorm ℓ f}.Nonempty := by
    obtain ⟨f, hf⟩ := bd_surjective hc ho b
    exact ⟨_, f, congrArg Subtype.val hf, rfl⟩
  rcases h0.eq_or_lt with rfl | h0
  · obtain ⟨f, hf⟩ := bd_surjective hc ho b
    have := h1 f hf
    simpa using this
  · rw [← div_le_iff₀' h0]
    refine le_csInf hne ?_
    rintro _ ⟨f, hf, rfl⟩
    exact (div_le_iff₀' h0).2 (h1 f (Subtype.ext hf))

theorem Dual.ratio_le {ho : IsOrientation G tl hd} {P : (E(G) → ℝ) →ₗ[ℝ] (E(G) → ℝ)} {Q : zeroSumDemands G →ₗ[ℝ] (E(G) → ℝ)} (h : Dual ho P Q)
    (hc : IsConn G) (hℓ : ∀ e ∈ E(G), 0 < ℓ e) (h0 : 0 ≤ c) (hP : ∀ x, InBall (eLen G ℓ) x → ∀ e, |P x e| ≤ c * ℓ e) :
    ∀ r ∈ {r : ℝ | ∃ b : zeroSumDemands G, b ≠ 0 ∧ r = sumNorm ℓ (Q b) / routingCost ℓ tl hd b}, r ≤ c := by
  rintro _ ⟨b, -, rfl⟩
  rcases (routingCost_nonneg (tl := tl) (hd := hd) hℓ (b : V(G) → ℝ)).eq_or_lt with h1 | h1
  · rw [← h1, div_zero]; exact h0
  · exact (div_le_iff₀ h1).2 (h.cost hc hℓ h0 hP b)

theorem Dual.bound {ho : IsOrientation G tl hd} {P : (E(G) → ℝ) →ₗ[ℝ] (E(G) → ℝ)} {Q : zeroSumDemands G →ₗ[ℝ] (E(G) → ℝ)} (h : Dual ho P Q)
    (hc : IsConn G) (hℓ : ∀ e ∈ E(G), 0 < ℓ e) : 0 ≤ routingRatio ℓ tl hd Q ∧
      ∀ x, InBall (eLen G ℓ) x → ∀ e, |P x e| ≤ routingRatio ℓ tl hd Q * ℓ e := by
  classical
  obtain ⟨h0, hP⟩ := operatorNorm_bound P hℓ
  have hr0 : 0 ≤ routingRatio ℓ tl hd Q := Real.sSup_nonneg fun r ⟨b, _, hr⟩ =>
    hr ▸ div_nonneg (sumNorm_nonneg hℓ _) (routingCost_nonneg hℓ _)
  have hcost : ∀ b : zeroSumDemands G, sumNorm ℓ (Q b) ≤ routingRatio ℓ tl hd Q * routingCost ℓ tl hd b := by
    intro b
    by_cases hb : b = 0
    · subst hb
      rw [map_zero]
      have : sumNorm ℓ (0 : E(G) → ℝ) = 0 := by simp [sumNorm]
      rw [this]; exact mul_nonneg hr0 (routingCost_nonneg hℓ _)
    rcases (routingCost_nonneg (tl := tl) (hd := hd) hℓ (b : V(G) → ℝ)).eq_or_lt with h1 | h1
    · have := h.cost hc hℓ h0 hP b
      rw [← h1, mul_zero] at this ⊢; exact this
    · exact (div_le_iff₀ h1).1 (le_csSup ⟨_, h.ratio_le hc hℓ h0 hP⟩ ⟨b, hb, rfl⟩)
  refine ⟨hr0, fun x hx e => ?_⟩
  have h1 := h x (Pi.single e 1)
  have h2 : ∑ f, P x f * (Pi.single e 1 : E(G) → ℝ) f = P x e := by simp [Pi.single_apply]
  rw [h2] at h1
  rw [h1]
  calc |∑ f, x f * Q (bd ho (Pi.single e 1)) f| ≤ ∑ f, |x f * Q (bd ho (Pi.single e 1)) f| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ sumNorm ℓ (Q (bd ho (Pi.single e 1))) := Finset.sum_le_sum fun f _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hx f) (abs_nonneg _)
    _ ≤ _ := hcost _
    _ ≤ routingRatio ℓ tl hd Q * ℓ e := mul_le_mul_of_nonneg_left (csInf_le ⟨0, fun _ ⟨f, _, hr⟩ => hr ▸ sumNorm_nonneg hℓ f⟩
        ⟨Pi.single e 1, rfl, by simp [sumNorm, Pi.single_apply, apply_ite abs]⟩) hr0

/-- The projection of a routing. -/
theorem exists_projection (ho : IsOrientation G tl hd) (hc : IsConn G) {Q : zeroSumDemands G →ₗ[ℝ] (E(G) → ℝ)}
    (hQ : IsLinearRouting tl hd Q) : ∃ P, IsGradientProjection tl hd P ∧ Dual ho P Q := by
  classical
  let P : (E(G) → ℝ) →ₗ[ℝ] (E(G) → ℝ) := LinearMap.pi fun e => ∑ f, Q (bd ho (Pi.single e 1)) f • LinearMap.proj f
  have hP : ∀ x e, P x e = ∑ f, x f * Q (bd ho (Pi.single e 1)) f := fun x e => by
    simp only [P, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun f _ => mul_comm _ _
  have hD : Dual ho P Q := by
    intro x f
    have h1 : bd ho f = ∑ e, f e • bd ho (Pi.single e 1) := by
      conv_lhs => rw [← Finset.univ_sum_single f]
      rw [map_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
    rw [h1, map_sum]
    simp only [hP, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring
  refine ⟨P, gradientProjection_iff.2 ⟨fun x => ?_, ?_⟩, hD⟩
  · obtain ⟨ρ, hρ⟩ := hc.1
    refine ⟨fun v => if h : v ∈ V(G) then ∑ f, x f * Q ⟨unitPair ρ v, unitPair_mem hρ h⟩ f else 0, fun e => ?_⟩
    beta_reduce
    rw [dite_eq_left (ho e).right_mem, dite_eq_left (ho e).left_mem, hP, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    have h1 : bd ho (Pi.single e 1) = ⟨unitPair ρ (hd e), unitPair_mem hρ (ho e).right_mem⟩ - ⟨unitPair ρ (tl e), unitPair_mem hρ (ho e).left_mem⟩ := by
      refine Subtype.ext ?_
      rw [bd_apply, incidence_single]
      ext z
      simp only [Submodule.coe_sub, Pi.sub_apply, unitPair]; ring
    rw [h1, map_sub, Pi.sub_apply]; ring
  · rintro x ⟨p, hp⟩
    ext e
    rw [hP]
    have h1 := incidence_pairing p ho (Q (bd ho (Pi.single e 1)))
    rw [hQ, bd_apply, incidence_pairing p ho] at h1
    simp only [hp]
    rw [← h1]; simp [Pi.single_apply]

/-- The routing of a projection. -/
theorem exists_routing (ho : IsOrientation G tl hd) (hc : IsConn G) {P : (E(G) → ℝ) →ₗ[ℝ] (E(G) → ℝ)}
    (hP : IsGradientProjection tl hd P) : ∃ Q, IsLinearRouting tl hd Q ∧ Dual ho P Q := by
  classical
  obtain ⟨h1, h2⟩ := gradientProjection_iff.1 hP
  obtain ⟨s, hs⟩ := (bd ho).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 (bd_surjective hc ho))
  have hs' : ∀ b, bd ho (s b) = b := fun b => LinearMap.congr_fun hs b
  let R : (E(G) → ℝ) →ₗ[ℝ] (E(G) → ℝ) := LinearMap.pi fun e => ∑ f, P (Pi.single e 1) f • LinearMap.proj f
  have hR : ∀ g e, R g e = ∑ f, P (Pi.single e 1) f * g f := fun g e => by
    simp only [R, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  have hker : ∀ g, bd ho g = 0 → R g = 0 := by
    intro g hg
    ext e
    obtain ⟨p, hp⟩ := h1 (Pi.single e 1)
    rw [hR]
    simp only [hp]
    rw [← incidence_pairing p ho, ← bd_apply ho, hg]; simp
  have hD : Dual ho P (R ∘ₗ s) := by
    intro x f
    have h3 : R (s (bd ho f)) = R f := by
      have := hker (s (bd ho f) - f) (by rw [map_sub, hs', sub_self])
      rwa [map_sub, sub_eq_zero] at this
    change _ = ∑ e, x e * R (s (bd ho f)) e
    rw [h3]
    simp only [hR]
    simp only [apply_eq_sum P x, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring
  refine ⟨R ∘ₗ s, fun b => ?_, hD⟩
  ext v
  have hsingle : ∀ g : V(G) → ℝ, ∑ w : V(G), (if (w : α) = v then (1 : ℝ) else 0) * g w = g v := fun g => by
    rw [Finset.sum_eq_single v]
    · simp
    · intro w _ hw; rw [ite_eq_right fun h => hw (Subtype.ext h), zero_mul]
    · simp
  have h3 := incidence_pairing (fun w => if w = (v : α) then 1 else 0) ho ((R ∘ₗ s) b)
  rw [hsingle] at h3
  have h4 := hD (fun e => (if hd e = (v : α) then 1 else 0) - (if tl e = (v : α) then 1 else 0)) (s b)
  rw [hs', h2 _ ⟨fun w => if w = (v : α) then 1 else 0, fun e => rfl⟩] at h4
  rw [h3, ← h4, ← incidence_pairing (fun w => if w = (v : α) then 1 else 0) ho, hsingle, ← bd_apply ho, hs']

/-- Part (IV), the routing identity. Let `G` be a connected graph with at least one edge and with positive edge lengths, and fix
any orientation of it. The least operator norm of a linear projection onto the gradient space is attained and equals
`λ(G, ℓ)`, whatever the orientation, and `λ(G, ℓ)` is also the least ratio of a linear oblivious routing, which is attained
too. -/
theorem routing_duality
    {α β : Type} (G : Graph α β) [Fintype V(G)] [Fintype E(G)] (ℓ : β → ℝ) (tl hd : E(G) → α) (hG : G.Loopless)
    (hc : IsConn G) (he : E(G).Nonempty) (hℓ : ∀ e ∈ E(G), 0 < ℓ e) (ho : IsOrientation G tl hd) :
    IsLeast {r : ℝ | ∃ P, IsGradientProjection tl hd P ∧ r = operatorNorm ℓ P} (projectionNorm G ℓ) ∧
    IsLeast {r : ℝ | ∃ Q, IsLinearRouting tl hd Q ∧ r = routingRatio ℓ tl hd Q} (projectionNorm G ℓ) := by
  have hlow : ∀ P, IsGradientProjection tl hd P → projectionNorm G ℓ ≤ operatorNorm ℓ P := fun P hP =>
    (projectionNorm_le_iff hG he hℓ ho).2 ⟨P, isProj_of_projection hP hℓ⟩
  have h1 := one_le_projectionNorm hG he hℓ
  obtain ⟨P, hP⟩ := (projectionNorm_le_iff hG he hℓ ho).1 le_rfl
  have hPg := gradientProjection_iff.2 ⟨hP.maps, hP.fix⟩
  have hPn := operatorNorm_le hℓ (by linarith) hP.bound
  have hlow' : ∀ Q, IsLinearRouting tl hd Q → projectionNorm G ℓ ≤ routingRatio ℓ tl hd Q := fun Q hQ => by
    obtain ⟨P', hP', hD⟩ := exists_projection ho hc hQ
    exact (hlow P' hP').trans (operatorNorm_le hℓ (hD.bound hc hℓ).1 (hD.bound hc hℓ).2)
  refine ⟨⟨⟨P, hPg, le_antisymm (hlow P hPg) hPn⟩, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨P', hP', rfl⟩; exact hlow P' hP'
  · obtain ⟨Q, hQ, hD⟩ := exists_routing ho hc hPg
    exact ⟨Q, hQ, le_antisymm (hlow' Q hQ) (Real.sSup_le (hD.ratio_le hc hℓ (by linarith) hP.bound) (by linarith))⟩
  · rintro _ ⟨Q, hQ, rfl⟩; exact hlow' Q hQ

end Norms

/-! ### Random spanning trees -/

/-- On a tree every function on the edges is a gradient. -/
theorem tree_potential {F : Set β} (hG : IsFiniteLoopless G) (hF : IsSpanningTree (G.restrict F) G) (ho : IsOrientation G tl hd) (x : E(G) → ℝ) :
    ∃ p : α → ℝ, ∀ e : E(G), (e : β) ∈ F → p (hd e) - p (tl e) = x e := by
  classical
  by_cases hE : IsEmpty β
  · exact ⟨0, fun e => (hE.false (e : β)).elim⟩
  rw [not_isEmpty_iff] at hE
  obtain ⟨ρ, hρ⟩ := hF.2.2.1.1
  obtain ⟨dep, par, pe, hr⟩ := exists_rooting hF.2.2.1 hρ
  -- the difference along the edge from a vertex to its parent
  let d : α → ℝ := fun v => if h : pe v ∈ E(G) then (if hd ⟨pe v, h⟩ = v then x ⟨pe v, h⟩ else -x ⟨pe v, h⟩) else 0
  let p : α → ℝ := (measure dep).wf.fix fun v ih => if h : v ∈ V(G.restrict F) ∧ v ≠ ρ then ih (par v) (hr v h.1 h.2).2 + d v else 0
  have hp : ∀ v ∈ V(G.restrict F), v ≠ ρ → p v = p (par v) + d v := fun v hv hvρ => by
    simp only [p]
    rw [WellFounded.fix_eq, dite_eq_left ⟨hv, hvρ⟩]
  refine ⟨p, fun e he => ?_⟩
  have heT : (e : β) ∈ E(G.restrict F) := Graph.IsLink.edge_mem (⟨he, ho e⟩ : (G.restrict F).IsLink e _ _)
  obtain ⟨v, hv, hvρ, hve⟩ := pointer_surj (hG.mono hF.1) hF.2.2.2 hρ hr e heT
  have hl : G.IsLink e v (par v) := hve ▸ (hr v hv hvρ).1.2
  have hpe : pe v ∈ E(G) := hve ▸ e.2
  have hpe' : (⟨pe v, hpe⟩ : E(G)) = e := Subtype.ext hve
  have hdv : d v = if hd e = v then x e else -x e := by
    simp only [d]; rw [dite_eq_left hpe, hpe']
  have hne := hG.ne hl
  rcases (ho e).eq_and_eq_or_eq_and_eq hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, hp v hv hvρ, hdv, h2, ite_eq_right hne.symm]; ring
  · rw [h1, h2, hp v hv hvρ, hdv, h2, ite_eq_left rfl]; ring

/-- Lemma 7.1: a random spanning tree with stretch at most `M` gives a projection of norm at most `M`. -/
theorem proj_of_str {M : ℝ} (hG : IsFiniteLoopless G) (ho : IsOrientation G tl hd) (h : Str G ℓ M) :
    Proj (grad tl hd) (eLen G ℓ) M := by
  classical
  obtain ⟨μ, hμ, hM⟩ := h
  -- a potential that depends linearly on the values on the edges of the tree
  have hs : ∀ F : Set β, IsSpanningTree (G.restrict F) G → ∃ s : (E(G) → ℝ) →ₗ[ℝ] (α → ℝ), ∀ x, ∀ e : E(G), (e : β) ∈ F → s x (hd e) - s x (tl e) = x e := by
    intro F hF
    let D : (α → ℝ) →ₗ[ℝ] ({e : E(G) // (e : β) ∈ F} → ℝ) := LinearMap.pi fun e =>
      (LinearMap.proj (hd e.1) : (α → ℝ) →ₗ[ℝ] ℝ) - LinearMap.proj (tl e.1)
    have hD : Function.Surjective D := fun y => by
      obtain ⟨p, hp⟩ := tree_potential hG hF ho fun e => if h : (e : β) ∈ F then y ⟨e, h⟩ else 0
      refine ⟨p, funext fun e => ?_⟩
      have := hp e.1 e.2
      rw [dite_eq_left e.2] at this
      exact this
    obtain ⟨s, hs⟩ := D.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hD)
    refine ⟨s ∘ₗ LinearMap.pi fun e => LinearMap.proj e.1, fun x e he => ?_⟩
    exact congrFun (LinearMap.congr_fun hs fun e => x e.1) ⟨e, he⟩
  choose! s hs using hs
  -- along a walk of the tree
  have hwalk : ∀ F, IsSpanningTree (G.restrict F) G → ∀ x B, (∀ e : E(G), |x e| ≤ B * ℓ e) → ∀ (p : List (β × α)) (u v : α), IsWalk (G.restrict F) u p v →
      |s F x v - s F x u| ≤ B * walkLength ℓ p := by
    intro F hF x B hx p
    induction p with
    | nil => rintro u v ⟨-, rfl⟩; simp [walkLength]
    | cons a p ih =>
      rintro u v ⟨hl, hp⟩
      have h1 := ih a.2 v hp
      have h2 : |s F x a.2 - s F x u| ≤ B * ℓ a.1 := by
        have h3 := hs F hF x ⟨a.1, hl.2.edge_mem⟩ hl.1
        have h4 := hx ⟨a.1, hl.2.edge_mem⟩
        rcases (ho ⟨a.1, hl.2.edge_mem⟩).eq_and_eq_or_eq_and_eq hl.2 with ⟨h, h'⟩ | ⟨h, h'⟩
        · rw [h, h'] at h3; rw [h3]; exact h4
        · rw [h, h'] at h3; rw [abs_sub_comm, h3]; exact h4
      rw [walkLength_cons, mul_add]
      have h5 : s F x v - s F x u = (s F x v - s F x a.2) + (s F x a.2 - s F x u) := by ring
      rw [h5]
      exact (abs_add_le _ _).trans (by linarith)
  let P : (E(G) → ℝ) →ₗ[ℝ] (E(G) → ℝ) :=
    { toFun := fun x e => μ.E fun F => s F x (hd e) - s F x (tl e)
      map_add' := fun x y => funext fun e => by
        rw [Pi.add_apply, ← Law.E_add]
        congr 1; funext F; rw [map_add, Pi.add_apply, Pi.add_apply]; ring
      map_smul' := fun a x => funext fun e => by
        rw [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, ← Law.E_mul]
        congr 1; funext F; rw [map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring }
  have hP : ∀ x e, P x e = μ.E fun F => s F x (hd e) - s F x (tl e) := fun _ _ => rfl
  refine ⟨P, fun x => ⟨fun v => μ.E fun F => s F x v, fun e => by rw [hP, Law.E_sub]⟩, ?_, fun x hx e => ?_⟩
  · rintro x ⟨p, hp⟩
    ext e
    rw [hP]
    refine (Law.E_congr hμ fun F hF => ?_).trans (μ.E_const _)
    -- the potential of the tree differs from `p` by a constant
    have h1 : ∀ (q : List (β × α)) (u v : α), IsWalk (G.restrict F) u q v → s F x v - s F x u = p v - p u := by
      intro q
      induction q with
      | nil => rintro u v ⟨-, rfl⟩; ring
      | cons a q ih =>
        rintro u v ⟨hl, hq⟩
        have h2 := ih a.2 v hq
        have h3 := hs F hF x ⟨a.1, hl.2.edge_mem⟩ hl.1
        rw [hp] at h3
        rcases (ho ⟨a.1, hl.2.edge_mem⟩).eq_and_eq_or_eq_and_eq hl.2 with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h'] at h3 <;> linarith
    obtain ⟨q, hq⟩ := hF.2.2.1.2 (tl e) (hF.2.1 ▸ (ho e).left_mem) (hd e) (hF.2.1 ▸ (ho e).right_mem)
    rw [h1 q _ _ hq, hp]
  · rw [hP]
    have h1 : ∀ F, IsSpanningTree (G.restrict F) G → |s F x (hd e) - s F x (tl e)| ≤ pathDist (G.restrict F) ℓ (tl e) (hd e) := by
      intro F hF
      refine le_pathDist (hF.2.2.1.2 (tl e) (hF.2.1 ▸ (ho e).left_mem) (hd e) (hF.2.1 ▸ (ho e).right_mem)) fun q hq => ?_
      have := hwalk F hF x 1 (fun e => by simpa using hx e) q _ _ hq
      simpa using this
    have h2 := hM e _ _ (ho e)
    rw [abs_le]
    constructor
    · have h3 : -(μ.E fun F => pathDist (G.restrict F) ℓ (tl e) (hd e)) ≤ μ.E fun F => s F x (hd e) - s F x (tl e) := by
        have h4 : -(μ.E fun F => pathDist (G.restrict F) ℓ (tl e) (hd e)) = μ.E fun F => -1 * pathDist (G.restrict F) ℓ (tl e) (hd e) := by
          rw [Law.E_mul]; ring
        rw [h4]
        exact Law.E_mono hμ fun F hF => by have := (abs_le.1 (h1 F hF)).1; linarith
      linarith
    · exact (Law.E_mono hμ fun F hF => (abs_le.1 (h1 F hF)).2).trans h2

theorem projectionNorm_le_treeStretch (hG : IsFiniteLoopless G) (hc : IsConn G) (he : E(G).Nonempty) (hℓ : ∀ e ∈ E(G), 0 < ℓ e) :
    projectionNorm G ℓ ≤ treeStretch G ℓ := by
  have : Fintype E(G) := hG.2.1.fintype
  obtain ⟨tl, hd, ho⟩ := exists_orientation G
  refine le_of_forall_pos_le_add fun η hη => ?_
  exact (projectionNorm_le_iff hG.2.2 he hℓ ho).2 (proj_of_str hG ho (str_of_treeStretch_lt hG hc hℓ (by linarith)))

/-- The supremum `λ*(G)` is a real number. -/
theorem exists_projectionNormSup (hG : IsFiniteLoopless G) (hc : IsConn G) (he : E(G).Nonempty) :
    ∃ r : ℝ, 1 ≤ r ∧ projectionNormSup G = r ∧ (∀ ℓ : β → ℝ, (∀ e ∈ E(G), 0 < ℓ e) → projectionNorm G ℓ ≤ r) ∧
      ∀ r' < r, ∃ ℓ : β → ℝ, (∀ e ∈ E(G), 0 < ℓ e) ∧ r' < projectionNorm G ℓ := by
  have : Fintype E(G) := hG.2.1.fintype
  obtain ⟨t, -, -, ht⟩ := exists_treeStretchSup hG hc
  let A : Set ℝ := {r | ∃ ℓ : β → ℝ, (∀ e ∈ E(G), 0 < ℓ e) ∧ r = projectionNorm G ℓ}
  have hA : BddAbove A := ⟨t, fun r ⟨ℓ, hℓ, hr⟩ => hr ▸ (projectionNorm_le_treeStretch hG hc he hℓ).trans (ht ℓ hℓ)⟩
  have hne : A.Nonempty := ⟨_, fun _ => 1, fun _ _ => one_pos, rfl⟩
  have hle : ∀ ℓ : β → ℝ, (∀ e ∈ E(G), 0 < ℓ e) → projectionNorm G ℓ ≤ sSup A := fun ℓ hℓ => le_csSup hA ⟨ℓ, hℓ, rfl⟩
  have hlt : ∀ r' < sSup A, ∃ ℓ : β → ℝ, (∀ e ∈ E(G), 0 < ℓ e) ∧ r' < projectionNorm G ℓ := fun r' hr' => by
    obtain ⟨_, ⟨ℓ, hℓ, rfl⟩, h⟩ := exists_lt_of_lt_csSup hne hr'
    exact ⟨ℓ, hℓ, h⟩
  refine ⟨sSup A, (one_le_projectionNorm (ℓ := fun _ => 1) hG.2.2 he fun _ _ => one_pos).trans (hle _ fun _ _ => one_pos), ?_, hle, hlt⟩
  refine le_antisymm (iSup₂_le fun ℓ hℓ => EReal.coe_le_coe_iff.2 (hle ℓ hℓ)) ?_
  refine EReal.le_of_forall_lt_iff_le.1 fun z hz => EReal.coe_le_coe_iff.2 (csSup_le hne ?_)
  rintro _ ⟨ℓ, hℓ, rfl⟩
  have h1 : (projectionNorm G ℓ : EReal) ≤ projectionNormSup G := le_iSup₂ (f := fun (ℓ : β → ℝ) (_ : ∀ e ∈ E(G), 0 < ℓ e) => (projectionNorm G ℓ : EReal)) ℓ hℓ
  exact (EReal.coe_lt_coe_iff.1 (h1.trans_lt hz)).le

theorem projectionNormSup_le_treeStretchSup (hG : IsFiniteLoopless G) (hc : IsConn G) (he : E(G).Nonempty) :
    projectionNormSup G ≤ treeStretchSup G :=
  iSup₂_mono fun _ hℓ => EReal.coe_le_coe_iff.2 (projectionNorm_le_treeStretch hG hc he hℓ)

end SpanningTreesIsometricSubgraphsNetwork
