/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import SpanningTreesIsometricSubgraphsNetwork.GraphProjections
public import SpanningTreesIsometricSubgraphsNetwork.StretchMinor

/-!
# Projections and minors

This file belongs to Section 7 of the written proof. If `c ≥ 0` and for all positive
edge lengths of a finite connected graph there is a projection of norm at most `c` onto the gradients, then `proj_minor` gives the same
for all positive edge lengths of each connected loopless minor (Lemma 7.3 (ii)): all minor operations are made at once. The edges inside the branch sets get a tiny
length, the superfluous edges get a huge length, and a limit point of the resulting maps is the projection for the minor.
`Proj.of_functionals` changes the edges but not the potentials; it covers loops and parallel edges (Lemma 7.3 (i)).
-/

@[expose] public section

open scoped Graph

noncomputable section

namespace SpanningTreesIsometricSubgraphsNetwork

variable {ι κ V V' : Type}

/-- Projections onto gradient spaces with the same potentials: every edge of one side is a functional on the edges of the other
side. -/
theorem Proj.of_functionals {t h : ι → V} {t' h' : κ → V} {ℓ : ι → ℝ} {ℓ' : κ → ℝ} {c : ℝ} (hP : Proj (grad t h) ℓ c) (hc : 0 ≤ c)
    (hA : ∀ k, ∃ F : (ι → ℝ) →ₗ[ℝ] ℝ, (∀ p : V → ℝ, F (fun e => p (h e) - p (t e)) = p (h' k) - p (t' k)) ∧ ∀ x, InBall ℓ x → |F x| ≤ ℓ' k)
    (hB : ∀ e, ∃ F : (κ → ℝ) →ₗ[ℝ] ℝ, (∀ p : V → ℝ, F (fun k => p (h' k) - p (t' k)) = p (h e) - p (t e)) ∧ ∀ y, InBall ℓ' y → |F y| ≤ ℓ e) :
    Proj (grad t' h') ℓ' c := by
  choose A hA hA' using hA
  choose B hB hB' using hB
  have h1 : ∀ p : V → ℝ, LinearMap.pi A (fun e => p (h e) - p (t e)) = fun k => p (h' k) - p (t' k) := fun p => funext fun k => hA k p
  have h2 : ∀ p : V → ℝ, LinearMap.pi B (fun k => p (h' k) - p (t' k)) = fun e => p (h e) - p (t e) := fun p => funext fun e => hB e p
  have h3 := hP.transfer (W' := grad t' h') (ℓ' := ℓ') (LinearMap.pi A) (LinearMap.pi B) ?_ ?_ ?_ (a := 1) (b := 1) hc zero_le_one
    (fun x hx k => by rw [one_mul]; exact hA' k x hx) (fun y hy e => by rw [one_mul]; exact hB' e y hy)
  · simpa using h3
  · rintro x ⟨p, hp⟩
    obtain rfl : x = _ := funext hp
    rw [h1]; exact ⟨p, fun _ => rfl⟩
  · rintro x ⟨p, hp⟩
    obtain rfl : x = _ := funext hp
    rw [h2]; exact ⟨p, fun _ => rfl⟩
  · rintro x ⟨p, hp⟩
    obtain rfl : x = _ := funext hp
    rw [h2, h1]

/-- Potentials may be restricted to a set that contains the ends of all edges. -/
theorem grad_injective {t h : ι → V} {i : V → V'} (hi : Function.Injective i) : grad (fun e => i (t e)) (fun e => i (h e)) = grad t h := by
  ext x
  constructor
  · rintro ⟨p, hp⟩; exact ⟨p ∘ i, hp⟩
  · rintro ⟨p, hp⟩
    exact ⟨Function.extend i p 0, fun e => by rw [hi.extend_apply, hi.extend_apply]; exact hp e⟩

/-- The limit argument of Lemma 7.3 for a contraction `π` of the vertices with the section `s` and representing edges `φ`. -/
theorem proj_minor_abs [Fintype ι] [Fintype κ] {t h : ι → V} {t' h' : κ → V'} {π : V → V'} {s : V' → V} {φ : κ → ι} {c : ℝ}
    (hφ : Function.Injective φ) (ht : ∀ e, t' e = π (t (φ e))) (hh : ∀ e, h' e = π (h (φ e))) (hne : ∀ e, t' e ≠ h' e) (hc : 0 ≤ c)
    (hG : ∀ ℓ : ι → ℝ, (∀ f, 0 < ℓ f) → Proj (grad t h) ℓ c) {ℓ' : κ → ℝ} (hℓ' : ∀ e, 0 < ℓ' e)
    (hD : ∀ f, ∃ D : ℝ, ∀ p : V' → ℝ, (∀ e, |p (h' e) - p (t' e)| ≤ ℓ' e) → |p (π (h f)) - p (π (t f))| ≤ D)
    (hS : ∀ e, ∃ D : ℝ, ∀ (q : V → ℝ) (B : ℝ), 0 ≤ B → (∀ f, π (t f) = π (h f) → |q (h f) - q (t f)| ≤ B) →
      |q (h (φ e)) - q (s (h' e))| ≤ D * B ∧ |q (t (φ e)) - q (s (t' e))| ≤ D * B) :
    Proj (grad t' h') ℓ' c := by
  classical
  choose D₁ hD₁ using hD
  choose D₂ hD₂ using hS
  let D : ℝ := 1 + ∑ f, |D₁ f|
  let D' : ℝ := 1 + ∑ e, |D₂ e|
  have hD0 : 0 < D := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hD0' : 0 < D' := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hDle : ∀ f, D₁ f ≤ D := fun f => by
    have := Finset.single_le_sum (f := fun f => |D₁ f|) (fun _ _ => abs_nonneg _) (Finset.mem_univ f)
    linarith [le_abs_self (D₁ f)]
  have hDle' : ∀ e, D₂ e ≤ D' := fun f => by
    have := Finset.single_le_sum (f := fun f => |D₂ f|) (fun _ _ => abs_nonneg _) (Finset.mem_univ f)
    linarith [le_abs_self (D₂ f)]
  let Λ : ℝ := ∑ e, ℓ' e
  have hΛ : ∀ e, ℓ' e ≤ Λ := fun e => Finset.single_le_sum (f := ℓ') (fun e _ => (hℓ' e).le) (Finset.mem_univ e)
  have hΛ0 : 0 ≤ Λ := Finset.sum_nonneg fun e _ => (hℓ' e).le
  refine proj_of_approx hℓ' fun η hη => ?_
  let δ : ℝ := η / (2 * D' * c + 1)
  have hδ : 0 < δ := div_pos hη (by positivity)
  let L : ℝ := c * D * Λ / η + 1
  have hL : 0 < L := by positivity
  let ℓ : ι → ℝ := fun f => if hf : ∃ e, φ e = f then ℓ' hf.choose else if π (t f) = π (h f) then δ else L
  have hℓφ : ∀ e, ℓ (φ e) = ℓ' e := fun e => by
    have he : ∃ e', φ e' = φ e := ⟨e, rfl⟩
    simp only [ℓ, he, dite_true]
    rw [hφ he.choose_spec]
  have hℓδ : ∀ f, π (t f) = π (h f) → ℓ f = δ := fun f hf => by
    have he : ¬ ∃ e, φ e = f := fun ⟨e, he⟩ => hne e (by rw [ht, hh, he, hf])
    simp only [ℓ, he, dite_false, hf, ite_true]
  have hℓL : ∀ f, π (t f) ≠ π (h f) → (¬ ∃ e, φ e = f) → ℓ f = L := fun f hf he => by
    simp only [ℓ, he, dite_false, hf, ite_false]
  have hℓ : ∀ f, 0 < ℓ f := fun f => by
    by_cases he : ∃ e, φ e = f
    · obtain ⟨e, rfl⟩ := he; rw [hℓφ]; exact hℓ' e
    · by_cases hf : π (t f) = π (h f)
      · rw [hℓδ f hf]; exact hδ
      · rw [hℓL f hf he]; exact hL
  obtain ⟨P, hP⟩ := hG ℓ hℓ
  -- extension by zero
  let X : (κ → ℝ) →ₗ[ℝ] (ι → ℝ) := LinearMap.pi fun f => if hf : ∃ e, φ e = f then LinearMap.proj hf.choose else 0
  have hXφ : ∀ x e, X x (φ e) = x e := fun x e => by
    have he : ∃ e', φ e' = φ e := ⟨e, rfl⟩
    simp only [X, LinearMap.pi_apply, he, dite_true, LinearMap.proj_apply]
    rw [hφ he.choose_spec]
  have hX0 : ∀ x f, (¬ ∃ e, φ e = f) → X x f = 0 := fun x f he => by
    simp only [X, LinearMap.pi_apply, he, dite_false, LinearMap.zero_apply]
  have hXb : ∀ x, InBall ℓ' x → InBall ℓ (X x) := fun x hx f => by
    by_cases he : ∃ e, φ e = f
    · obtain ⟨e, rfl⟩ := he; rw [hXφ, hℓφ]; exact hx e
    · rw [hX0 x f he, abs_zero]; exact (hℓ f).le
  refine ⟨LinearMap.pi fun e => LinearMap.proj (φ e) ∘ₗ P ∘ₗ X, fun x hx => ?_, fun x hx hxb e => ?_, fun x hx e => ?_⟩
  · obtain ⟨q, hq⟩ := hP.maps (X x)
    refine ⟨fun e => q (s (h' e)) - q (s (t' e)), ⟨q ∘ s, fun e => rfl⟩, fun e => ?_⟩
    obtain ⟨h1, h2⟩ := hD₂ e q (c * δ) (by positivity) fun f hf => by
      rw [← hq, ← hℓδ f hf]; exact hP.bound _ (hXb x hx) f
    change |P (X x) (φ e) - _| ≤ η
    rw [hq]
    have h3 : D₂ e * (c * δ) ≤ D' * (c * δ) := mul_le_mul_of_nonneg_right (hDle' e) (by positivity)
    have h4 : 2 * (D' * (c * δ)) ≤ η := by
      have : 2 * (D' * (c * δ)) = 2 * D' * c / (2 * D' * c + 1) * η := by simp only [δ]; ring
      rw [this]
      refine mul_le_of_le_one_left hη.le ((div_le_one (by positivity)).2 (by linarith))
    have h5 : q (h (φ e)) - q (t (φ e)) - (q (s (h' e)) - q (s (t' e))) = (q (h (φ e)) - q (s (h' e))) - (q (t (φ e)) - q (s (t' e))) := by ring
    rw [h5]
    exact (abs_sub _ _).trans (by linarith)
  · obtain ⟨p, hp⟩ := hx
    let y : ι → ℝ := fun f => p (π (h f)) - p (π (t f))
    have hy : P y = y := hP.fix y ⟨p ∘ π, fun f => rfl⟩
    have hyφ : ∀ e, y (φ e) = x e := fun e => by rw [hp, ht, hh]
    have hr : ∀ f, |(X x - y) f| ≤ D / L * ℓ f := by
      intro f
      rw [Pi.sub_apply]
      by_cases he : ∃ e, φ e = f
      · obtain ⟨e, rfl⟩ := he
        rw [hXφ, hyφ, sub_self, abs_zero]; exact mul_nonneg (div_nonneg hD0.le hL.le) (hℓ _).le
      · rw [hX0 x f he, zero_sub, abs_neg]
        by_cases hf : π (t f) = π (h f)
        · simp only [y]; rw [hf, sub_self, abs_zero]; exact mul_nonneg (div_nonneg hD0.le hL.le) (hℓ _).le
        · rw [hℓL f hf he, div_mul_cancel₀ _ hL.ne']
          exact (hD₁ f p fun e => by rw [← hp]; exact hxb e).trans (hDle f)
    have h1 := hP.scale (div_nonneg hD0.le hL.le) hr (φ e)
    rw [map_sub, hy, Pi.sub_apply, hyφ, hℓφ] at h1
    refine h1.trans ?_
    calc c * (D / L) * ℓ' e ≤ c * (D / L) * Λ := mul_le_mul_of_nonneg_left (hΛ e) (by positivity)
      _ = c * D * Λ / L := by ring
      _ ≤ η := by
        rw [div_le_iff₀ hL]
        have h2 : η * L = c * D * Λ + η := by
          change η * (c * D * Λ / η + 1) = _
          generalize c * D * Λ = a
          field_simp
        rw [h2]; linarith
  · have h1 := hP.bound _ (hXb x hx) (φ e)
    rw [hℓφ] at h1
    refine le_trans h1 (mul_le_mul_of_nonneg_right (by linarith) (hℓ' e).le)

variable {α β α' β' : Type} {G : Graph α β} {Z : Graph α' β'} {c : ℝ}

/-- Along a walk of length `n` a potential changes by at most `n` times the bound for the edges. -/
theorem walk_bound {x y : α} (h : Reach G x y) : ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : α → ℝ) (B : ℝ), 0 ≤ B → (∀ f a b, G.IsLink f a b → |q b - q a| ≤ B) →
    |q y - q x| ≤ D * B := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p.length, Nat.cast_nonneg _, fun q B hB hq => ?_⟩
  induction p generalizing x with
  | nil => obtain ⟨-, rfl⟩ := hp; simp
  | cons a p ih =>
    have h1 := ih hp.2
    have h2 := hq _ _ _ hp.1
    have h3 : q y - q x = (q y - q a.2) + (q a.2 - q x) := by ring
    rw [h3, List.length_cons]
    refine (abs_add_le _ _).trans ?_
    push_cast
    linarith

/-- Lemma 7.3: a bound for all lengths on a connected graph is a bound for all lengths on its connected minors. -/
theorem proj_minor (hV : V(G).Finite) (hE : E(G).Finite) (hGc : IsConn G) (hZ : IsFiniteLoopless Z) (hZc : IsConn Z) (hm : IsMinor Z G)
    {tl hd : E(G) → α} (ho : IsOrientation G tl hd) (hc : 0 ≤ c) (h : ∀ ℓ : E(G) → ℝ, (∀ e, 0 < ℓ e) → Proj (grad tl hd) ℓ c)
    {tl' hd' : E(Z) → α'} (ho' : IsOrientation Z tl' hd') {ℓ' : E(Z) → ℝ} (hℓ' : ∀ e, 0 < ℓ' e) : Proj (grad tl' hd') ℓ' c := by
  classical
  have : Fintype E(G) := hE.fintype
  have : Fintype E(Z) := hZ.2.1.fintype
  obtain ⟨-, S₀, φ, hS₀, -⟩ := isMinor_iff.1 hm
  obtain ⟨S, hS, hcov⟩ := exists_spanning_model hV hGc hZc.1 _ S₀ hS₀ le_rfl
  obtain ⟨z₀, hz₀⟩ := hZc.1
  let π : α → α' := fun v => if hv : ∃ z ∈ V(Z), v ∈ S z then hv.choose else z₀
  have hπ : ∀ {v z}, z ∈ V(Z) → v ∈ S z → π v = z := fun {v z} hz hv => by
    have h1 : ∃ z ∈ V(Z), v ∈ S z := ⟨z, hz, hv⟩
    simp only [π, h1, dite_true]
    exact hS.uniq h1.choose_spec.1 hz h1.choose_spec.2 hv
  have hπ' : ∀ {v}, v ∈ V(G) → π v ∈ V(Z) ∧ v ∈ S (π v) := fun {v} hv => by
    obtain ⟨z, hz, hvz⟩ := hcov v hv
    rw [hπ hz hvz]; exact ⟨hz, hvz⟩
  let s : α' → α := fun z => if hz : z ∈ V(Z) then (hS.nonempty hz).some else (hS.nonempty hz₀).some
  have hs : ∀ {z}, z ∈ V(Z) → s z ∈ S z := fun {z} hz => by simp only [s, hz, dite_true]; exact (hS.nonempty hz).some_mem
  have hφE : ∀ e, φ e ∈ E(G) := fun e => by
    obtain ⟨a, b, hab⟩ := Graph.exists_isLink_of_mem_edgeSet e.2
    obtain ⟨x, -, y, -, hl⟩ := hS.link e a b hab
    exact hl.edge_mem
  let φ' : E(Z) → E(G) := fun e => ⟨φ e, hφE e⟩
  -- the orientation that comes from `G`
  have ho2 : IsOrientation Z (fun e => π (tl (φ' e))) fun e => π (hd (φ' e)) := fun e => by
    obtain ⟨a, b, hab⟩ := Graph.exists_isLink_of_mem_edgeSet e.2
    obtain ⟨x, hx, y, hy, hl⟩ := hS.link e a b hab
    rcases (ho (φ' e)).eq_and_eq_or_eq_and_eq hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · dsimp only; rw [h1, h2, hπ hab.left_mem hx, hπ hab.right_mem hy]; exact hab
    · dsimp only; rw [h1, h2, hπ hab.left_mem hx, hπ hab.right_mem hy]; exact hab.symm
  refine Proj.reorient ?_ hc (ho2.compare ho')
  refine proj_minor_abs (π := π) (s := s) (φ := φ') (fun e f hef => hS.inj (congrArg Subtype.val hef)) (fun _ => rfl) (fun _ => rfl)
    (fun e => hZ.ne (ho2 e)) hc h hℓ' (fun f => ?_) fun e => ?_
  · obtain ⟨D, hD0, hD⟩ := walk_bound (hZc.reach (hπ' (ho f).left_mem).1 (hπ' (ho f).right_mem).1)
    refine ⟨D * ∑ e, ℓ' e, fun p hp => hD p _ (Finset.sum_nonneg fun e _ => (hℓ' e).le) fun g a b hg => ?_⟩
    have h1 := (hp ⟨g, hg.edge_mem⟩).trans (Finset.single_le_sum (f := ℓ') (fun e _ => (hℓ' e).le) (Finset.mem_univ _))
    rcases (ho2 ⟨g, hg.edge_mem⟩).eq_and_eq_or_eq_and_eq hg with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> beta_reduce at h2 h3
    · rw [h2, h3] at h1; exact h1
    · rw [h2, h3, abs_sub_comm] at h1; exact h1
  · have key : ∀ v ∈ V(G), ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : α → ℝ) (B : ℝ), 0 ≤ B → (∀ f, π (tl f) = π (hd f) → |q (hd f) - q (tl f)| ≤ B) →
        |q v - q (s (π v))| ≤ D * B := by
      intro v hv
      obtain ⟨hz, hvz⟩ := hπ' hv
      obtain ⟨D, hD0, hD⟩ := walk_bound ((hS.conn _ hz).reach (hs hz) hvz)
      refine ⟨D, hD0, fun q B hB hq => hD q B hB fun f a b hf => ?_⟩
      have h1 := hq ⟨f, hf.1.edge_mem⟩
      rcases (ho ⟨f, hf.1.edge_mem⟩).eq_and_eq_or_eq_and_eq hf.1 with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · rw [h2, h3, hπ hz hf.2.1, hπ hz hf.2.2] at h1; exact h1 rfl
      · rw [h2, h3, hπ hz hf.2.1, hπ hz hf.2.2, abs_sub_comm] at h1; exact h1 rfl
    obtain ⟨D, hD0, hD⟩ := key _ (ho (φ' e)).right_mem
    obtain ⟨D', hD0', hD'⟩ := key _ (ho (φ' e)).left_mem
    refine ⟨D + D', fun q B hB hq => ⟨(hD q B hB hq).trans ?_, (hD' q B hB hq).trans ?_⟩⟩
    · exact mul_le_mul_of_nonneg_right (by linarith) hB
    · exact mul_le_mul_of_nonneg_right (by linarith) hB

/-- Lemma 7.3 for the numbers `λ*`. -/
theorem projectionNormSup_minor (hG : IsFiniteLoopless G) (hGc : IsConn G) (hZ : IsFiniteLoopless Z) (hZc : IsConn Z) (he : E(Z).Nonempty)
    (hm : IsMinor Z G) : projectionNormSup Z ≤ projectionNormSup G := by
  have : Fintype E(G) := hG.2.1.fintype
  have : Fintype E(Z) := hZ.2.1.fintype
  have heG : E(G).Nonempty := by
    obtain ⟨-, S, φ, hS, -⟩ := isMinor_iff.1 hm
    obtain ⟨e, he⟩ := he
    obtain ⟨a, b, hab⟩ := Graph.exists_isLink_of_mem_edgeSet he
    obtain ⟨x, -, y, -, hl⟩ := hS.link ⟨e, he⟩ a b hab
    exact ⟨_, hl.edge_mem⟩
  obtain ⟨tl, hd, ho⟩ := exists_orientation G
  obtain ⟨tl', hd', ho'⟩ := exists_orientation Z
  obtain ⟨r, hr1, hr, hle, -⟩ := exists_projectionNormSup hG hGc heG
  rw [hr]
  refine iSup₂_le fun ℓ hℓ => EReal.coe_le_coe_iff.2 ?_
  refine (projectionNorm_le_iff hZ.2.2 he hℓ ho').2 (proj_minor hG.1 hG.2.1 hGc hZ hZc hm ho (by linarith) (fun ℓ₁ hℓ₁ => ?_) ho' fun e => hℓ e e.2)
  classical
  let ℓ₂ : β → ℝ := fun e => if h : e ∈ E(G) then ℓ₁ ⟨e, h⟩ else 1
  have h2 : ∀ e ∈ E(G), 0 < ℓ₂ e := fun e h => by simp only [ℓ₂, h, dite_true]; exact hℓ₁ _
  have h3 : eLen G ℓ₂ = ℓ₁ := funext fun e => by simp [eLen, ℓ₂]
  exact h3 ▸ (projectionNorm_le_iff hG.2.2 heG h2 ho).1 (hle ℓ₂ h2)

end SpanningTreesIsometricSubgraphsNetwork
