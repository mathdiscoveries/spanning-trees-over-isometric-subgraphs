/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import SpanningTreesIsometricSubgraphsNetwork.ProjectionMinors

/-!
# Subdivisions

Lemma 8.5 of the written proof. `SubData G' G` lists the vertices and edges along the replacements of the edges of `G`. For
loopless `G`, `isSubdivision_iff` shows that such data exist exactly when `IsSubdivision G' G` holds. `SubData.proj_down`
and `SubData.proj_up` compare the projections of a graph whose edge lengths are natural numbers with the projections of the
subdivision with unit lengths.
-/

@[expose] public section

open scoped Graph

noncomputable section

namespace SpanningTreesIsometricSubgraphsNetwork

variable {α β α' β' : Type}

/-- The paths of a subdivision with their positions: the path of `e` has `m e` edges `d e j`, `j < m e`, and the vertices `v e j`,
`j ≤ m e`. -/
structure SubData (G' : Graph α' β') (G : Graph α β) where
  ι : V(G) → α'
  m : E(G) → ℕ
  x : E(G) → V(G)
  y : E(G) → V(G)
  v : E(G) → ℕ → α'
  d : (e : E(G)) → Fin (m e) → β'
  inj : Function.Injective ι
  mem : ∀ z, ι z ∈ V(G')
  link : ∀ e : E(G), G.IsLink e (x e) (y e)
  pos : ∀ e, 0 < m e
  v_zero : ∀ e, v e 0 = ι (x e)
  v_last : ∀ e, v e (m e) = ι (y e)
  step : ∀ e (j : Fin (m e)), G'.IsLink (d e j) (v e j) (v e (j + 1))
  inner_new : ∀ e j, 0 < j → j < m e → ∀ z, v e j ≠ ι z
  inner_inj : ∀ e f i j, 0 < i → i < m e → 0 < j → j < m f → v e i = v f j → e = f ∧ i = j
  d_inj : ∀ e f i j, d e i = d f j → (⟨e, i⟩ : Σ e, Fin (m e)) = ⟨f, j⟩
  vert : ∀ u ∈ V(G'), (∃ z, u = ι z) ∨ ∃ e j, 0 < j ∧ j < m e ∧ u = v e j
  edge : ∀ a ∈ E(G'), ∃ e j, a = d e j

/-! ### Lists of steps and positions -/

theorem mem_inner {p : List (β × α)} {v : α} : v ∈ p.dropLast.map Prod.snd ↔ ∃ (j : ℕ) (h : j + 1 < p.length), v = (p[j]'(by omega)).2 := by
  rw [List.mem_map]
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hs
    rw [List.length_dropLast] at hj
    exact ⟨j, by omega, by rw [List.getElem_dropLast]⟩
  · rintro ⟨j, h, rfl⟩
    exact ⟨p[j]'(by omega), List.mem_iff_getElem.2 ⟨j, by rw [List.length_dropLast]; omega, by rw [List.getElem_dropLast]⟩, rfl⟩

theorem isWalk_ofFn {G : Graph α β} : ∀ (m : ℕ) (v : ℕ → α) (d : Fin m → β), v 0 ∈ V(G) → (∀ j : Fin m, G.IsLink (d j) (v j) (v (j + 1))) →
    IsWalk G (v 0) (List.ofFn fun j : Fin m => (d j, v (j + 1))) (v m) := by
  intro m
  induction m with
  | zero => intro v d h0 _; exact ⟨h0, rfl⟩
  | succ m ih =>
    intro v d h0 h
    rw [List.ofFn_succ]
    refine ⟨h 0, ?_⟩
    exact ih (fun j => v (j + 1)) (fun j => d j.succ) (h 0).right_mem fun j => h j.succ

/-- The vertex with number `j` of a walk. -/
def stop (a : α) (p : List (β × α)) (j : ℕ) : α := (walkSupport a p).getD j a

theorem stop_zero (a : α) (p : List (β × α)) : stop a p 0 = a := rfl

theorem stop_eq (a : α) (p : List (β × α)) {j : ℕ} (hj : j < (walkSupport a p).length) : stop a p j = (walkSupport a p)[j] := by
  rw [stop, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]

theorem length_support (a : α) (p : List (β × α)) : (walkSupport a p).length = p.length + 1 := by simp [walkSupport]

theorem stop_succ (a : α) (p : List (β × α)) {j : ℕ} (hj : j < p.length) : stop a p (j + 1) = p[j].2 := by
  rw [stop_eq _ _ (by rw [length_support]; omega)]
  simp [walkSupport]

theorem stop_cons (a : α) (s : β × α) (p : List (β × α)) {j : ℕ} (hj : j ≤ p.length) : stop a (s :: p) (j + 1) = stop s.2 p j := by
  rw [stop_eq _ _ (by rw [length_support, List.length_cons]; omega), stop_eq _ _ (by rw [length_support]; omega)]
  simp [walkSupport]

theorem stop_length (a : α) (p : List (β × α)) {G : Graph α β} {b : α} (h : IsWalk G a p b) : stop a p p.length = b := by
  induction p generalizing a with
  | nil => exact h.2
  | cons s p ih => rw [List.length_cons, stop_cons _ _ _ le_rfl]; exact ih _ h.2

theorem stop_link {G : Graph α β} {a b : α} {p : List (β × α)} (h : IsWalk G a p b) {j : ℕ} (hj : j < p.length) :
    G.IsLink p[j].1 (stop a p j) (stop a p (j + 1)) := by
  induction p generalizing a j with
  | nil => simp at hj
  | cons s p ih =>
    cases j with
    | zero => rw [stop_succ _ _ hj]; exact h.1
    | succ j =>
      have hj' : j < p.length := by simpa using hj
      rw [stop_cons _ _ _ hj'.le, stop_cons _ _ _ hj']
      exact ih h.2 hj'

theorem stop_inj {a : α} {p : List (β × α)} (h : (walkSupport a p).Nodup) {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length)
    (hij : stop a p i = stop a p j) : i = j := by
  have hl := length_support a p
  rw [stop_eq _ _ (by omega), stop_eq _ _ (by omega)] at hij
  exact (List.Nodup.getElem_inj_iff h).1 hij

variable {G' : Graph α' β'} {G : Graph α β}

theorem isSubdivision_iff (hG : G.Loopless) : IsSubdivision G' G ↔ Nonempty (SubData G' G) := by
  constructor
  · rintro ⟨ι, p, hinj, hp, h1, h2, h3, hV, hE⟩
    choose x y hxy hP using hp
    have hpos : ∀ e, 0 < (p e).length := fun e => by
      rw [List.length_pos_iff]; intro h0
      have := hP e; rw [h0] at this
      exact (hxy e).ne (congrArg Subtype.val (hinj this.1.2))
    have hin : ∀ e j, 0 < j → j < (p e).length → stop (ι (x e)) (p e) j ∈ (p e).dropLast.map Prod.snd := fun e j h0 hj => by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
      exact mem_inner.2 ⟨j, hj, stop_succ _ _ (by omega)⟩
    have hself : ∀ e (i j : ℕ) (hi : i < (p e).length) (hj : j < (p e).length), (p e)[i].1 = (p e)[j].1 → i = j := by
      intro e i j hi hj hij
      have l1 := stop_link (hP e).1 hi
      have l2 := stop_link (hP e).1 hj
      rw [hij] at l1
      rcases l1.eq_and_eq_or_eq_and_eq l2 with ⟨h4, -⟩ | ⟨h4, h5⟩
      · exact stop_inj (hP e).2 hi.le hj.le h4
      · have := stop_inj (hP e).2 hi.le hj h4
        have := stop_inj (hP e).2 hi hj.le h5
        omega
    refine ⟨⟨ι, fun e => (p e).length, x, y, fun e => stop (ι (x e)) (p e), fun e j => (p e)[j].1, hinj, fun z => ?_, hxy, hpos,
      fun e => stop_zero _ _, fun e => stop_length _ _ (hP e).1, fun e j => stop_link (hP e).1 j.2, fun e j h0 hj z hz => ?_,
      fun e f i j hi hi' hj hj' hij => ?_, fun e f i j hij => ?_, fun u hu => ?_, fun a ha => ?_⟩⟩
    · rw [hV]; exact Or.inl ⟨z, rfl⟩
    · exact h1 e _ (hin e j h0 hj) ⟨z, hz.symm⟩
    · obtain rfl : e = f := by
        by_contra hne
        exact h2 e f hne (hin e i hi hi') (hij ▸ hin f j hj hj')
      exact ⟨rfl, stop_inj (hP e).2 hi'.le hj'.le hij⟩
    · obtain rfl : e = f := by
        by_contra hne
        exact h3 e f hne (List.mem_map.2 ⟨_, List.getElem_mem i.2, rfl⟩) (List.mem_map.2 ⟨_, List.getElem_mem j.2, hij.symm⟩)
      rw [Fin.ext (hself e i j i.2 j.2 hij)]
    · rw [hV] at hu
      rcases hu with ⟨z, rfl⟩ | ⟨e, he⟩
      · exact Or.inl ⟨z, rfl⟩
      · obtain ⟨j, hj, rfl⟩ := mem_inner.1 he
        exact Or.inr ⟨e, j + 1, Nat.succ_pos _, hj, (stop_succ _ _ _).symm⟩
    · rw [hE] at ha
      obtain ⟨e, he⟩ := ha
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 he
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hs
      exact ⟨e, ⟨j, hj⟩, rfl⟩
  · rintro ⟨D⟩
    let p : E(G) → List (β' × α') := fun e => List.ofFn fun j : Fin (D.m e) => (D.d e j, D.v e (j + 1))
    have hlen : ∀ e, (p e).length = D.m e := fun e => List.length_ofFn
    have hin : ∀ e u, u ∈ (p e).dropLast.map Prod.snd ↔ ∃ j, 0 < j ∧ j < D.m e ∧ u = D.v e j := fun e u => by
      rw [mem_inner]
      constructor
      · rintro ⟨j, hj, rfl⟩
        rw [hlen] at hj
        exact ⟨j + 1, Nat.succ_pos _, hj, by simp [p]⟩
      · rintro ⟨j, h0, hj, rfl⟩
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
        exact ⟨j, by rw [hlen]; exact hj, by simp [p]⟩
    have hed : ∀ e a, a ∈ (p e).map Prod.fst ↔ ∃ j, a = D.d e j := fun e a => by
      simp only [p, List.map_ofFn, List.mem_ofFn, Function.comp_def, eq_comm]
    have hvinj : ∀ e i j, i ≤ D.m e → j ≤ D.m e → D.v e i = D.v e j → i = j := by
      intro e
      have hne : D.x e ≠ D.y e := fun h => (D.link e).ne (congrArg Subtype.val h)
      have key : ∀ i j, i < j → j ≤ D.m e → D.v e i ≠ D.v e j := by
        intro i j hij hj h
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · rcases hj.eq_or_lt with rfl | hj
          · rw [D.v_zero, D.v_last] at h; exact hne (D.inj h)
          · rw [D.v_zero] at h; exact D.inner_new e j hij hj _ h.symm
        · rcases hj.eq_or_lt with rfl | hj
          · rw [D.v_last] at h; exact D.inner_new e i hi hij _ h
          · exact hij.ne (D.inner_inj e e i j hi (hij.trans hj) (hi.trans hij) hj h).2
      intro i j hi hj h
      rcases lt_trichotomy i j with h1 | h1 | h1
      · exact absurd h (key i j h1 hj)
      · exact h1
      · exact absurd h.symm (key j i h1 hi)
    refine ⟨D.ι, p, D.inj, fun e => ⟨D.x e, D.y e, D.link e, ?_, ?_⟩, fun e u hu => ?_, fun e f hne u hu hu' => ?_, fun e f hne a ha ha' => ?_, ?_, ?_⟩
    · have := isWalk_ofFn (G := G') (D.m e) (D.v e) (D.d e) (by rw [D.v_zero]; exact D.mem _) (D.step e)
      rwa [D.v_zero, D.v_last] at this
    · have h1 : walkSupport (D.ι (D.x e)) (p e) = List.ofFn fun j : Fin (D.m e + 1) => D.v e j := by
        rw [List.ofFn_succ, walkSupport, ← D.v_zero]
        simp [p, List.map_ofFn, Function.comp_def]
      rw [h1, List.nodup_ofFn]
      exact fun i j hij => Fin.ext (hvinj e i j (by omega) (by omega) hij)
    · obtain ⟨j, h0, hj, rfl⟩ := (hin e u).1 hu
      rintro ⟨z, hz⟩; exact D.inner_new e j h0 hj z hz.symm
    · obtain ⟨j, h0, hj, rfl⟩ := (hin e u).1 hu
      obtain ⟨i, h0', hi, h⟩ := (hin f _).1 hu'
      exact hne (D.inner_inj e f j i h0 hj h0' hi h).1
    · obtain ⟨j, rfl⟩ := (hed e a).1 ha
      obtain ⟨i, h⟩ := (hed f _).1 ha'
      exact hne (congrArg Sigma.fst (D.d_inj e f j i h))
    · ext u
      constructor
      · intro hu
        rcases D.vert u hu with ⟨z, rfl⟩ | ⟨e, j, h0, hj, rfl⟩
        · exact Or.inl ⟨z, rfl⟩
        · exact Or.inr ⟨e, (hin e _).2 ⟨j, h0, hj, rfl⟩⟩
      · rintro (⟨z, rfl⟩ | ⟨e, he⟩)
        · exact D.mem z
        · obtain ⟨j, h0, hj, rfl⟩ := (hin e u).1 he
          exact (D.step e ⟨j, hj⟩).left_mem
    · ext a
      constructor
      · intro ha
        obtain ⟨e, j, rfl⟩ := D.edge a ha
        exact ⟨e, (hed e _).2 ⟨j, rfl⟩⟩
      · rintro ⟨e, he⟩
        obtain ⟨j, rfl⟩ := (hed e a).1 he
        exact (D.step e j).edge_mem

/-! ### Lemma 8.5 -/

namespace SubData

variable (D : SubData G' G)

/-- The edges of the subdivision by path and position. -/
abbrev K : Type := Σ e : E(G), Fin (D.m e)

/-- The gradients of the subdivision, with every path oriented from its start to its end. -/
def gradK : Submodule ℝ (D.K → ℝ) := grad (fun k => D.v k.1 k.2) fun k => D.v k.1 (k.2 + 1)

/-- The sums along the paths. -/
def sumK : (D.K → ℝ) →ₗ[ℝ] (E(G) → ℝ) := LinearMap.pi fun e => ∑ j : Fin (D.m e), LinearMap.proj ⟨e, j⟩

/-- The values of an edge spread equally over its path. -/
def spread : (E(G) → ℝ) →ₗ[ℝ] (D.K → ℝ) := LinearMap.pi fun k => ((D.m k.1 : ℝ)⁻¹) • LinearMap.proj k.1

theorem sumK_apply (z : D.K → ℝ) (e : E(G)) : D.sumK z e = ∑ j : Fin (D.m e), z ⟨e, j⟩ := by simp [sumK]

theorem spread_apply (x : E(G) → ℝ) (k : D.K) : D.spread x k = (D.m k.1 : ℝ)⁻¹ * x k.1 := rfl

theorem sum_spread (x : E(G) → ℝ) : D.sumK (D.spread x) = x := funext fun e => by
  have := D.pos e
  rw [sumK_apply]
  simp only [spread_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem sum_grad {z : D.K → ℝ} (hz : z ∈ D.gradK) : D.sumK z ∈ grad D.x D.y := by
  obtain ⟨p, hp⟩ := hz
  refine ⟨fun u => p (D.ι u), fun e => ?_⟩
  rw [sumK_apply]
  beta_reduce
  rw [← D.v_zero, ← D.v_last]
  simp only [hp]
  rw [← Finset.sum_range (fun j => p (D.v e (j + 1)) - p (D.v e j)), Finset.sum_range_sub fun j => p (D.v e j)]

/-- A vector whose sums along the paths are the differences of a potential is a gradient. -/
theorem grad_of_sum {z : D.K → ℝ} (hz : D.sumK z ∈ grad D.x D.y) : z ∈ D.gradK := by
  classical
  obtain ⟨φ, hφ⟩ := hz
  let w : E(G) → ℕ → ℝ := fun e i => if h : i < D.m e then z ⟨e, ⟨i, h⟩⟩ else 0
  let s : E(G) → ℕ → ℝ := fun e j => ∑ i ∈ Finset.range j, w e i
  let ψ : α' → ℝ := fun u => if h : ∃ a, D.ι a = u then φ h.choose else
    if h : ∃ q : E(G) × ℕ, 0 < q.2 ∧ q.2 < D.m q.1 ∧ D.v q.1 q.2 = u then φ (D.x h.choose.1) + s h.choose.1 h.choose.2 else 0
  have h1 : ∀ a, ψ (D.ι a) = φ a := fun a => by
    have h : ∃ b, D.ι b = D.ι a := ⟨a, rfl⟩
    simp only [ψ, h, dite_true]
    rw [D.inj h.choose_spec]
  have h2 : ∀ e j, 0 < j → j < D.m e → ψ (D.v e j) = φ (D.x e) + s e j := fun e j h0 hj => by
    have h : ¬ ∃ b, D.ι b = D.v e j := fun ⟨b, hb⟩ => D.inner_new e j h0 hj b hb.symm
    have h' : ∃ q : E(G) × ℕ, 0 < q.2 ∧ q.2 < D.m q.1 ∧ D.v q.1 q.2 = D.v e j := ⟨(e, j), h0, hj, rfl⟩
    simp only [ψ, h, dite_false, h', dite_true]
    obtain ⟨h3, h4, h5⟩ := h'.choose_spec
    obtain ⟨h6, h7⟩ := D.inner_inj _ _ _ _ h3 h4 h0 hj h5
    rw [h6, h7]
  have h3 : ∀ e j, j ≤ D.m e → ψ (D.v e j) = φ (D.x e) + s e j := fun e j hj => by
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · rw [D.v_zero, h1]; simp [s]
    · rcases hj.eq_or_lt with rfl | hj
      · have h4 := hφ e
        rw [sumK_apply] at h4
        have h5 : s e (D.m e) = ∑ j : Fin (D.m e), z ⟨e, j⟩ := by
          simp only [s]
          rw [Finset.sum_range]
          exact Finset.sum_congr rfl fun j _ => by simp [w]
        rw [D.v_last, h1, h5, h4]; ring
      · exact h2 e j h0 hj
  refine ⟨ψ, fun ⟨e, j⟩ => ?_⟩
  change z ⟨e, j⟩ = ψ (D.v e (j + 1)) - ψ (D.v e j)
  rw [h3 e _ j.2, h3 e _ j.2.le]
  simp only [s]
  rw [Finset.sum_range_succ]
  simp [w]

theorem sumK_bound {z : D.K → ℝ} {B : ℝ} (hz : ∀ k, |z k| ≤ B) (e : E(G)) : |D.sumK z e| ≤ B * D.m e := by
  rw [sumK_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => hz ⟨e, j⟩).trans (le_of_eq ?_))
  simp [mul_comm]

theorem spread_bound {x : E(G) → ℝ} {B : ℝ} (hx : ∀ e, |x e| ≤ B * D.m e) (k : D.K) : |D.spread x k| ≤ B := by
  have h0 : (0 : ℝ) < D.m k.1 := Nat.cast_pos.2 (D.pos _)
  rw [spread_apply, abs_mul, abs_inv, abs_of_pos h0, inv_mul_le_iff₀ h0, mul_comm]
  exact hx _

theorem down {c : ℝ} (hc : 0 ≤ c) (h : Proj D.gradK (fun _ => 1) c) : Proj (grad D.x D.y) (fun e => (D.m e : ℝ)) c := by
  have h1 := h.transfer (W' := grad D.x D.y) (ℓ' := fun e => (D.m e : ℝ)) D.sumK D.spread (fun x hx => D.sum_grad hx)
    (fun y hy => D.grad_of_sum (by rwa [sum_spread])) (fun y _ => D.sum_spread y) (a := 1) (b := 1) hc zero_le_one
    (fun x hx k => D.sumK_bound hx k) fun y hy e => by rw [mul_one]; exact D.spread_bound (B := 1) (fun e => by rw [one_mul]; exact hy e) e
  simpa using h1

theorem up {c : ℝ} (h : Proj (grad D.x D.y) (fun e => (D.m e : ℝ)) c) : Proj D.gradK (fun _ => 1) (2 + c) := by
  obtain ⟨P, hP⟩ := h
  have hker : ∀ z, D.sumK z = 0 → z ∈ D.gradK := fun z hz => D.grad_of_sum (by rw [hz]; exact Submodule.zero_mem _)
  refine ⟨D.spread ∘ₗ P ∘ₗ D.sumK + (LinearMap.id - D.spread ∘ₗ D.sumK), fun z => ?_, fun z hz => ?_, fun z hz k => ?_⟩
  · refine Submodule.add_mem _ (D.grad_of_sum ?_) (hker _ ?_)
    · simp only [LinearMap.comp_apply, sum_spread]; exact hP.maps _
    · simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, map_sub, sum_spread, sub_self]
  · simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply]
    rw [hP.fix _ (D.sum_grad hz)]; abel
  · have h1 : ∀ e, |D.sumK z e| ≤ 1 * D.m e := D.sumK_bound hz
    have h2 := D.spread_bound h1 k
    have h3 := D.spread_bound (fun e => hP.scale zero_le_one h1 e) k
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, Pi.add_apply, Pi.sub_apply]
    have h4 := hz k
    refine (abs_add_le _ _).trans ?_
    have h5 := abs_sub (z k) (D.spread (D.sumK z) k)
    simp only at h4
    linarith

theorem exists_index (a : E(G')) : ∃ k : D.K, (a : β') = D.d k.1 k.2 := by
  obtain ⟨e, j, h⟩ := D.edge a a.2; exact ⟨⟨e, j⟩, h⟩

theorem gradK_iff {tl' hd' : E(G') → α'} (ho' : IsOrientation G' tl' hd') {c : ℝ} (hc : 0 ≤ c) :
    Proj D.gradK (fun _ => 1) c ↔ Proj (grad tl' hd') (fun _ => 1) c := by
  have hA : ∀ a : E(G'), ∃ F : (D.K → ℝ) →ₗ[ℝ] ℝ, (∀ p : α' → ℝ, F (fun k => p (D.v k.1 (k.2 + 1)) - p (D.v k.1 k.2)) = p (hd' a) - p (tl' a)) ∧
      ∀ x, InBall (fun _ => 1) x → |F x| ≤ 1 := by
    intro a
    obtain ⟨k, hk⟩ := D.exists_index a
    have hl := D.step k.1 k.2
    rw [← hk] at hl
    rcases (ho' a).eq_and_eq_or_eq_and_eq hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨LinearMap.proj k, fun p => by rw [h1, h2]; rfl, fun x hx => hx k⟩
    · refine ⟨-LinearMap.proj k, fun p => by rw [h1, h2]; simp, fun x hx => ?_⟩
      rw [LinearMap.neg_apply, abs_neg]; exact hx k
  have hB : ∀ k : D.K, ∃ F : (E(G') → ℝ) →ₗ[ℝ] ℝ, (∀ p : α' → ℝ, F (fun a => p (hd' a) - p (tl' a)) = p (D.v k.1 (k.2 + 1)) - p (D.v k.1 k.2)) ∧
      ∀ x, InBall (fun _ => 1) x → |F x| ≤ 1 := by
    intro k
    have hl := D.step k.1 k.2
    rcases (ho' ⟨_, hl.edge_mem⟩).eq_and_eq_or_eq_and_eq hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨LinearMap.proj ⟨_, hl.edge_mem⟩, fun p => by rw [LinearMap.proj_apply, h1, h2], fun x hx => hx _⟩
    · refine ⟨-LinearMap.proj ⟨_, hl.edge_mem⟩, fun p => by rw [LinearMap.neg_apply, LinearMap.proj_apply, h1, h2]; simp, fun x hx => ?_⟩
      rw [LinearMap.neg_apply, abs_neg]; exact hx _
  exact ⟨fun h => h.of_functionals hc hA hB, fun h => h.of_functionals hc hB hA⟩

theorem grad_iff {tl hd : E(G) → α} (ho : IsOrientation G tl hd) {c : ℝ} (hc : 0 ≤ c) {ℓ : E(G) → ℝ} :
    Proj (grad D.x D.y) ℓ c ↔ Proj (grad tl hd) ℓ c := by
  rw [← grad_injective (t := D.x) (h := D.y) (Subtype.val_injective (p := fun v => v ∈ V(G)))]
  have ho2 : IsOrientation G (fun e => (D.x e : α)) fun e => (D.y e : α) := D.link
  exact ⟨fun h => h.reorient hc (ho2.compare ho), fun h => h.reorient hc (ho.compare ho2)⟩

/-- Lemma 8.5, first inequality. -/
theorem proj_down {tl hd : E(G) → α} (ho : IsOrientation G tl hd) {tl' hd' : E(G') → α'} (ho' : IsOrientation G' tl' hd') {c : ℝ} (hc : 0 ≤ c)
    (h : Proj (grad tl' hd') (fun _ => 1) c) : Proj (grad tl hd) (fun e => (D.m e : ℝ)) c :=
  (D.grad_iff ho hc).1 (D.down hc ((D.gradK_iff ho' hc).2 h))

/-- Lemma 8.5, second inequality. -/
theorem proj_up {tl hd : E(G) → α} (ho : IsOrientation G tl hd) {tl' hd' : E(G') → α'} (ho' : IsOrientation G' tl' hd') {c : ℝ} (hc : 0 ≤ c)
    (h : Proj (grad tl hd) (fun e => (D.m e : ℝ)) c) : Proj (grad tl' hd') (fun _ => 1) (2 + c) :=
  (D.gradK_iff ho' (by linarith)).1 (D.up ((D.grad_iff ho hc).2 h))

end SubData

end SpanningTreesIsometricSubgraphsNetwork
