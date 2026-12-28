/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpanningTreesIsometricSubgraphsNetwork.ExampleGraphs

/-!
# Small recovery instances

Instances with two and three unknowns, and the two errors and the price of the smallest one.
-/

@[expose] public section

open scoped Graph

noncomputable section

namespace SpanningTreesIsometricSubgraphsNetwork

/-- The reports `(0, j)`, `1 ≤ j ≤ n`. -/
def starReports (n : ℕ) : Finset (Fin (n + 1) × Fin (n + 1)) :=
  Finset.univ.filter fun e => e.1 = 0 ∧ e.2 ≠ 0

theorem intervalGraph_star (n : ℕ) : intervalGraph (starReports n) = SimpleGraph.starGraph 0 := by
  ext i j
  simp only [intervalGraph, SimpleGraph.fromRel_adj, starReports, Finset.mem_filter, Finset.mem_univ, true_and,
    SimpleGraph.starGraph_adj]
  grind

theorem intervalGraph_mono {n : ℕ} {S T : Finset (Fin (n + 1) × Fin (n + 1))} (h : S ⊆ T) :
    intervalGraph S ≤ intervalGraph T := by
  intro i j hij
  rw [intervalGraph, SimpleGraph.fromRel_adj] at hij ⊢
  exact ⟨hij.1, hij.2.imp (fun x => h x) fun x => h x⟩

/-- The instance with the reports `(0, j)`, all half-widths equal to `w`, and the protected set `B`. -/
def starInstance (n : ℕ) (hn : 2 ≤ n) (w : ℝ) (hw : 0 < w) (B : Finset (Fin (n + 1) × Fin (n + 1)))
    (hB : B ⊆ starReports n) (hf : (0, Fin.last n) ∈ B) : RecoveryInstance where
  n := n
  two_le := hn
  reports := starReports n
  lt e he := by
    simp only [starReports, Finset.mem_filter, Finset.mem_univ, true_and] at he
    rw [he.1]
    exact Fin.pos_iff_ne_zero.2 he.2
  connected := by rw [intervalGraph_star]; exact SimpleGraph.connected_starGraph 0
  width _ := w
  width_pos _ _ := hw
  guarded := B
  guarded_subset := hB
  forest := ((SimpleGraph.isAcyclic_starGraph 0).anti ((intervalGraph_mono hB).trans (intervalGraph_star n).le))
  full := hf

/-- Two unknowns, the reports `(0, 1)` and `(0, 2)`, both protected, half-widths `1`. -/
def smallInstance : RecoveryInstance :=
  starInstance 2 le_rfl 1 one_pos (starReports 2) subset_rfl (by decide)

/-- Three unknowns, the reports `(0, 1)`, `(0, 2)`, `(0, 3)`, all protected, half-widths `1`. -/
def nestedInstance : RecoveryInstance :=
  starInstance 3 (by decide) 1 one_pos (starReports 3) subset_rfl (by decide)

/-- Three unknowns, the reports `(0, 1)`, `(0, 2)`, `(0, 3)`, only the last one protected, half-widths `2`. -/
def wideInstance : RecoveryInstance :=
  starInstance 3 (by decide) 2 two_pos {(0, Fin.last 3)} (by decide) (by decide)

/-- The three edges `03`, `02`, `13` form the path `2, 0, 3, 1`. -/
def crossingIso : intervalGraph ({(0, 3), (0, 2), (1, 3)} : Finset (Fin 4 × Fin 4)) ≃g SimpleGraph.pathGraph 4 where
  toFun := ![1, 3, 0, 2]
  invFun := ![2, 0, 3, 1]
  left_inv := by intro x; fin_cases x <;> rfl
  right_inv := by intro x; fin_cases x <;> rfl
  map_rel_iff' := by
    intro a b
    have key : ∀ a b : Fin 4, (((![1, 3, 0, 2] : Fin 4 → Fin 4) a : ℕ) + 1 = (![1, 3, 0, 2] : Fin 4 → Fin 4) b ∨
        ((![1, 3, 0, 2] : Fin 4 → Fin 4) b : ℕ) + 1 = (![1, 3, 0, 2] : Fin 4 → Fin 4) a) ↔
        a ≠ b ∧ ((a, b) ∈ ({(0, 3), (0, 2), (1, 3)} : Finset (Fin 4 × Fin 4)) ∨
          (b, a) ∈ ({(0, 3), (0, 2), (1, 3)} : Finset (Fin 4 × Fin 4))) := by decide
    rw [intervalGraph, SimpleGraph.fromRel_adj, SimpleGraph.pathGraph_adj]
    exact key a b

/-- Three unknowns, the reports `(0, 3)`, `(0, 2)`, `(1, 3)`, all protected, half-widths `1`. The last two cross. -/
def crossingInstance : RecoveryInstance where
  n := 3
  two_le := by decide
  reports := {(0, 3), (0, 2), (1, 3)}
  lt := by decide
  connected := crossingIso.connected_iff.2 (SimpleGraph.connected_pathGraph_add_one 3)
  width _ := 1
  width_pos _ _ := one_pos
  guarded := {(0, 3), (0, 2), (1, 3)}
  guarded_subset := subset_rfl
  forest := crossingIso.isAcyclic_iff.2 (SimpleGraph.isAcyclic_pathGraph 4)
  full := by decide

/-- The reports `(0, 1)` and `(0, 2)` of `smallInstance`. -/
def rep₁ : smallInstance.reports := ⟨((0 : Fin 3), (1 : Fin 3)), by decide⟩

def rep₂ : smallInstance.reports := ⟨((0 : Fin 3), (2 : Fin 3)), by decide⟩

theorem rep_cases (e : smallInstance.reports) : e = rep₁ ∨ e = rep₂ := by
  obtain ⟨⟨a, b⟩, h⟩ := e
  have h' : ((a : Fin 3), (b : Fin 3)) ∈ starReports 2 := h
  have key : ∀ c : Fin 3 × Fin 3, c ∈ starReports 2 → c = (0, 1) ∨ c = (0, 2) := by decide
  have := key _ h'
  exact this.imp (fun h => Subtype.ext h) fun h => Subtype.ext h

/-- The two unknowns of `smallInstance`. -/
def unk (i : Fin 2) : Fin smallInstance.n := i

theorem sum_rep₁ (q : Fin smallInstance.n → ℝ) : intervalSum q rep₁ = q (unk 0) := by
  change ∑ r : Fin 2, _ = _
  rw [Fin.sum_univ_two]
  simp [rep₁, unk]

theorem sum_rep₂ (q : Fin smallInstance.n → ℝ) : intervalSum q rep₂ = q (unk 0) + q (unk 1) := by
  change ∑ r : Fin 2, _ = _
  rw [Fin.sum_univ_two]
  simp [rep₂, unk]

theorem small_guarded (e : smallInstance.reports) :
    (e : Fin (smallInstance.n + 1) × Fin (smallInstance.n + 1)) ∈ smallInstance.guarded := e.2

theorem unk_cases (r : Fin smallInstance.n) : r = unk 0 ∨ r = unk 1 := by
  have key : ∀ r : Fin 2, r = 0 ∨ r = 1 := by decide
  exact key r

/-- The linear estimator `(y₁, y₂ - y₁)` of `smallInstance`. -/
def smallEstimator : (smallInstance.reports → ℝ) →ₗ[ℝ] (Fin smallInstance.n → ℝ) :=
  LinearMap.pi (φ := fun _ => ℝ) (Fin.cons (LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) rep₁) fun _ : Fin 1 =>
    LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) rep₂ - LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) rep₁ :
      Fin 2 → (smallInstance.reports → ℝ) →ₗ[ℝ] ℝ)

theorem smallEstimator_zero (y) : smallEstimator y (unk 0) = y rep₁ := rfl

theorem smallEstimator_one (y) : smallEstimator y (unk 1) = y rep₂ - y rep₁ := rfl

theorem smallEstimator_conserved : smallInstance.IsConserved smallEstimator := by
  intro q η _ e _
  rcases rep_cases e with rfl | rfl
  · rw [sum_rep₁, smallEstimator_zero]
  · rw [sum_rep₂, smallEstimator_zero, smallEstimator_one]; ring

theorem smallEstimator_exact (q) : smallEstimator (smallInstance.observe q 0) = q := by
  funext r
  have h := unk_cases r
  rcases h with rfl | rfl
  · rw [smallEstimator_zero, RecoveryInstance.observe, sum_rep₁]; simp
  · rw [smallEstimator_one, RecoveryInstance.observe, RecoveryInstance.observe, sum_rep₁, sum_rep₂]; simp

theorem small_noise {η : smallInstance.reports → ℝ} (h : smallInstance.IsNoise η) : |η rep₁| ≤ 1 ∧ |η rep₂| ≤ 1 :=
  ⟨h rep₁, h rep₂⟩

theorem rep₂_ne_rep₁ : rep₂ ≠ rep₁ := fun h =>
  absurd (congrArg (fun e : smallInstance.reports => (e.1.2 : ℕ)) h) (by decide)

theorem worstError_smallEstimator : smallInstance.worstError smallEstimator ≤ 2 := by
  refine iSup_le fun q => iSup_le fun η => iSup_le fun hη => iSup_le fun r => ?_
  obtain ⟨h1, h2⟩ := small_noise hη
  have h := unk_cases r
  have key : |smallEstimator (smallInstance.observe q η) r - q r| ≤ 2 := by
    rcases h with rfl | rfl
    · rw [smallEstimator_zero, RecoveryInstance.observe, sum_rep₁, add_sub_cancel_left]; linarith
    · rw [smallEstimator_one, RecoveryInstance.observe, RecoveryInstance.observe, sum_rep₁, sum_rep₂,
        show q (unk 0) + q (unk 1) + η rep₂ - (q (unk 0) + η rep₁) - q (unk 1) = η rep₂ - η rep₁ by ring]
      exact (abs_sub _ _).trans (by linarith)
  exact EReal.coe_le_coe key

/-- The noise `-1` on the report `(0, 1)` and `1` on the report `(0, 2)`. -/
def smallNoise : smallInstance.reports → ℝ := fun e => if e = rep₁ then -1 else 1

theorem smallNoise_noise : smallInstance.IsNoise smallNoise := by
  intro e
  change |smallNoise e| ≤ 1
  unfold smallNoise
  split_ifs <;> simp

theorem two_le_worstError {z : (smallInstance.reports → ℝ) → Fin smallInstance.n → ℝ} (hz : smallInstance.IsConserved z) :
    2 ≤ smallInstance.worstError z := by
  have h1 := hz 0 smallNoise smallNoise_noise rep₁ (small_guarded _)
  have h2 := hz 0 smallNoise smallNoise_noise rep₂ (small_guarded _)
  rw [sum_rep₁, RecoveryInstance.observe, sum_rep₁] at h1
  rw [sum_rep₂, RecoveryInstance.observe, sum_rep₂] at h2
  have h3 : smallNoise rep₁ = -1 := by simp [smallNoise]
  have h4 : smallNoise rep₂ = 1 := by
    simp [smallNoise, rep₂_ne_rep₁]
  refine le_iSup_of_le 0 (le_iSup_of_le smallNoise (le_iSup_of_le smallNoise_noise (le_iSup_of_le (unk 1) ?_)))
  refine EReal.coe_le_coe (?_ : (2 : ℝ) ≤ _)
  simp only [Pi.zero_apply, h3, h4] at h1 h2 ⊢
  have : z (smallInstance.observe 0 smallNoise) (unk 1) = 2 := by linarith
  rw [this]; norm_num

theorem linearError_small : smallInstance.linearError = 2 :=
  le_antisymm (iInf₂_le_of_le smallEstimator ⟨smallEstimator_conserved, smallEstimator_exact⟩ worstError_smallEstimator)
    (le_iInf₂ fun _ hz => two_le_worstError hz.1)

theorem conservedError_small : smallInstance.conservedError = 2 :=
  le_antisymm (iInf₂_le_of_le smallEstimator smallEstimator_conserved worstError_smallEstimator)
    (le_iInf₂ fun _ hz => two_le_worstError hz)

theorem price_small : smallInstance.price = 1 := by
  rw [RecoveryInstance.price, linearError_small, conservedError_small]
  exact EReal.div_self (by decide) (by decide) two_ne_zero

theorem small_component (c d : (intervalGraph smallInstance.guarded).ConnectedComponent) : c = d :=
  smallInstance.connected.preconnected.subsingleton_connectedComponent.elim c d

theorem small_simplification_not_isLink {e x y} : ¬ (simplification smallInstance.atomicGraph).IsLink e x y := by
  rintro ⟨rfl, h⟩
  exact ((SimpleGraph.mem_edgeSet _).1 h).ne (Subtype.ext (small_component _ _))

theorem atomicGraph_vertexSet (I : RecoveryInstance) : V(I.atomicGraph) = Set.univ := by
  refine Set.eq_univ_of_forall fun c => ?_
  induction c using SimpleGraph.ConnectedComponent.ind with
  | _ v => exact ⟨v, trivial, rfl⟩

theorem simplification_vertexSet {α β : Type} (G : Graph α β) : V(simplification G) = Set.univ := rfl

theorem small_subdivision : IsSubdivision (simplification smallInstance.atomicGraph) pointGraph := by
  let c : V(smallInstance.atomicGraph) :=
    ⟨(intervalGraph smallInstance.guarded).connectedComponentMk 0, by rw [atomicGraph_vertexSet]; trivial⟩
  refine ⟨fun _ => c, fun _ => [], fun a b _ => Subtype.ext rfl, fun e => e.1.elim, fun e => e.1.elim, fun e => e.1.elim,
    fun e => e.1.elim, ?_, ?_⟩
  · refine (Set.eq_univ_of_forall fun v => .inl ⟨⟨(), trivial⟩, Subtype.ext (small_component _ _)⟩).symm
  · refine Set.ext fun e => ⟨fun he => ?_, fun ⟨e, _⟩ => e.1.elim⟩
    obtain ⟨x, y, h⟩ := Graph.exists_isLink_of_mem_edgeSet he
    exact absurd h small_simplification_not_isLink

theorem small_unit : smallInstance.IsUnitWidth := fun _ _ => rfl

theorem small_crossing_subsingleton : Subsingleton
    {e : Fin (smallInstance.n + 1) × Fin (smallInstance.n + 1) //
      e ∈ smallInstance.guarded ∧ e ≠ (0, Fin.last smallInstance.n)} := by
  have : ∀ e : Fin 3 × Fin 3, e ∈ starReports 2 ∧ e ≠ (0, Fin.last 2) → e = (0, 1) := by decide
  exact ⟨fun a b => Subtype.ext ((this a.1 a.2).trans (this b.1 b.2).symm)⟩

end SpanningTreesIsometricSubgraphsNetwork
