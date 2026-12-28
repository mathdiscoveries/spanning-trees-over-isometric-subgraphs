/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import SpanningTreesIsometricSubgraphsNetwork.Projections
public import SpanningTreesIsometricSubgraphsNetwork.Walks

/-!
# The two errors of a recovery instance

Section 8.1 of the written proof. The errors `L` and `N` are compared through two numbers. `FProp I B` says that a vector whose interval
sums over the reports respect the error half-widths has entries of absolute value at most `B`, and `UProp I B` says that all
protected interval sums within the half-widths are attained by a vector with entries of absolute value at most `B`. The kernel of the
protected interval sums is the gradient space `atomGrad I` of the path `0, 1, …, n` with the components of the protected forest
identified. The main results are `price_le` (Lemma 8.3), `price_ge` (Lemma 8.4) and `recovery_errors_finite`.
-/

@[expose] public section

open scoped Graph

noncomputable section

namespace SpanningTreesIsometricSubgraphsNetwork

section Potentials

variable {n : ℕ}

/-- The potential of a vector: the sum of its first `j` entries. -/
def pot (v : Fin n → ℝ) (j : Fin (n + 1)) : ℝ := ∑ r : Fin n, if (r : ℕ) < j then v r else 0

/-- The vector of the differences of a potential. -/
def ofPot (φ : Fin (n + 1) → ℝ) (r : Fin n) : ℝ := φ r.succ - φ r.castSucc

theorem intervalSum_eq (v : Fin n → ℝ) {e : Fin (n + 1) × Fin (n + 1)} (he : e.1 ≤ e.2) : intervalSum v e = pot v e.2 - pot v e.1 := by
  rw [intervalSum, pot, pot, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  have : (e.1 : ℕ) ≤ e.2 := he
  by_cases h1 : (r : ℕ) < e.1
  · have h2 : (r : ℕ) < e.2 := by omega
    simp [h1, h2]
  · by_cases h2 : (r : ℕ) < e.2
    · have h3 : (e.1 : ℕ) ≤ r := by omega
      simp [h1, h2, h3]
    · simp [h1, h2]

theorem intervalSum_atom (v : Fin n → ℝ) (r : Fin n) : intervalSum v (r.castSucc, r.succ) = v r := by
  rw [intervalSum, Finset.sum_eq_single r]
  · simp
  · intro s _ hs
    refine ite_eq_right fun h => hs (Fin.ext ?_)
    simp only [Fin.val_castSucc, Fin.val_succ] at h
    omega
  · simp

theorem pot_step (v : Fin n → ℝ) (r : Fin n) : pot v r.succ - pot v r.castSucc = v r := by
  rw [← intervalSum_atom v r, intervalSum_eq v (e := (r.castSucc, r.succ)) (Fin.castSucc_lt_succ).le]

theorem ofPot_pot (v : Fin n → ℝ) : ofPot (pot v) = v := funext fun r => pot_step v r

theorem pot_ofPot (φ : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : pot (ofPot φ) j = φ j - φ 0 := by
  induction j using Fin.induction with
  | zero => simp [pot]
  | succ j ih =>
    have := pot_step (ofPot φ) j
    simp only [ofPot] at this ih ⊢
    linarith

theorem intervalSum_ofPot (φ : Fin (n + 1) → ℝ) {e : Fin (n + 1) × Fin (n + 1)} (he : e.1 ≤ e.2) : intervalSum (ofPot φ) e = φ e.2 - φ e.1 := by
  rw [intervalSum_eq _ he, pot_ofPot, pot_ofPot]; ring

theorem intervalSum_add (v w : Fin n → ℝ) (e : Fin (n + 1) × Fin (n + 1)) : intervalSum (v + w) e = intervalSum v e + intervalSum w e := by
  rw [intervalSum, intervalSum, intervalSum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ => by split_ifs <;> simp

theorem intervalSum_smul (c : ℝ) (v : Fin n → ℝ) (e : Fin (n + 1) × Fin (n + 1)) : intervalSum (c • v) e = c * intervalSum v e := by
  rw [intervalSum, intervalSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => by split_ifs <;> simp

/-- The interval sum as a linear functional. -/
def sumL (e : Fin (n + 1) × Fin (n + 1)) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun v := intervalSum v e
  map_add' v w := intervalSum_add v w e
  map_smul' c v := intervalSum_smul c v e

theorem sumL_apply (e : Fin (n + 1) × Fin (n + 1)) (v : Fin n → ℝ) : sumL e v = intervalSum v e := rfl

theorem intervalGraph_adj {S : Finset (Fin (n + 1) × Fin (n + 1))} {i j : Fin (n + 1)} :
    (intervalGraph S).Adj i j ↔ i ≠ j ∧ ((i, j) ∈ S ∨ (j, i) ∈ S) := by rw [intervalGraph, SimpleGraph.fromRel_adj]

/-- The main step of Lemma 8.1 (i), which is `guardL_surjective`: on a forest of intervals the differences of a potential between
the ends of the intervals can be prescribed. -/
theorem forest_solve : ∀ S : Finset (Fin (n + 1) × Fin (n + 1)), (∀ e ∈ S, e.1 < e.2) → (intervalGraph S).IsAcyclic →
    ∀ ξ : Fin (n + 1) × Fin (n + 1) → ℝ, ∃ φ : Fin (n + 1) → ℝ, ∀ e ∈ S, φ e.2 - φ e.1 = ξ e := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun _ _ ξ => ⟨0, by simp⟩
  | insert a S ha ih =>
    intro hlt hac ξ
    have hle : intervalGraph S ≤ intervalGraph (insert a S) := fun i j hij => by
      rw [intervalGraph_adj] at hij ⊢
      exact ⟨hij.1, hij.2.imp (Finset.mem_insert_of_mem) Finset.mem_insert_of_mem⟩
    obtain ⟨φ, hφ⟩ := ih (fun e he => hlt e (Finset.mem_insert_of_mem he)) (hac.anti hle) ξ
    have halt := hlt a (Finset.mem_insert_self _ _)
    have hadj : (intervalGraph (insert a S)).Adj a.1 a.2 := intervalGraph_adj.2 ⟨halt.ne, Or.inl (Finset.mem_insert_self _ _)⟩
    have hbr := SimpleGraph.isBridge_iff.1 (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 hac hadj)
    have hnr : ¬ (intervalGraph S).Reachable a.2 a.1 := by
      intro hr
      refine hbr (hr.symm.mono fun i j hij => ?_)
      rw [SimpleGraph.deleteEdges_adj]
      refine ⟨hle hij, fun h => ?_⟩
      rw [Set.mem_singleton_iff, Sym2.eq_iff] at h
      have h1 := intervalGraph_adj.1 hij
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases h1.2 with h2 | h2
        · exact ha h2
        · exact absurd (hlt _ (Finset.mem_insert_of_mem h2)) (not_lt.2 halt.le)
      · rcases h1.2 with h2 | h2
        · exact absurd (hlt _ (Finset.mem_insert_of_mem h2)) (not_lt.2 halt.le)
        · exact ha h2
    refine ⟨fun j => φ j + if (intervalGraph S).Reachable a.2 j then ξ a - (φ a.2 - φ a.1) else 0, fun e he => ?_⟩
    rcases Finset.mem_insert.1 he with rfl | he
    · simp only [SimpleGraph.Reachable.refl, ite_true, hnr, ite_false]; ring
    · have h1 : (intervalGraph S).Adj e.1 e.2 := intervalGraph_adj.2 ⟨(hlt e (Finset.mem_insert_of_mem he)).ne, Or.inl he⟩
      have h2 : (intervalGraph S).Reachable a.2 e.1 ↔ (intervalGraph S).Reachable a.2 e.2 :=
        ⟨fun h => h.trans h1.reachable, fun h => h.trans h1.symm.reachable⟩
      simp only [h2, ← hφ e he]; ring

/-- Conversely, a set of intervals whose sums can be prescribed is a forest. -/
theorem acyclic_of_solve {S : Finset (Fin (n + 1) × Fin (n + 1))}
    (h : ∀ ξ : Fin (n + 1) × Fin (n + 1) → ℝ, ∃ φ : Fin (n + 1) → ℝ, ∀ e ∈ S, φ e.2 - φ e.1 = ξ e) : (intervalGraph S).IsAcyclic := by
  classical
  have key : ∀ a ∈ S, ¬ ((intervalGraph S).deleteEdges {s(a.1, a.2)}).Reachable a.1 a.2 := by
    intro a ha hr
    obtain ⟨φ, hφ⟩ := h fun e => if e = a then 1 else 0
    have h1 : ∀ i j, ((intervalGraph S).deleteEdges {s(a.1, a.2)}).Reachable i j → φ j = φ i := by
      rintro i j ⟨w⟩
      induction w with
      | nil => rfl
      | @cons u v w hadj p ih =>
        rw [SimpleGraph.deleteEdges_adj] at hadj
        have h2 : φ v = φ u := by
          have h3 := intervalGraph_adj.1 hadj.1
          have h4 : s(u, v) ≠ s(a.1, a.2) := fun h => hadj.2 h
          rcases h3.2 with h5 | h5
          · have := hφ _ h5
            rw [ite_eq_right fun h => h4 (by rw [← h])] at this
            simp only at this; linarith
          · have := hφ _ h5
            rw [ite_eq_right fun h => h4 (by rw [← h, Sym2.eq_swap])] at this
            simp only at this; linarith
        exact (ih).trans h2
    have h2 := hφ a ha
    rw [ite_eq_left rfl, h1 _ _ hr, sub_self] at h2
    exact zero_ne_one h2
  refine SimpleGraph.isAcyclic_iff_forall_adj_isBridge.2 fun v w hvw => SimpleGraph.isBridge_iff.2 ?_
  rcases (intervalGraph_adj.1 hvw).2 with h1 | h1
  · exact key _ h1
  · intro h2
    have := key _ h1
    rw [Sym2.eq_swap] at h2
    exact this h2.symm

end Potentials

variable {I : RecoveryInstance}

/-- The component of a position in the protected forest. -/
def comp (I : RecoveryInstance) (j : Fin (I.n + 1)) : (intervalGraph I.guarded).ConnectedComponent := (intervalGraph I.guarded).connectedComponentMk j

/-- The gradient space of the contracted atomic graph, as a space of vectors indexed by the atoms. -/
def atomGrad (I : RecoveryInstance) : Submodule ℝ (Fin I.n → ℝ) := grad (fun r => comp I r.castSucc) fun r => comp I r.succ

/-- Lemma 8.1 (ii). -/
theorem mem_atomGrad {v : Fin I.n → ℝ} : v ∈ atomGrad I ↔ ∀ e ∈ I.guarded, intervalSum v e = 0 := by
  have hlt : ∀ e ∈ I.guarded, e.1 < e.2 := fun e he => I.lt e (I.guarded_subset he)
  constructor
  · rintro ⟨p, hp⟩ e he
    have h1 : v = ofPot fun j => p (comp I j) := funext hp
    rw [h1, intervalSum_ofPot _ (hlt e he).le]
    have h2 : comp I e.1 = comp I e.2 := SimpleGraph.ConnectedComponent.eq.2
      (SimpleGraph.Adj.reachable (intervalGraph_adj.2 ⟨(hlt e he).ne, Or.inl he⟩))
    rw [h2, sub_self]
  · intro h
    have h1 : ∀ i j, (intervalGraph I.guarded).Adj i j → pot v i = pot v j := by
      intro i j hij
      rcases (intervalGraph_adj.1 hij).2 with h2 | h2
      · have := h _ h2; rw [intervalSum_eq v (hlt _ h2).le] at this; simp only at this; linarith
      · have := h _ h2; rw [intervalSum_eq v (hlt _ h2).le] at this; simp only at this; linarith
    have h2 : ∀ i j, (intervalGraph I.guarded).Reachable i j → pot v i = pot v j := by
      rintro i j ⟨w⟩
      induction w with
      | nil => rfl
      | cons hadj p ih => exact (h1 _ _ hadj).trans ih
    refine ⟨SimpleGraph.ConnectedComponent.lift (pot v) fun i j w _ => h2 i j ⟨w⟩, fun r => ?_⟩
    exact (pot_step v r).symm

/-- The error of the estimator is at most `B`. -/
def Err (I : RecoveryInstance) (z : (I.reports → ℝ) → Fin I.n → ℝ) (B : ℝ) : Prop :=
  ∀ q η, I.IsNoise η → ∀ r, |z (I.observe q η) r - q r| ≤ B

theorem err_iff {z : (I.reports → ℝ) → Fin I.n → ℝ} {B : ℝ} : I.worstError z ≤ (B : EReal) ↔ Err I z B := by
  simp only [RecoveryInstance.worstError, iSup_le_iff, EReal.coe_le_coe_iff, Err]

/-- Vectors whose interval sums respect the half-widths have entries of absolute value at most `B`. -/
def FProp (I : RecoveryInstance) (B : ℝ) : Prop :=
  ∀ v : Fin I.n → ℝ, (∀ e ∈ I.reports, |intervalSum v e| ≤ I.width e) → ∀ r, |v r| ≤ B

/-- Protected interval sums within the half-widths are attained by vectors with entries of absolute value at most `B`. -/
def UProp (I : RecoveryInstance) (B : ℝ) : Prop :=
  ∀ ξ : Fin (I.n + 1) × Fin (I.n + 1) → ℝ, (∀ e ∈ I.guarded, |ξ e| ≤ I.width e) →
    ∃ w : Fin I.n → ℝ, (∀ e ∈ I.guarded, intervalSum w e = ξ e) ∧ ∀ r, |w r| ≤ B

theorem guarded_mem {e : Fin (I.n + 1) × Fin (I.n + 1)} (he : e ∈ I.guarded) : e ∈ I.reports := I.guarded_subset he

/-- Lemma 8.2, first inequality. -/
theorem lower_props {z : (I.reports → ℝ) → Fin I.n → ℝ} (hz : I.IsConserved z) {B : ℝ} (h : Err I z B) : FProp I B ∧ UProp I B := by
  constructor
  · intro v hv r
    have h1 := h v (fun e => -intervalSum v e) (fun e => by rw [abs_neg]; exact hv e e.2) r
    have h2 := h (-v) (fun e => intervalSum v e) (fun e => hv e e.2) r
    have e1 : I.observe v (fun e => -intervalSum v e) = 0 := funext fun e => add_neg_cancel _
    have e2 : I.observe (-v) (fun e => intervalSum v e) = 0 := funext fun e => by
      have := intervalSum_smul (-1) v e
      rw [neg_one_smul] at this
      simp only [RecoveryInstance.observe, this, Pi.zero_apply]; ring
    rw [e1] at h1; rw [e2] at h2
    rw [Pi.neg_apply] at h2
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith
  · intro ξ hξ
    classical
    let η : I.reports → ℝ := fun e => if (e : Fin (I.n + 1) × Fin (I.n + 1)) ∈ I.guarded then ξ e else 0
    have hη : I.IsNoise η := fun e => by
      simp only [η]; split_ifs with h1
      · exact hξ e h1
      · rw [abs_zero]; exact (I.width_pos e e.2).le
    refine ⟨z (I.observe 0 η), fun e he => ?_, fun r => ?_⟩
    · have h1 := hz 0 η hη ⟨e, guarded_mem he⟩ he
      rw [h1]
      simp [RecoveryInstance.observe, intervalSum, η, he]
    · have := h 0 η hη r
      simpa using this

/-- The interval sums over the protected intervals. -/
def guardL (I : RecoveryInstance) : (Fin I.n → ℝ) →ₗ[ℝ] (I.guarded → ℝ) := LinearMap.pi fun e => sumL e.1

theorem guardL_surjective (I : RecoveryInstance) : Function.Surjective (guardL I) := by
  classical
  intro ξ
  obtain ⟨φ, hφ⟩ := forest_solve I.guarded (fun e he => I.lt e (guarded_mem he)) I.forest fun e => if h : e ∈ I.guarded then ξ ⟨e, h⟩ else 0
  refine ⟨ofPot φ, funext fun e => ?_⟩
  change intervalSum (ofPot φ) e.1 = _
  rw [intervalSum_ofPot _ (I.lt e.1 (guarded_mem e.2)).le, hφ e.1 e.2, dite_eq_left e.2]

/-! ### Paths of reports -/

/-- The graph of the reports. -/
def reportGraph (I : RecoveryInstance) : Graph (Fin (I.n + 1)) (Sym2 (Fin (I.n + 1))) := Graph.ofSimpleGraph (intervalGraph I.reports)

/-- The half-widths as lengths of the edges of the graph of the reports. -/
def reportWidth (I : RecoveryInstance) : Sym2 (Fin (I.n + 1)) → ℝ :=
  Sym2.lift ⟨fun a b => I.width (min a b, max a b), fun a b => by
    change I.width (min a b, max a b) = I.width (min b a, max b a)
    rw [min_comm a b, max_comm a b]⟩

theorem reportGraph_link {e : Sym2 (Fin (I.n + 1))} {a b : Fin (I.n + 1)} (hl : (reportGraph I).IsLink e a b) :
    ((a, b) ∈ I.reports ∧ reportWidth I e = I.width (a, b)) ∨ ((b, a) ∈ I.reports ∧ reportWidth I e = I.width (b, a)) := by
  obtain ⟨h1, h2⟩ := hl
  subst h1
  rcases (intervalGraph_adj.1 h2).2 with h3 | h3
  · have := (I.lt _ h3).le
    exact Or.inl ⟨h3, by simp only [reportWidth, Sym2.lift_mk, min_eq_left this, max_eq_right this]⟩
  · have := (I.lt _ h3).le
    exact Or.inr ⟨h3, by simp only [reportWidth, Sym2.lift_mk, min_eq_right this, max_eq_left this]⟩

theorem reportGraph_of_mem {e : Fin (I.n + 1) × Fin (I.n + 1)} (he : e ∈ I.reports) : (reportGraph I).IsLink s(e.1, e.2) e.1 e.2 :=
  ⟨rfl, intervalGraph_adj.2 ⟨(I.lt e he).ne, Or.inl he⟩⟩

theorem reportGraph_pos : ∀ e ∈ E(reportGraph I), 0 < reportWidth I e := by
  intro e he
  obtain ⟨a, b, hl⟩ := Graph.exists_isLink_of_mem_edgeSet he
  rcases reportGraph_link hl with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2] <;> exact I.width_pos _ h1

theorem reportGraph_reach (I : RecoveryInstance) (a b : Fin (I.n + 1)) : Reach (reportGraph I) a b := by
  obtain ⟨w⟩ := I.connected.preconnected a b
  induction w with
  | nil => exact Reach.refl trivial
  | @cons u v w hadj p ih =>
    have h1 : (reportGraph I).IsLink s(u, v) u v := ⟨rfl, hadj⟩
    exact (Reach.of_link h1).trans ih

/-- A path of reports as a linear functional of the observation. -/
theorem walk_functional {p : List (Sym2 (Fin (I.n + 1)) × Fin (I.n + 1))} : ∀ {a b : Fin (I.n + 1)}, IsWalk (reportGraph I) a p b →
    ∃ F : (I.reports → ℝ) →ₗ[ℝ] ℝ, (∀ q, F (I.observe q 0) = pot q b - pot q a) ∧ ∀ η, I.IsNoise η → |F η| ≤ walkLength (reportWidth I) p := by
  induction p with
  | nil => rintro a b ⟨-, rfl⟩; exact ⟨0, fun q => by simp, fun η _ => by simp [walkLength]⟩
  | cons s p ih =>
    rintro a b ⟨hl, hp⟩
    obtain ⟨F, hF, hF'⟩ := ih hp
    rcases reportGraph_link hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨LinearMap.proj ⟨_, h1⟩ + F, fun q => ?_, fun η hη => ?_⟩
      · rw [LinearMap.add_apply, hF, LinearMap.proj_apply, RecoveryInstance.observe, intervalSum_eq _ (I.lt _ h1).le]
        simp only [Pi.zero_apply]; ring
      · rw [LinearMap.add_apply, LinearMap.proj_apply, walkLength_cons, h2]
        exact (abs_add_le _ _).trans (add_le_add (hη ⟨_, h1⟩) (hF' η hη))
    · refine ⟨-LinearMap.proj ⟨_, h1⟩ + F, fun q => ?_, fun η hη => ?_⟩
      · rw [LinearMap.add_apply, hF, LinearMap.neg_apply, LinearMap.proj_apply, RecoveryInstance.observe, intervalSum_eq _ (I.lt _ h1).le]
        simp only [Pi.zero_apply]; ring
      · rw [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.proj_apply, walkLength_cons, h2]
        refine (abs_add_le _ _).trans (add_le_add ?_ (hF' η hη))
        rw [abs_neg]; exact hη ⟨_, h1⟩

/-- Lemma 8.1 (iii) with the shortest paths as functionals. -/
theorem exists_functionals {B : ℝ} (hF : FProp I B) (r : Fin I.n) :
    ∃ F : (I.reports → ℝ) →ₗ[ℝ] ℝ, (∀ q, F (I.observe q 0) = q r) ∧ ∀ η, I.IsNoise η → |F η| ≤ B := by
  have hV : V(reportGraph I).Finite := Set.toFinite _
  have hE : E(reportGraph I).Finite := Set.toFinite _
  obtain ⟨p, hp, hlen⟩ := exists_shortest hV hE (reportGraph_pos (I := I)) (reportGraph_reach I r.castSucc r.succ)
  obtain ⟨F, hF1, hF2⟩ := walk_functional hp.1
  refine ⟨F, fun q => by rw [hF1, pot_step], fun η hη => (hF2 η hη).trans ?_⟩
  rw [hlen]
  let φ : Fin (I.n + 1) → ℝ := fun j => pathDist (reportGraph I) (reportWidth I) r.castSucc j
  have h1 := hF (ofPot φ) (fun e he => ?_) r
  · have h2 : ofPot φ r = pathDist (reportGraph I) (reportWidth I) r.castSucc r.succ := by
      simp only [ofPot, φ]
      rw [pathDist_self reportGraph_pos trivial, sub_zero]
    rw [h2] at h1
    exact (le_abs_self _).trans h1
  · rw [intervalSum_ofPot _ (I.lt e he).le]
    have hl := reportGraph_of_mem he
    have h3 : reportWidth I s(e.1, e.2) = I.width e := by
      have := (I.lt e he).le
      simp only [reportWidth, Sym2.lift_mk, min_eq_left this, max_eq_right this]
    have h4 := pathDist_link reportGraph_pos hl
    have h5 := pathDist_link reportGraph_pos hl.symm
    rw [h3] at h4 h5
    have h6 := pathDist_triangle reportGraph_pos (reportGraph_reach I r.castSucc e.1) (reportGraph_reach I e.1 e.2)
    have h7 := pathDist_triangle reportGraph_pos (reportGraph_reach I r.castSucc e.2) (reportGraph_reach I e.2 e.1)
    rw [abs_le]
    constructor <;> simp only [φ] <;> linarith

/-- Lemma 8.3: a linear estimator from a projection onto the gradient space. -/
theorem linear_estimator {B c : ℝ} (hF : FProp I B) (hU : UProp I B) (hP : Proj (atomGrad I) (fun _ => 1) c) :
    ∃ z : (I.reports → ℝ) →ₗ[ℝ] (Fin I.n → ℝ), (I.IsConserved z ∧ ∀ q, z (I.observe q 0) = q) ∧ Err I z ((1 + 2 * c) * B) := by
  obtain ⟨P, hP⟩ := hP
  have hB : 0 ≤ B := (abs_nonneg _).trans (hF 0 (fun e he => by simp [intervalSum, (I.width_pos e he).le]) ⟨0, by have := I.two_le; omega⟩)
  choose Z hZ hZ' using exists_functionals hF
  obtain ⟨V, hV⟩ := (guardL I).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 (guardL_surjective I))
  have hV' : ∀ ξ, guardL I (V ξ) = ξ := fun ξ => LinearMap.congr_fun hV ξ
  let Z₀ : (I.reports → ℝ) →ₗ[ℝ] (Fin I.n → ℝ) := LinearMap.pi Z
  let Pg : (I.reports → ℝ) →ₗ[ℝ] (I.guarded → ℝ) := LinearMap.pi fun e => LinearMap.proj ⟨e.1, guarded_mem e.2⟩
  have hker : ∀ v, guardL I v = 0 → P v = v := fun v hv => hP.fix v (mem_atomGrad.2 fun e he => congrFun hv ⟨e, he⟩)
  have hPg : ∀ v, guardL I (P v) = 0 := fun v => funext fun e => mem_atomGrad.1 (hP.maps v) e.1 e.2
  let z : (I.reports → ℝ) →ₗ[ℝ] (Fin I.n → ℝ) := P ∘ₗ Z₀ + (V ∘ₗ Pg - P ∘ₗ V ∘ₗ Pg)
  have hz : ∀ y, z y = P (Z₀ y) + (V (Pg y) - P (V (Pg y))) := fun y => rfl
  have hobs : ∀ q η, I.observe q η = I.observe q 0 + η := fun q η => funext fun e => by simp [RecoveryInstance.observe]
  have hPo : ∀ q, Pg (I.observe q 0) = guardL I q := fun q => funext fun e => add_zero _
  have hex : ∀ q, z (I.observe q 0) = q := fun q => by
    have h1 : Z₀ (I.observe q 0) = q := funext fun r => hZ r q
    have h2 := hker (V (guardL I q) - q) (by rw [map_sub, hV', sub_self])
    rw [map_sub] at h2
    rw [hz, h1, hPo]
    have : P q + (V (guardL I q) - P (V (guardL I q))) = V (guardL I q) - (P (V (guardL I q)) - P q) := by abel
    rw [this, h2]; abel
  refine ⟨z, ⟨fun q η _ e he => ?_, hex⟩, fun q η hη r => ?_⟩
  · have h1 : guardL I (z (I.observe q η)) = Pg (I.observe q η) := by
      rw [hz, map_add, map_sub, hPg, hPg, hV']; simp
    exact congrFun h1 ⟨e, he⟩
  · rw [hobs, map_add, hex, Pi.add_apply, add_sub_cancel_left, hz]
    obtain ⟨w, hw, hwB⟩ := hU (fun e => if h : e ∈ I.guarded then η ⟨e, guarded_mem h⟩ else 0) fun e he => by
      rw [dite_eq_left he]; exact hη ⟨e, guarded_mem he⟩
    have h1 : guardL I w = Pg η := funext fun e => (hw e.1 e.2).trans (dite_eq_left e.2)
    have h2 := hker (V (Pg η) - w) (by rw [map_sub, hV', h1, sub_self])
    have h3 : V (Pg η) - P (V (Pg η)) = w - P w := by
      rw [map_sub] at h2
      have : V (Pg η) - P (V (Pg η)) - (w - P w) = (V (Pg η) - w) - (P (V (Pg η)) - P w) := by abel
      rw [← sub_eq_zero, this, h2, sub_self]
    rw [h3, Pi.add_apply, Pi.sub_apply]
    have h4 := hP.scale hB (x := Z₀ η) (fun s => by rw [mul_one]; exact hZ' s η hη) r
    have h5 := hP.scale hB (x := w) (fun s => by rw [mul_one]; exact hwB s) r
    rw [mul_one] at h4 h5
    calc |P (Z₀ η) r + (w r - P w r)| ≤ |P (Z₀ η) r| + |w r - P w r| := abs_add_le _ _
      _ ≤ |P (Z₀ η) r| + (|w r| + |P w r|) := add_le_add le_rfl (abs_sub _ _)
      _ ≤ c * B + (B + c * B) := add_le_add h4 (add_le_add (hwB r) h5)
      _ = _ := by ring

/-- Some constant has both properties. -/
theorem exists_props (I : RecoveryInstance) : ∃ B, FProp I B ∧ UProp I B := by
  classical
  choose p hp using fun r : Fin I.n => reportGraph_reach I r.castSucc r.succ
  choose F hF hF' using fun r => walk_functional (hp r)
  obtain ⟨V, hV⟩ := (guardL I).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 (guardL_surjective I))
  have hV' : ∀ ξ, guardL I (V ξ) = ξ := fun ξ => LinearMap.congr_fun hV ξ
  let B₁ : ℝ := ∑ r, |walkLength (reportWidth I) (p r)|
  let B₂ : ℝ := ∑ r, ∑ e : I.guarded, |I.width e * V (Pi.single e 1) r|
  have h1 : 0 ≤ B₁ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h2 : 0 ≤ B₂ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨B₁ + B₂, fun v hv r => ?_, fun ξ hξ => ⟨V fun e => ξ e, fun e he => congrFun (hV' fun e => ξ e) ⟨e, he⟩, fun r => ?_⟩⟩
  · have h3 : v r = F r (I.observe v 0) := by rw [hF, pot_step]
    have h4 := hF' r (I.observe v 0) fun e => by simp only [RecoveryInstance.observe, Pi.zero_apply, add_zero]; exact hv e e.2
    rw [← h3] at h4
    have h5 := Finset.single_le_sum (f := fun r => |walkLength (reportWidth I) (p r)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ r)
    exact h4.trans ((le_abs_self _).trans (h5.trans (by linarith)))
  · rw [apply_eq_sum]
    have h5 := Finset.single_le_sum (f := fun r => ∑ e : I.guarded, |I.width e * V (Pi.single e 1) r|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ r)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun e _ => ?_) (h5.trans (by linarith)))
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right ((hξ e e.2).trans (le_abs_self _)) (abs_nonneg _)

/-- The entries of a small multiple of the first unit vector are a lower bound for all constants. -/
theorem exists_lower (I : RecoveryInstance) : ∃ b > 0, ∀ B, FProp I B → b ≤ B := by
  classical
  let r₀ : Fin I.n := ⟨0, by have := I.two_le; omega⟩
  let v : Fin I.n → ℝ := Pi.single r₀ 1
  have hw : ∀ e : I.reports, 0 < I.width e := fun e => I.width_pos e e.2
  obtain ⟨s, hs, hsv⟩ := exists_scale hw fun e : I.reports => intervalSum v e
  refine ⟨s, hs, fun B hB => ?_⟩
  have h1 := hB (s • v) (fun e he => by
    rw [intervalSum_smul]
    exact hsv ⟨e, he⟩) r₀
  simp only [Pi.smul_apply, v, Pi.single_eq_same, smul_eq_mul, mul_one] at h1
  exact (le_abs_self _).trans h1

theorem exists_conserved_real (I : RecoveryInstance) : ∃ ν : ℝ, 0 < ν ∧ I.conservedError = ν ∧ (∀ z, I.IsConserved z → ∀ B, Err I z B → ν ≤ B) ∧
    ∀ δ > 0, ∃ z, I.IsConserved z ∧ Err I z (ν + δ) := by
  obtain ⟨b, hb, hbl⟩ := exists_lower I
  obtain ⟨B₀, hF, hU⟩ := exists_props I
  obtain ⟨c, -, hP⟩ := exists_proj (atomGrad I) (ℓ := fun _ => 1) fun _ => one_pos
  obtain ⟨z₀, ⟨hz₀, -⟩, hz₀'⟩ := linear_estimator hF hU hP
  let A : Set ℝ := {B | ∃ z, I.IsConserved z ∧ Err I z B}
  have hne : A.Nonempty := ⟨_, z₀, hz₀, hz₀'⟩
  have hbd : ∀ B ∈ A, b ≤ B := fun B ⟨z, hz, hz'⟩ => hbl B (lower_props hz hz').1
  have hle : ∀ z, I.IsConserved z → ∀ B, Err I z B → sInf A ≤ B := fun z hz B hB => csInf_le ⟨b, hbd⟩ ⟨z, hz, hB⟩
  have hlt : ∀ δ > 0, ∃ z, I.IsConserved z ∧ Err I z (sInf A + δ) := fun δ hδ => by
    obtain ⟨B, ⟨z, hz, hB⟩, h⟩ := exists_lt_of_csInf_lt hne (show sInf A < sInf A + δ by linarith)
    exact ⟨z, hz, fun q η hη r => (hB q η hη r).trans h.le⟩
  refine ⟨sInf A, hb.trans_le (le_csInf hne hbd), le_antisymm ?_ ?_, hle, hlt⟩
  · refine EReal.le_of_forall_lt_iff_le.1 fun x hx => ?_
    obtain ⟨z, hz, h⟩ := hlt (x - sInf A) (sub_pos.2 (EReal.coe_lt_coe_iff.1 hx))
    rw [add_sub_cancel] at h
    exact iInf₂_le_of_le z hz (err_iff.2 h)
  · refine le_iInf₂ fun z hz => EReal.le_of_forall_lt_iff_le.1 fun x hx => EReal.coe_le_coe_iff.2 (hle z hz x (err_iff.1 hx.le))

theorem linearError_le {z : (I.reports → ℝ) →ₗ[ℝ] (Fin I.n → ℝ)} (hz : I.IsConserved z ∧ ∀ q, z (I.observe q 0) = q) {B : ℝ} (h : Err I z B) :
    I.linearError ≤ (B : EReal) := iInf₂_le_of_le z hz (err_iff.2 h)

theorem le_linearError {m : ℝ} (h : ∀ z : (I.reports → ℝ) →ₗ[ℝ] (Fin I.n → ℝ), (I.IsConserved z ∧ ∀ q, z (I.observe q 0) = q) → ∀ B, Err I z B → m ≤ B) :
    (m : EReal) ≤ I.linearError :=
  le_iInf₂ fun z hz => EReal.le_of_forall_lt_iff_le.1 fun _ hx => EReal.coe_le_coe_iff.2 (h z hz _ (err_iff.1 hx.le))

theorem exists_linear_real (I : RecoveryInstance) : ∃ l ν : ℝ, 0 < ν ∧ ν ≤ l ∧ I.conservedError = ν ∧ I.linearError = l := by
  obtain ⟨ν, h0, h1, h2, -⟩ := exists_conserved_real I
  obtain ⟨B₀, hF, hU⟩ := exists_props I
  obtain ⟨c, -, hP⟩ := exists_proj (atomGrad I) (ℓ := fun _ => 1) fun _ => one_pos
  obtain ⟨z₀, hz₀, hz₀'⟩ := linear_estimator hF hU hP
  have h3 := linearError_le hz₀ hz₀'
  have h4 : (ν : EReal) ≤ I.linearError := le_linearError fun z hz B hB => h2 z hz.1 B hB
  obtain ⟨l, hl⟩ : ∃ l : ℝ, I.linearError = l := ⟨I.linearError.toReal, (EReal.coe_toReal (h3.trans_lt (EReal.coe_lt_top _)).ne
    ((EReal.bot_lt_coe ν).trans_le h4).ne').symm⟩
  exact ⟨l, ν, h0, EReal.coe_le_coe_iff.1 (hl ▸ h4), h1, hl⟩

/-- For every recovery instance `0 < N ≤ L < ∞`, so the price `L / N` is a real number and at least `1`. -/
theorem recovery_errors_finite
    (I : RecoveryInstance) :
    0 < I.conservedError ∧ I.conservedError ≤ I.linearError ∧ I.linearError < ⊤ ∧ 1 ≤ I.price ∧ I.price < ⊤ := by
  obtain ⟨l, ν, h0, h1, h2, h3⟩ := exists_linear_real I
  rw [RecoveryInstance.price, h2, h3, ← EReal.coe_div]
  exact ⟨EReal.coe_lt_coe_iff.2 h0, EReal.coe_le_coe_iff.2 h1, EReal.coe_lt_top _,
    EReal.coe_le_coe_iff.2 ((one_le_div h0).2 h1), EReal.coe_lt_top _⟩

/-- Lemma 8.3 for the price. -/
theorem price_le {c : ℝ} (hc : 0 ≤ c) (hP : Proj (atomGrad I) (fun _ => 1) c) : I.price ≤ ((1 + 2 * c : ℝ) : EReal) := by
  obtain ⟨l, ν, h0, h1, h2, h3⟩ := exists_linear_real I
  obtain ⟨ν', -, h2', -, h4⟩ := exists_conserved_real I
  obtain rfl : ν = ν' := EReal.coe_injective (h2.symm.trans h2')
  rw [RecoveryInstance.price, h2, h3, ← EReal.coe_div]
  refine EReal.coe_le_coe_iff.2 ((div_le_iff₀ h0).2 (le_of_forall_pos_le_add fun δ hδ => ?_))
  have hc' : 0 < 1 + 2 * c := by linarith
  obtain ⟨z, hz, hzE⟩ := h4 (δ / (1 + 2 * c)) (div_pos hδ hc')
  obtain ⟨hF, hU⟩ := lower_props hz hzE
  obtain ⟨z', hz', hzE'⟩ := linear_estimator hF hU hP
  have h5 := linearError_le hz' hzE'
  rw [h3, EReal.coe_le_coe_iff, mul_add, mul_div_cancel₀ _ hc'.ne'] at h5
  exact h5

/-- Lemma 8.4: with unit widths and atomic or protected reports a linear estimator contains a projection. -/
theorem proj_of_estimator (h1 : I.IsUnitWidth) (h2 : I.IsAtomicOrGuarded) {z : (I.reports → ℝ) →ₗ[ℝ] (Fin I.n → ℝ)}
    (hz : I.IsConserved z ∧ ∀ q, z (I.observe q 0) = q) {B : ℝ} (hB : Err I z B) : Proj (atomGrad I) (fun _ => 1) B := by
  classical
  let Y : (Fin I.n → ℝ) →ₗ[ℝ] (I.reports → ℝ) := LinearMap.pi fun e => if (e : Fin (I.n + 1) × Fin (I.n + 1)) ∈ I.guarded then 0 else sumL e.1
  have hY1 : ∀ v (e : I.reports), (e : Fin (I.n + 1) × Fin (I.n + 1)) ∈ I.guarded → Y v e = 0 := fun v e he => by
    simp only [Y, LinearMap.pi_apply, he, ite_true, LinearMap.zero_apply]
  have hY2 : ∀ v (e : I.reports), (e : Fin (I.n + 1) × Fin (I.n + 1)) ∉ I.guarded → Y v e = intervalSum v e := fun v e he => by
    simp only [Y, LinearMap.pi_apply, he, ite_false, sumL_apply]
  have h0 : ∀ η, I.observe 0 η = η := fun η => funext fun e => by simp [RecoveryInstance.observe, intervalSum]
  have hnoise : ∀ v, InBall (fun _ => 1) v → I.IsNoise (Y v) := by
    intro v hv e
    by_cases he : (e : Fin (I.n + 1) × Fin (I.n + 1)) ∈ I.guarded
    · rw [hY1 v e he, abs_zero]; exact (I.width_pos e e.2).le
    · rw [hY2 v e he, h1 e e.2]
      have h3 := (h2 e e.2).resolve_right he
      have h4 : (e : Fin (I.n + 1) × Fin (I.n + 1)) = ((⟨e.1.1, by have := e.1.2.isLt; omega⟩ : Fin I.n).castSucc, (⟨e.1.1, by have := e.1.2.isLt; omega⟩ : Fin I.n).succ) :=
        Prod.ext (Fin.ext rfl) (Fin.ext h3)
      rw [h4, intervalSum_atom]
      exact hv _
  refine ⟨z ∘ₗ Y, fun v => ?_, fun v hv => ?_, fun v hv r => ?_⟩
  · refine mem_atomGrad.2 fun e he => ?_
    obtain ⟨s, hs, hsv⟩ := exists_scale (ℓ := fun _ : Fin I.n => (1 : ℝ)) (fun _ => one_pos) v
    have h3 := hz.1 0 (Y (s • v)) (hnoise _ hsv) ⟨e, guarded_mem he⟩ he
    rw [h0, hY1 _ _ he, map_smul, map_smul, intervalSum_smul] at h3
    exact (mul_eq_zero.1 h3).resolve_left hs.ne'
  · have h3 : Y v = I.observe v 0 := funext fun e => by
      by_cases he : (e : Fin (I.n + 1) × Fin (I.n + 1)) ∈ I.guarded
      · rw [hY1 v e he]; simp only [RecoveryInstance.observe, mem_atomGrad.1 hv e he, Pi.zero_apply, add_zero]
      · rw [hY2 v e he]; simp [RecoveryInstance.observe]
    rw [LinearMap.comp_apply, h3, hz.2]
  · have h3 := hB 0 (Y v) (hnoise v hv) r
    rw [h0] at h3
    simpa using h3

/-- Lemma 8.2, second inequality. -/
theorem exists_conserved {F U : ℝ} (hF : FProp I F) (hU : UProp I U) : ∃ z, I.IsConserved z ∧ Err I z (2 * F + U) := by
  classical
  have h1 : ∀ y : I.reports → ℝ, ∃ x : Fin I.n → ℝ, (∃ q η, I.IsNoise η ∧ y = I.observe q η) →
      ∃ q η w, I.IsNoise η ∧ y = I.observe q η ∧ x = q + w ∧ (∀ e : I.reports, (e : Fin (I.n + 1) × Fin (I.n + 1)) ∈ I.guarded → intervalSum w e = η e) ∧ ∀ r, |w r| ≤ U := by
    intro y
    by_cases hy : ∃ q η, I.IsNoise η ∧ y = I.observe q η
    · obtain ⟨q, η, hη, rfl⟩ := hy
      obtain ⟨w, hw, hwU⟩ := hU (fun e => if h : e ∈ I.guarded then η ⟨e, guarded_mem h⟩ else 0) fun e he => by
        rw [dite_eq_left he]; exact hη ⟨e, guarded_mem he⟩
      exact ⟨q + w, fun _ => ⟨q, η, w, hη, rfl, rfl, fun e he => (hw e he).trans (dite_eq_left he), hwU⟩⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose z hz using h1
  refine ⟨z, fun q η hη e he => ?_, fun q η hη r => ?_⟩
  · obtain ⟨q', η', w, hη', hy, hx, hw, -⟩ := hz _ ⟨q, η, hη, rfl⟩
    rw [hx, intervalSum_add, hw e he, hy]; rfl
  · obtain ⟨q', η', w, hη', hy, hx, -, hwU⟩ := hz _ ⟨q, η, hη, rfl⟩
    rw [hx, Pi.add_apply]
    have h2 := hF ((1 / 2 : ℝ) • (q' - q)) (fun e he => by
      have h3 := congrFun hy ⟨e, he⟩
      simp only [RecoveryInstance.observe] at h3
      have h4 := intervalSum_add q' ((-1 : ℝ) • q) e
      rw [intervalSum_smul, neg_one_smul, ← sub_eq_add_neg] at h4
      rw [intervalSum_smul, h4]
      have h5 := abs_le.1 (hη ⟨e, he⟩)
      have h6 := abs_le.1 (hη' ⟨e, he⟩)
      simp only at h5 h6
      rw [abs_le]; constructor <;> linarith) r
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, abs_mul] at h2
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h2
    have h3 : q' r + w r - q r = (q' r - q r) + w r := by ring
    rw [h3]
    exact (abs_add_le _ _).trans (by linarith [hwU r])

/-- Lemma 8.4 for the price. -/
theorem price_ge (h1 : I.IsUnitWidth) (h2 : I.IsAtomicOrGuarded) (h3 : ∀ r : Fin I.n, (r.castSucc, r.succ) ∈ I.reports) {u m : ℝ}
    (hU : UProp I u) (hm : ∀ c, Proj (atomGrad I) (fun _ => 1) c → m ≤ c) (hm0 : 0 ≤ m) : ((m / (2 + u) : ℝ) : EReal) ≤ I.price := by
  obtain ⟨l, ν, h0, -, h4, h5⟩ := exists_linear_real I
  obtain ⟨ν', -, h4', h6, -⟩ := exists_conserved_real I
  obtain rfl : ν = ν' := EReal.coe_injective (h4.symm.trans h4')
  have hF : FProp I 1 := fun v hv r => by
    have := hv _ (h3 r)
    rwa [intervalSum_atom, h1 _ (h3 r)] at this
  obtain ⟨z, hz, hzE⟩ := exists_conserved hF hU
  have h7 := h6 z hz _ hzE
  have h8 : (m : EReal) ≤ I.linearError := le_linearError fun z hz B hB => hm B (proj_of_estimator h1 h2 hz hB)
  rw [h5, EReal.coe_le_coe_iff] at h8
  rw [RecoveryInstance.price, h4, h5, ← EReal.coe_div]
  refine EReal.coe_le_coe_iff.2 ?_
  rw [mul_one] at h7
  exact (div_le_div_of_nonneg_left hm0 h0 h7).trans (div_le_div_of_nonneg_right h8 h0.le)

end SpanningTreesIsometricSubgraphsNetwork
