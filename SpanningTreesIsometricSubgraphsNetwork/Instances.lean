/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import SpanningTreesIsometricSubgraphsNetwork.Recovery
public import SpanningTreesIsometricSubgraphsNetwork.ProjectionMinors
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# The contracted atomic graph and instances with all atoms

`proj_simple` carries projections between the gradient space of the contracted atomic graph, whose coordinates are the atoms, and the
gradient space of its underlying simple graph `H^s` (Lemma 8.1 (ii) with Lemma 7.3 (i) of the written proof). `mkInstance` is the
instance with unit widths whose reports are all atoms and the protected intervals of a given forest.
-/

@[expose] public section

open scoped Graph

noncomputable section

namespace SpanningTreesIsometricSubgraphsNetwork

variable {I : RecoveryInstance}

/-- The graph `H^s` of the instance. -/
abbrev hs (I : RecoveryInstance) : Graph V(I.atomicGraph) (Sym2 V(I.atomicGraph)) := simplification I.atomicGraph

theorem comp_mem (j : Fin (I.n + 1)) : comp I j ∈ V(I.atomicGraph) := ⟨j, trivial, rfl⟩

/-- The component of a position as a vertex of `H^s`. -/
def cv (I : RecoveryInstance) (j : Fin (I.n + 1)) : V(I.atomicGraph) := ⟨comp I j, comp_mem j⟩

theorem cv_surj (v : V(I.atomicGraph)) : ∃ j, cv I j = v := by
  obtain ⟨c, j, -, rfl⟩ := v; exact ⟨j, rfl⟩

theorem atomic_link {e : Sym2 (Fin (I.n + 1))} {a b} (h : I.atomicGraph.IsLink e a b) :
    ∃ r : Fin I.n, (a = comp I r.castSucc ∧ b = comp I r.succ) ∨ (a = comp I r.succ ∧ b = comp I r.castSucc) := by
  obtain ⟨i, j, ⟨h1, h2⟩, rfl, rfl⟩ := h
  have h3 : (SimpleGraph.pathGraph (I.n + 1)).Adj i j := by rwa [h1] at h2
  rw [SimpleGraph.pathGraph_adj] at h3
  rcases h3 with h3 | h3
  · refine ⟨⟨i, by omega⟩, Or.inl ⟨?_, ?_⟩⟩ <;> refine congrArg (comp I) (Fin.ext ?_) <;> simp [h3]
  · refine ⟨⟨j, by omega⟩, Or.inr ⟨?_, ?_⟩⟩ <;> refine congrArg (comp I) (Fin.ext ?_) <;> simp [h3]

theorem link_atomic (r : Fin I.n) : I.atomicGraph.IsLink s(r.castSucc, r.succ) (comp I r.castSucc) (comp I r.succ) :=
  ⟨r.castSucc, r.succ, ⟨rfl, SimpleGraph.pathGraph_adj.2 (Or.inl (by simp))⟩, rfl, rfl⟩

theorem hs_link {e : Sym2 V(I.atomicGraph)} {a b} (h : (hs I).IsLink e a b) :
    e = s(a, b) ∧ a ≠ b ∧ ∃ r : Fin I.n, (a = cv I r.castSucc ∧ b = cv I r.succ) ∨ (a = cv I r.succ ∧ b = cv I r.castSucc) := by
  obtain ⟨h1, h2, f, hf⟩ := simplification_link h
  obtain ⟨r, hr⟩ := atomic_link hf
  exact ⟨h1, h2, r, hr.imp (fun h => ⟨Subtype.ext h.1, Subtype.ext h.2⟩) fun h => ⟨Subtype.ext h.1, Subtype.ext h.2⟩⟩

theorem link_hs {r : Fin I.n} (h : cv I r.castSucc ≠ cv I r.succ) : (hs I).IsLink s(cv I r.castSucc, cv I r.succ) (cv I r.castSucc) (cv I r.succ) :=
  ⟨rfl, by rw [SimpleGraph.mem_edgeSet]; exact ⟨h, _, link_atomic r⟩⟩

theorem hs_finite (I : RecoveryInstance) : IsFiniteLoopless (hs I) := by
  have : Finite (intervalGraph I.guarded).ConnectedComponent := Quot.finite _
  have : Finite V(I.atomicGraph) := Subtype.finite
  have : (hs I).Simple := simplification_simple _
  exact ⟨Set.toFinite _, Set.toFinite _, inferInstance⟩

theorem hs_reach (j : Fin (I.n + 1)) : Reach (hs I) (cv I 0) (cv I j) := by
  induction j using Fin.induction with
  | zero => exact Reach.refl trivial
  | succ j ih =>
    by_cases h : cv I j.castSucc = cv I j.succ
    · rwa [← h]
    · exact ih.trans (Reach.of_link (link_hs h))

theorem hs_conn (I : RecoveryInstance) : IsConn (hs I) :=
  isConn_of_center (c := cv I 0) trivial fun v _ => by
    obtain ⟨j, rfl⟩ := cv_surj v
    exact (hs_reach j).symm

/-- Lemma 8.1 (ii) with Lemma 7.3 (i). -/
theorem proj_simple {tl hd : E(hs I) → V(I.atomicGraph)} (ho : IsOrientation (hs I) tl hd) {c : ℝ} (hc : 0 ≤ c) :
    Proj (atomGrad I) (fun _ => 1) c ↔ Proj (grad tl hd) (fun _ => 1) c := by
  have hinj : Function.Injective (Subtype.val : V(I.atomicGraph) → _) := Subtype.val_injective
  rw [← grad_injective (t := tl) (h := hd) hinj]
  have hA : ∀ k : E(hs I), ∃ F : (Fin I.n → ℝ) →ₗ[ℝ] ℝ, (∀ p : (intervalGraph I.guarded).ConnectedComponent → ℝ,
      F (fun r => p (comp I r.succ) - p (comp I r.castSucc)) = p (hd k) - p (tl k)) ∧ ∀ x, InBall (fun _ => 1) x → |F x| ≤ 1 := by
    intro k
    obtain ⟨-, -, r, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hs_link (ho k)
    · exact ⟨LinearMap.proj r, fun p => by rw [h1, h2]; rfl, fun x hx => hx r⟩
    · refine ⟨-LinearMap.proj r, fun p => by rw [h1, h2]; simp [cv], fun x hx => ?_⟩
      rw [LinearMap.neg_apply, abs_neg]; exact hx r
  have hB : ∀ r : Fin I.n, ∃ F : (E(hs I) → ℝ) →ₗ[ℝ] ℝ, (∀ p : (intervalGraph I.guarded).ConnectedComponent → ℝ,
      F (fun k => p (hd k) - p (tl k)) = p (comp I r.succ) - p (comp I r.castSucc)) ∧ ∀ x, InBall (fun _ => 1) x → |F x| ≤ 1 := by
    intro r
    by_cases h : cv I r.castSucc = cv I r.succ
    · have h' : comp I r.castSucc = comp I r.succ := congrArg Subtype.val h
      exact ⟨0, fun p => by rw [h']; simp, fun x _ => by simp⟩
    · have hl := link_hs h
      rcases (ho ⟨_, hl.edge_mem⟩).eq_and_eq_or_eq_and_eq hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨LinearMap.proj ⟨_, hl.edge_mem⟩, fun p => by rw [LinearMap.proj_apply, h1, h2]; rfl, fun x hx => hx _⟩
      · refine ⟨-LinearMap.proj ⟨_, hl.edge_mem⟩, fun p => by rw [LinearMap.neg_apply, LinearMap.proj_apply, h1, h2]; simp [cv], fun x hx => ?_⟩
        rw [LinearMap.neg_apply, abs_neg]; exact hx _
  exact ⟨fun h => h.of_functionals hc hA hB, fun h => h.of_functionals hc hB hA⟩

/-! ### Instances with all atoms -/

/-- The atoms as intervals. -/
def atoms (n : ℕ) : Finset (Fin (n + 1) × Fin (n + 1)) := Finset.univ.image fun r : Fin n => (r.castSucc, r.succ)

theorem mem_atoms {n : ℕ} {e : Fin (n + 1) × Fin (n + 1)} : e ∈ atoms n ↔ ∃ r : Fin n, (r.castSucc, r.succ) = e := by simp [atoms]

/-- The instance with unit widths whose reports are the atoms and the intervals of the forest `B`, which are protected. -/
def mkInstance (n : ℕ) (hn : 2 ≤ n) (B : Finset (Fin (n + 1) × Fin (n + 1))) (hlt : ∀ e ∈ B, e.1 < e.2) (hf : (0, Fin.last n) ∈ B)
    (hB : (intervalGraph B).IsAcyclic) : RecoveryInstance where
  n := n
  two_le := hn
  reports := atoms n ∪ B
  lt e he := by
    rcases Finset.mem_union.1 he with he | he
    · obtain ⟨r, rfl⟩ := mem_atoms.1 he; exact Fin.castSucc_lt_succ
    · exact hlt e he
  connected := by
    refine (SimpleGraph.connected_pathGraph_add_one n).mono fun i j hij => intervalGraph_adj.2 ⟨hij.ne, ?_⟩
    rw [SimpleGraph.pathGraph_adj] at hij
    refine hij.imp (fun h => ?_) fun h => ?_ <;> refine Finset.mem_union_left _ (mem_atoms.2 ?_)
    · exact ⟨⟨i, by omega⟩, Prod.ext (Fin.ext rfl) (Fin.ext (by simp [h]))⟩
    · exact ⟨⟨j, by omega⟩, Prod.ext (Fin.ext rfl) (Fin.ext (by simp [h]))⟩
  width _ := 1
  width_pos _ _ := one_pos
  guarded := B
  guarded_subset := Finset.subset_union_right
  forest := hB
  full := hf

section
variable {n : ℕ} {hn : 2 ≤ n} {B : Finset (Fin (n + 1) × Fin (n + 1))} {hlt : ∀ e ∈ B, e.1 < e.2} {hf : (0, Fin.last n) ∈ B}
  {hB : (intervalGraph B).IsAcyclic}

theorem mk_unit : (mkInstance n hn B hlt hf hB).IsUnitWidth := fun _ _ => rfl

theorem mk_atomic : (mkInstance n hn B hlt hf hB).IsAtomicOrGuarded := fun e he => by
  rcases Finset.mem_union.1 he with he | he
  · obtain ⟨r, rfl⟩ := mem_atoms.1 he
    exact Or.inl (by simp)
  · exact Or.inr he

theorem mk_atoms (r : Fin n) : (r.castSucc, r.succ) ∈ (mkInstance n hn B hlt hf hB).reports :=
  Finset.mem_union_left _ (mem_atoms.2 ⟨r, rfl⟩)

/-- The property `U` from potentials. -/
theorem uprop_of_potential {I : RecoveryInstance} (h1 : I.IsUnitWidth) {u : ℝ}
    (h : ∀ ξ : Fin (I.n + 1) × Fin (I.n + 1) → ℝ, (∀ e ∈ I.guarded, |ξ e| ≤ 1) →
      ∃ φ : Fin (I.n + 1) → ℝ, (∀ e ∈ I.guarded, φ e.2 - φ e.1 = ξ e) ∧ ∀ r : Fin I.n, |φ r.succ - φ r.castSucc| ≤ u) : UProp I u := by
  intro ξ hξ
  obtain ⟨φ, h2, h3⟩ := h ξ fun e he => by rw [← h1 e (guarded_mem he)]; exact hξ e he
  exact ⟨ofPot φ, fun e he => by rw [intervalSum_ofPot _ (I.lt e (guarded_mem he)).le, h2 e he], h3⟩

end

end SpanningTreesIsometricSubgraphsNetwork
