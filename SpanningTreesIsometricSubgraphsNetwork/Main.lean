/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import SpanningTreesIsometricSubgraphsNetwork.Adhesion
public import SpanningTreesIsometricSubgraphsNetwork.ClassStretch
public import SpanningTreesIsometricSubgraphsNetwork.Contraction
public import SpanningTreesIsometricSubgraphsNetwork.DiamondHeight
public import SpanningTreesIsometricSubgraphsNetwork.DiamondLower
public import SpanningTreesIsometricSubgraphsNetwork.GraphProjections
public import SpanningTreesIsometricSubgraphsNetwork.Ladders
public import SpanningTreesIsometricSubgraphsNetwork.MinorLevel
public import SpanningTreesIsometricSubgraphsNetwork.PartOne
public import SpanningTreesIsometricSubgraphsNetwork.Prices
public import SpanningTreesIsometricSubgraphsNetwork.Recovery
public import SpanningTreesIsometricSubgraphsNetwork.SmallExamples
public import SpanningTreesIsometricSubgraphsNetwork.StretchFacts
public import SpanningTreesIsometricSubgraphsNetwork.StretchMinor
public import SpanningTreesIsometricSubgraphsNetwork.SubdivisionPrice

/-!
# The whole theorem

The theorem `extension_substitution_recovery` is the conjunction of the statements of Parts (I) to (V). Each of them is proved as a
theorem of its own in one of the imported modules.
-/

@[expose] public section

open scoped Graph

noncomputable section

namespace SpanningTreesIsometricSubgraphsNetwork

/-- The whole theorem: the conjunction of the statements of Parts (I) to (V), in the order in which they are stated one by
one below, with all their hypotheses. The constants are `K = 4000`, `2K + 1 = 8001`, `c_1 = 3(2K + 1) = 24003`,
`C_0 = 2(2K + 1) = 16002`, `C = 10^5` and `c = 1/18`. -/
theorem extension_substitution_recovery :
    (∀ {α β : Type} (G X : Graph α β) (ℓ : β → ℝ) (A M : ℝ) (μX : PMF (Graph α β)),
        IsFiniteLoopless G →
        IsConn G →
        (∀ e ∈ E(G), 0 < ℓ e) →
        IsConn X →
        IsIsometric X G ℓ →
        1 ≤ A →
        1 ≤ M →
        IsTreeLaw X μX →
        stretch X ℓ μX ≤ A →
        (∀ F, IsComponent F (G.deleteVerts V(X)) → ∃ ν, IsTreeLaw F ν ∧ stretch F ℓ ν ≤ M) →
          ∃ μ : PMF (Graph α β), IsTreeLaw G μ ∧ stretch G ℓ μ ≤ 8001 * A * M ∧ 8001 * A * M ≤ 10 ^ 5 * A * M ∧
            μ.map (fun T => X.restrict E(T)) = μX) ∧
    (∀ {α β : Type} (G : Graph α β) (ℓ : β → ℝ) (M : ℝ) (x y : α) (p : List (β × α)),
        IsFiniteLoopless G →
        IsConn G →
        (∀ e ∈ E(G), 0 < ℓ e) →
        IsPath G x p y →
        walkLength ℓ p = pathDist G ℓ x y →
        1 ≤ M →
        (∀ F, IsComponent F (G.deleteVerts {v | v ∈ walkSupport x p}) → ∃ ν, IsTreeLaw F ν ∧ stretch F ℓ ν ≤ M) →
          ∃ μ : PMF (Graph α β), IsTreeLaw G μ ∧ stretch G ℓ μ ≤ 8001 * M ∧ ∀ T ∈ μ.support, ∀ a ∈ p, a.1 ∈ E(T)) ∧
    (∀ (k : ℕ) {α β : Type} (G : Graph α β),
          (∀ H : Graph α β, H ≤ G → (classU k G → classU k H) ∧ (classV k G → classV k H)) ∧
            ∀ (α' β' : Type) (Z : Graph α' β'), IsMinor Z G →
              (classU k G → classU (2 * k) Z) ∧ (classV k G → classV (2 * k) Z)) ∧
    (∀ (k : ℕ),
        1 ≤ k →
          (∃ (α β : Type) (G : Graph α β) (e : β) (x y : α), G.IsLink e x y ∧ classU k G ∧ ¬ classU k (contractEdge G x y)) ∧
          (∃ (α β : Type) (G : Graph α β) (e : β) (x y : α), G.IsLink e x y ∧ classV k G ∧ ¬ classV k (contractEdge G x y)) ∧
          ¬ IsMinorClosed (classU k) ∧ ¬ IsMinorClosed (classV k)) ∧
    (IsLeast {m : ℕ | ∃ (α β : Type) (G : Graph α β) (e : β) (x y : α), V(G).ncard = m ∧ G.IsLink e x y ∧
        classU 1 G ∧ ¬ classU 1 (contractEdge G x y)} 7 ∧
      IsLeast {m : ℕ | ∃ (α β α' β' : Type) (G : Graph α β) (Z : Graph α' β'), V(G).ncard = m ∧ IsMinor Z G ∧
        classU 1 G ∧ ¬ classU 1 Z} 7 ∧
      IsLeast {m : ℕ | ∃ (α β : Type) (G : Graph α β) (e : β) (x y : α), V(G).ncard = m ∧ G.IsLink e x y ∧
        classV 1 G ∧ ¬ classV 1 (contractEdge G x y)} 8 ∧
      IsLeast {m : ℕ | ∃ (α β α' β' : Type) (G : Graph α β) (Z : Graph α' β'), V(G).ncard = m ∧ IsMinor Z G ∧
        classV 1 G ∧ ¬ classV 1 Z} 8) ∧
    (∀ (k : ℕ) {α β : Type} (G : Graph α β),
        IsConn G →
        E(G).Nonempty →
          (classU k G → treeStretchSup G ≤ 24003 ^ k ∧ (24003 : EReal) ^ k ≤ (10 ^ 5) ^ k) ∧
          (classV k G → treeStretchSup G ≤ 24003 ^ k * 16002 * (1 + diamondHeight G) ∧
            24003 ^ k * 16002 * (1 + diamondHeight G) ≤ (10 ^ 5) ^ (k + 1) * (1 + diamondHeight G))) ∧
    (∀ {α β α' β' : Type} (G : Graph α β) (Z : Graph α' β'),
        IsFiniteLoopless G →
        IsConn G →
        IsConn Z →
        E(Z).Nonempty →
        IsMinor Z G →
          treeStretchSup Z ≤ treeStretchSup G) ∧
    (∀ (k : ℕ) {α β α' β' : Type} (G : Graph α β) (Z : Graph α' β'),
        IsConn Z →
        E(Z).Nonempty →
        IsMinor Z G →
          (classU k G → treeStretchSup Z ≤ (10 ^ 5) ^ k) ∧
          (classV k G → treeStretchSup Z ≤
            min ((10 ^ 5) ^ (k + 1) * (1 + diamondHeight G)) ((10 ^ 5) ^ (2 * k + 1) * (1 + diamondHeight Z)))) ∧
    (∀ (a i m : ℕ) {α β : Type} (G : Graph α β) (X : Fin m → Set α),
        IsFiniteLoopless G →
        1 ≤ a →
        IsPathDecomposition G X →
        adhesion X ≤ a →
          ((∀ j, classU i (G.induce (X j))) → classU (i + a - 1) G) ∧
          ((∀ j, classV i (G.induce (X j))) → classV (i + a - 1) G)) ∧
    (∀ {α β : Type} (G : Graph α β),
        IsFiniteLoopless G →
          (pathwidth G = 0 → classU 0 G) ∧
          (∀ p : ℕ, 1 ≤ p → classU (p - 1) G → classU p G) ∧
          ∀ p : ℕ, 1 ≤ p → pathwidth G ≤ p →
            classU (p - 1) G ∧ classU p G ∧
              (IsConn G → E(G).Nonempty →
                treeStretchSup G ≤ 24003 ^ (p - 1) ∧ (24003 : EReal) ^ (p - 1) ≤ (10 ^ 5) ^ p)) ∧
    (∀ (k : ℕ) {α β : Type} (G : Graph α β),
        apexClass k G →
          classV k G) ∧
    (∀ (h : ℕ),
          classV 1 (decoratedLadder h) ∧ treeStretchSup (decoratedLadder h) ≤ 8001 * 4002 ∧
            diamondHeight (decoratedLadder h) ≤ 4 * 8001 * 4002 ∧
            ∀ r : ℕ, 3 * r ≤ h → ¬ pathDeletionClass r (decoratedLadder h)) ∧
    (∀ {α β : Type} (G : Graph α β),
        IsFiniteLoopless G →
        IsConn G →
        E(G).Nonempty →
          (1 + diamondHeight G) / 4 ≤ projectionNormSup G ∧ projectionNormSup G ≤ treeStretchSup G) ∧
    (∀ {α β : Type} (G : Graph α β) [Fintype V(G)] [Fintype E(G)] (ℓ : β → ℝ) (tl hd : E(G) → α),
        G.Loopless →
        IsConn G →
        E(G).Nonempty →
        (∀ e ∈ E(G), 0 < ℓ e) →
        IsOrientation G tl hd →
          IsLeast {r : ℝ | ∃ P, IsGradientProjection tl hd P ∧ r = operatorNorm ℓ P} (projectionNorm G ℓ) ∧
          IsLeast {r : ℝ | ∃ Q, IsLinearRouting tl hd Q ∧ r = routingRatio ℓ tl hd Q} (projectionNorm G ℓ)) ∧
    (∀ {α β : Type} (G : Graph α β),
        IsFiniteLoopless G →
        IsConn G →
        E(G).Nonempty →
          projectionNormSup G / 4 ≤ subdivisionPrice G ∧ subdivisionPrice G ≤ 5 + 2 * projectionNormSup G ∧
            ∃ I : RecoveryInstance, I.IsUnitWidth ∧ I.IsAtomicOrGuarded ∧ IsSubdivision (simplification I.atomicGraph) G ∧
              projectionNormSup G / 4 ≤ I.price ∧ (1 + diamondHeight G) / 16 ≤ I.price) ∧
    (∀ (k : ℕ) (KK : GraphClass),
        (∃ (α β : Type) (G : Graph α β), KK G) →
        (∀ (α β : Type) (G : Graph α β), KK G → classV k G ∧ IsConn G ∧ E(G).Nonempty) →
          List.TFAE [supOver KK diamondHeight < ⊤, supOver KK treeStretchSup < ⊤, supOver KK projectionNormSup < ⊤,
            supOver KK subdivisionPrice < ⊤]) ∧
    (∀ (k : ℕ) (CC : GraphClass) {W : Type} [Finite W] (J : SimpleGraph W),
        IsMinorClosed CC →
        (∀ (α β : Type) (G : Graph α β), CC G → classV k G) →
        CC (Graph.noEdge (Set.univ : Set Unit) Empty) →
        (Nonempty W ∨ ∃ (α β : Type) (G : Graph α β), CC G ∧ E(G).Nonempty) →
          (1 / 18) * (1 + min (supOver CC diamondHeight) (Real.log (1 + matchingNumber J) : ℝ)) ≤ crossingPrice CC J ∧
          crossingPrice CC J ≤ (10 ^ 5) ^ (k + 1) * (1 + min (supOver CC diamondHeight) (Real.log (1 + matchingNumber J) : ℝ))) ∧
    (∀ (k : ℕ) (CC : GraphClass),
        IsMinorClosed CC →
        (∀ (α β : Type) (G : Graph α β), CC G → classV k G) →
        CC (Graph.noEdge (Set.univ : Set Unit) Empty) →
          (1 / 18) * (1 + supOver CC diamondHeight) ≤ classPrice CC ∧
          classPrice CC ≤ (10 ^ 5) ^ (k + 1) * (1 + supOver CC diamondHeight) ∧
          (classPrice CC = ⊤ ↔ supOver CC diamondHeight = ⊤)) ∧
    (∀ (k : ℕ) (CC : GraphClass) {W : Type} [Finite W] (J : SimpleGraph W),
        IsMinorClosed CC →
        (∀ (α β : Type) (G : Graph α β), CC G → classV k G) →
        CC (Graph.noEdge (Set.univ : Set Unit) Empty) →
        (Nonempty W ∨ ∃ (α β : Type) (G : Graph α β), CC G ∧ E(G).Nonempty) →
          ∃ I : RecoveryInstance, I.IsUnitWidth ∧ I.IsAtomicOrGuarded ∧ I.HasMatchingCrossings ∧
            CC (simplification I.atomicGraph) ∧ I.crossingGraph.IsContained J ∧
            (1 / 18) * (1 + min (supOver CC diamondHeight) (Real.log (1 + matchingNumber J) : ℝ)) ≤ I.price) ∧
    (∀ (k : ℕ) (CC : GraphClass),
        IsMinorClosed CC →
        (∀ (α β : Type) (G : Graph α β), CC G → classV k G) →
        CC (Graph.noEdge (Set.univ : Set Unit) Empty) →
          (supOver CC diamondHeight < ⊤ → ∃ I : RecoveryInstance, I.IsUnitWidth ∧ I.IsAtomicOrGuarded ∧ I.HasMatchingCrossings ∧
            CC (simplification I.atomicGraph) ∧ (1 / 18) * (1 + supOver CC diamondHeight) ≤ I.price) ∧
          (supOver CC diamondHeight = ⊤ → ∀ r : ℝ, ∃ I : RecoveryInstance, I.IsUnitWidth ∧ I.IsAtomicOrGuarded ∧ I.HasMatchingCrossings ∧
            CC (simplification I.atomicGraph) ∧ (r : EReal) ≤ I.price)) :=
  ⟨@isometric_extension,
    @shortest_path_extension,
    @classes_subgraphs_and_minors,
    @classes_not_contraction_closed,
    @smallest_contraction_failures,
    @class_stretch_bounds,
    @stretch_minor_monotone,
    @minor_stretch_bounds,
    @bounded_adhesion,
    @bounded_pathwidth,
    @apex_subset_classV,
    @decorated_ladders,
    @diamond_projection_stretch,
    @routing_duality,
    @subdivision_price_bounds,
    @four_bounded_quantities,
    @crossing_price_bounds,
    @class_price_bounds,
    @crossing_price_attained,
    @class_price_attained⟩

end SpanningTreesIsometricSubgraphsNetwork
