/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import SpanningTreesIsometricSubgraphsNetwork.Expressions
public import SpanningTreesIsometricSubgraphsNetwork.Blocks

/-!
# Expressions and networks

`Real X G s t` says that the series-parallel expression `X` describes the graph `G` with the terminals `s` and `t`. The states
of `X` then determine edge sets of `G`. A connected state gives a spanning tree. For a separated state the terminals are joined
outside these edges by an additional walk of length `D`. The values of `Expr.cst` are the lengths of walks between the ends of the
leaves in the resulting graph (`Real.cost`). So the random states of `Expressions.lean` become random
spanning trees of `G` (`Real.str`).
-/

@[expose] public section

open scoped Graph

noncomputable section

namespace SpanningTreesIsometricSubgraphsNetwork

variable {α β : Type} {G K G₁ G₂ : Graph α β} {X Y : Expr β} {s t c : α} {ℓ : β → ℝ}

/-- The graph `G` is the union of `G₁` and `G₂`, which have no common edge and whose common vertices are those of `C`. -/
structure Glue (G G₁ G₂ : Graph α β) (C : Set α) : Prop where
  verts : V(G) = V(G₁) ∪ V(G₂)
  inter : V(G₁) ∩ V(G₂) = C
  edges : Disjoint E(G₁) E(G₂)
  link : ∀ e x y, G.IsLink e x y ↔ G₁.IsLink e x y ∨ G₂.IsLink e x y

theorem Glue.le₁ {C : Set α} (h : Glue G G₁ G₂ C) : G₁ ≤ G :=
  ⟨by rw [h.verts]; exact Set.subset_union_left, fun e x y hl => (h.link e x y).2 (Or.inl hl)⟩

theorem Glue.le₂ {C : Set α} (h : Glue G G₁ G₂ C) : G₂ ≤ G :=
  ⟨by rw [h.verts]; exact Set.subset_union_right, fun e x y hl => (h.link e x y).2 (Or.inr hl)⟩

theorem Glue.edgeSet {C : Set α} (h : Glue G G₁ G₂ C) : E(G) = E(G₁) ∪ E(G₂) := by
  ext e
  constructor
  · intro he
    obtain ⟨x, y, hl⟩ := Graph.exists_isLink_of_mem_edgeSet he
    exact ((h.link e x y).1 hl).imp (fun h => h.edge_mem) fun h => h.edge_mem
  · rintro (he | he)
    · exact h.le₁.edgeSet_mono he
    · exact h.le₂.edgeSet_mono he

/-- The expression `X` describes the graph `G` with the terminals `s` and `t`. -/
inductive Real : Expr β → Graph α β → α → α → Prop
  | leaf {G : Graph α β} {s t : α} {e : β} (hst : s ≠ t) (hV : V(G) = {s, t}) (hE : E(G) = {e}) (hl : G.IsLink e s t) :
      Real (.leaf e) G s t
  | ser {X Y : Expr β} {G G₁ G₂ : Graph α β} {s t c : α} (hst : s ≠ t) (h₁ : Real X G₁ s c) (h₂ : Real Y G₂ c t)
      (h : Glue G G₁ G₂ {c}) : Real (.ser X Y) G s t
  | par {X Y : Expr β} {G G₁ G₂ : Graph α β} {s t : α} (h₁ : Real X G₁ s t) (h₂ : Real Y G₂ s t)
      (h : Glue G G₁ G₂ {s, t}) : Real (.par X Y) G s t

theorem Real.mem (h : Real X G s t) : s ∈ V(G) ∧ t ∈ V(G) ∧ s ≠ t := by
  induction h with
  | leaf hst hV hE hl => exact ⟨hl.left_mem, hl.right_mem, hst⟩
  | ser hst _ _ h ih₁ ih₂ => exact ⟨h.le₁.vertexSet_mono ih₁.1, h.le₂.vertexSet_mono ih₂.2.1, hst⟩
  | par _ _ h ih₁ ih₂ => exact ⟨h.le₁.vertexSet_mono ih₁.1, h.le₁.vertexSet_mono ih₁.2.1, ih₁.2.2⟩

theorem Real.exists_leaf (h : Real X G s t) : ∀ e ∈ E(G), ∃ f, X.lab f = e := by
  induction h with
  | leaf hst hV hE hl => intro e he; rw [hE, Set.mem_singleton_iff] at he; exact ⟨(), he.symm⟩
  | ser _ _ _ h ih₁ ih₂ =>
    intro e he
    rw [h.edgeSet] at he
    rcases he with he | he
    · obtain ⟨f, hf⟩ := ih₁ e he; exact ⟨Sum.inl f, hf⟩
    · obtain ⟨f, hf⟩ := ih₂ e he; exact ⟨Sum.inr f, hf⟩
  | par _ _ h ih₁ ih₂ =>
    intro e he
    rw [h.edgeSet] at he
    rcases he with he | he
    · obtain ⟨f, hf⟩ := ih₁ e he; exact ⟨Sum.inl f, hf⟩
    · obtain ⟨f, hf⟩ := ih₂ e he; exact ⟨Sum.inr f, hf⟩

theorem Real.lab_mem (h : Real X G s t) : ∀ f, X.lab f ∈ E(G) := by
  induction h with
  | leaf hst hV hE hl => intro f; exact hl.edge_mem
  | ser _ _ _ h ih₁ ih₂ =>
    rintro (f | f)
    · exact h.le₁.edgeSet_mono (ih₁ f)
    · exact h.le₂.edgeSet_mono (ih₂ f)
  | par _ _ h ih₁ ih₂ =>
    rintro (f | f)
    · exact h.le₁.edgeSet_mono (ih₁ f)
    · exact h.le₂.edgeSet_mono (ih₂ f)

namespace Expr

/-- The edges of a state. -/
def edg : (X : Expr β) → (St X true → Set β) × (St X false → Set β)
  | leaf e => (fun _ => {e}, fun _ => ∅)
  | ser X Y => (fun c => (edg X).1 c.1 ∪ (edg Y).1 c.2,
      fun c => Sum.elim (fun c => (edg X).2 c.1 ∪ (edg Y).1 c.2) (fun c => (edg X).1 c.1 ∪ (edg Y).2 c.2) c)
  | par X Y => (fun c => Sum.elim (fun c => (edg X).1 c.1 ∪ (edg Y).2 c.2) (fun c => (edg X).2 c.1 ∪ (edg Y).1 c.2) c,
      fun c => (edg X).2 c.1 ∪ (edg Y).2 c.2)

end Expr

theorem Real.edg_sub (h : Real X G s t) : (∀ c, (Expr.edg X).1 c ⊆ E(G)) ∧ ∀ c, (Expr.edg X).2 c ⊆ E(G) := by
  induction h with
  | leaf hst hV hE hl => exact ⟨fun c => hE.ge, fun c => Set.empty_subset _⟩
  | ser _ _ _ h ih₁ ih₂ =>
    rw [h.edgeSet]
    refine ⟨fun c => Set.union_subset_union (ih₁.1 _) (ih₂.1 _), ?_⟩
    rintro (c | c)
    · exact Set.union_subset_union (ih₁.2 _) (ih₂.1 _)
    · exact Set.union_subset_union (ih₁.1 _) (ih₂.2 _)
  | par _ _ h ih₁ ih₂ =>
    rw [h.edgeSet]
    refine ⟨?_, fun c => Set.union_subset_union (ih₁.2 _) (ih₂.2 _)⟩
    rintro (c | c)
    · exact Set.union_subset_union (ih₁.1 _) (ih₂.2 _)
    · exact Set.union_subset_union (ih₁.2 _) (ih₂.1 _)

theorem Glue.restrict₁ {C : Set α} (h : Glue G G₁ G₂ C) {F F' : Set β} (hF : F ⊆ F') : G₁.restrict F ≤ G.restrict F' :=
  ⟨h.le₁.vertexSet_mono, fun _ _ _ hl => ⟨hF hl.1, hl.2.mono h.le₁⟩⟩

theorem Glue.restrict₂ {C : Set α} (h : Glue G G₁ G₂ C) {F F' : Set β} (hF : F ⊆ F') : G₂.restrict F ≤ G.restrict F' :=
  ⟨h.le₂.vertexSet_mono, fun _ _ _ hl => ⟨hF hl.1, hl.2.mono h.le₂⟩⟩

/-- The number of vertices and of edges of a glued graph. -/
theorem Glue.card {C : Set α} (h : Glue G G₁ G₂ C) (hG : IsFiniteLoopless G) {A B : Set β} (hA : A ⊆ E(G₁)) (hB : B ⊆ E(G₂)) :
    V(G).ncard + C.ncard = V(G₁).ncard + V(G₂).ncard ∧ (A ∪ B).ncard = A.ncard + B.ncard := by
  constructor
  · rw [h.verts, ← h.inter]
    exact Set.ncard_union_add_ncard_inter _ _ (hG.1.subset h.le₁.vertexSet_mono) (hG.1.subset h.le₂.vertexSet_mono)
  · exact Set.ncard_union_eq (h.edges.mono hA hB) (hG.2.1.subset (hA.trans h.le₁.edgeSet_mono))
      (hG.2.1.subset (hB.trans h.le₂.edgeSet_mono))

theorem Real.card (h : Real X G s t) (hG : IsFiniteLoopless G) :
    (∀ c, ((Expr.edg X).1 c).ncard + 1 = V(G).ncard) ∧ ∀ c, ((Expr.edg X).2 c).ncard + 2 = V(G).ncard := by
  induction h with
  | leaf hst hV hE hl =>
    rw [hV, Set.ncard_pair hst]
    exact ⟨fun c => by change ({_} : Set β).ncard + 1 = 2; rw [Set.ncard_singleton],
      fun c => by change (∅ : Set β).ncard + 2 = 2; rw [Set.ncard_empty]⟩
  | ser _ h₁ h₂ h ih₁ ih₂ =>
    have i₁ := ih₁ (hG.mono h.le₁)
    have i₂ := ih₂ (hG.mono h.le₂)
    refine ⟨fun c => ?_, ?_⟩
    · have := h.card hG (h₁.edg_sub.1 c.1) (h₂.edg_sub.1 c.2)
      rw [Set.ncard_singleton] at this
      have h3 := i₁.1 c.1
      have h4 := i₂.1 c.2
      change (_ ∪ _ : Set β).ncard + 1 = _
      omega
    · rintro (c | c)
      · have := h.card hG (h₁.edg_sub.2 c.1) (h₂.edg_sub.1 c.2)
        rw [Set.ncard_singleton] at this
        have h3 := i₁.2 c.1
        have h4 := i₂.1 c.2
        change (_ ∪ _ : Set β).ncard + 2 = _
        omega
      · have := h.card hG (h₁.edg_sub.1 c.1) (h₂.edg_sub.2 c.2)
        rw [Set.ncard_singleton] at this
        have h3 := i₁.1 c.1
        have h4 := i₂.2 c.2
        change (_ ∪ _ : Set β).ncard + 2 = _
        omega
  | par h₁ h₂ h ih₁ ih₂ =>
    have i₁ := ih₁ (hG.mono h.le₁)
    have i₂ := ih₂ (hG.mono h.le₂)
    refine ⟨?_, fun c => ?_⟩
    · rintro (c | c)
      · have := h.card hG (h₁.edg_sub.1 c.1) (h₂.edg_sub.2 c.2)
        rw [Set.ncard_pair h₁.mem.2.2] at this
        have h3 := i₁.1 c.1
        have h4 := i₂.2 c.2
        change (_ ∪ _ : Set β).ncard + 1 = _
        omega
      · have := h.card hG (h₁.edg_sub.2 c.1) (h₂.edg_sub.1 c.2)
        rw [Set.ncard_pair h₁.mem.2.2] at this
        have h3 := i₁.2 c.1
        have h4 := i₂.1 c.2
        change (_ ∪ _ : Set β).ncard + 1 = _
        omega
    · have := h.card hG (h₁.edg_sub.2 c.1) (h₂.edg_sub.2 c.2)
      rw [Set.ncard_pair h₁.mem.2.2] at this
      have h3 := i₁.2 c.1
      have h4 := i₂.2 c.2
      change (_ ∪ _ : Set β).ncard + 2 = _
      omega

/-- There is a walk of length `r` from `x` to `y`. -/
def Wk (G : Graph α β) (ℓ : β → ℝ) (x y : α) (r : ℝ) : Prop := ∃ p, IsWalk G x p y ∧ walkLength ℓ p = r

theorem Wk.mono {x y : α} {r : ℝ} (h : Wk G ℓ x y r) (hle : G ≤ K) : Wk K ℓ x y r := by
  obtain ⟨p, h1, h2⟩ := h; exact ⟨p, h1.mono hle, h2⟩

theorem Wk.trans {x y z : α} {r r' : ℝ} (h : Wk G ℓ x y r) (h' : Wk G ℓ y z r') : Wk G ℓ x z (r + r') := by
  obtain ⟨p, h1, h2⟩ := h
  obtain ⟨q, h3, h4⟩ := h'
  exact ⟨p ++ q, h1.append h3, by rw [walkLength_append, h2, h4]⟩

theorem Wk.symm {x y : α} {r : ℝ} (h : Wk G ℓ x y r) : Wk G ℓ y x r := by
  obtain ⟨p, h1, h2⟩ := h
  obtain ⟨q, h3, h4, -⟩ := h1.reverse
  exact ⟨q, h3, by rw [h4, h2]⟩

theorem Wk.reach {x y : α} {r : ℝ} (h : Wk G ℓ x y r) : Reach G x y := ⟨_, h.choose_spec.1⟩

/-- In a connected state there is a walk of length `len` between the terminals. -/
theorem Real.walk (h : Real X G s t) (ℓ : β → ℝ) :
    ∀ c, Wk (G.restrict ((Expr.edg X).1 c)) ℓ s t (Expr.len ℓ X c) := by
  induction h with
  | leaf hst hV hE hl =>
    exact fun c => ⟨[(_, _)], isWalk_single (G := Graph.restrict _ _) ⟨rfl, hl⟩, by simp [walkLength]; rfl⟩
  | ser _ h₁ h₂ h ih₁ ih₂ =>
    exact fun c => ((ih₁ c.1).mono (h.restrict₁ Set.subset_union_left)).trans
      ((ih₂ c.2).mono (h.restrict₂ Set.subset_union_right))
  | par h₁ h₂ h ih₁ ih₂ =>
    rintro (c | c)
    · exact (ih₁ c.1).mono (h.restrict₁ Set.subset_union_left)
    · exact (ih₂ c.2).mono (h.restrict₂ Set.subset_union_right)

/-- Every vertex is joined to a terminal by the edges of a state. -/
theorem Real.near (h : Real X G s t) :
    (∀ c, ∀ v ∈ V(G), Reach (G.restrict ((Expr.edg X).1 c)) v s) ∧
      ∀ c, ∀ v ∈ V(G), Reach (G.restrict ((Expr.edg X).2 c)) v s ∨ Reach (G.restrict ((Expr.edg X).2 c)) v t := by
  -- it is enough to reach one of the terminals in a connected state
  suffices H : (∀ c, ∀ v ∈ V(G), Reach (G.restrict ((Expr.edg X).1 c)) v s ∨ Reach (G.restrict ((Expr.edg X).1 c)) v t) ∧
      ∀ c, ∀ v ∈ V(G), Reach (G.restrict ((Expr.edg X).2 c)) v s ∨ Reach (G.restrict ((Expr.edg X).2 c)) v t from
    ⟨fun c v hv => (H.1 c v hv).elim id fun h' => h'.trans ((h.walk (fun _ => 0) c).reach.symm), H.2⟩
  induction h with
  | @leaf G s t e hst hV hE hl =>
    have : ∀ F : Set β, ∀ v ∈ V(G), Reach (G.restrict F) v s ∨ Reach (G.restrict F) v t := fun F v hv => by
      have hv' := hv
      rw [hV] at hv'
      rcases hv' with rfl | rfl
      · exact Or.inl (Reach.refl hv)
      · exact Or.inr (Reach.refl hv)
    exact ⟨fun c => this _, fun c => this _⟩
  | ser _ h₁ h₂ h ih₁ ih₂ =>
    refine ⟨fun c v hv => ?_, ?_⟩
    · have hle₁ := h.restrict₁ (F := (Expr.edg _).1 c.1) (F' := (Expr.edg (Expr.ser _ _)).1 c) Set.subset_union_left
      have hle₂ := h.restrict₂ (F := (Expr.edg _).1 c.2) (F' := (Expr.edg (Expr.ser _ _)).1 c) Set.subset_union_right
      have w₁ := ((h₁.walk (fun _ => 0) c.1).reach.mono hle₁)
      rw [h.verts] at hv
      rcases hv with hv | hv
      · rcases ih₁.1 c.1 v hv with h3 | h3
        · exact Or.inl (h3.mono hle₁)
        · exact Or.inl ((h3.mono hle₁).trans w₁.symm)
      · rcases ih₂.1 c.2 v hv with h3 | h3
        · exact Or.inl ((h3.mono hle₂).trans w₁.symm)
        · exact Or.inr (h3.mono hle₂)
    · rintro (c | c) v hv
      · have hle₁ := h.restrict₁ (F := (Expr.edg _).2 c.1) (F' := (Expr.edg (Expr.ser _ _)).2 (Sum.inl c)) Set.subset_union_left
        have hle₂ := h.restrict₂ (F := (Expr.edg _).1 c.2) (F' := (Expr.edg (Expr.ser _ _)).2 (Sum.inl c)) Set.subset_union_right
        have w₂ := ((h₂.walk (fun _ => 0) c.2).reach.mono hle₂)
        rw [h.verts] at hv
        rcases hv with hv | hv
        · rcases ih₁.2 c.1 v hv with h3 | h3
          · exact Or.inl (h3.mono hle₁)
          · exact Or.inr ((h3.mono hle₁).trans w₂)
        · rcases ih₂.1 c.2 v hv with h3 | h3
          · exact Or.inr ((h3.mono hle₂).trans w₂)
          · exact Or.inr (h3.mono hle₂)
      · have hle₁ := h.restrict₁ (F := (Expr.edg _).1 c.1) (F' := (Expr.edg (Expr.ser _ _)).2 (Sum.inr c)) Set.subset_union_left
        have hle₂ := h.restrict₂ (F := (Expr.edg _).2 c.2) (F' := (Expr.edg (Expr.ser _ _)).2 (Sum.inr c)) Set.subset_union_right
        have w₁ := ((h₁.walk (fun _ => 0) c.1).reach.mono hle₁)
        rw [h.verts] at hv
        rcases hv with hv | hv
        · rcases ih₁.1 c.1 v hv with h3 | h3
          · exact Or.inl (h3.mono hle₁)
          · exact Or.inl ((h3.mono hle₁).trans w₁.symm)
        · rcases ih₂.2 c.2 v hv with h3 | h3
          · exact Or.inl ((h3.mono hle₂).trans w₁.symm)
          · exact Or.inr (h3.mono hle₂)
  | @par X Y G G₁ G₂ s t h₁ h₂ h ih₁ ih₂ =>
    have key : ∀ (A B : Set β) (v : α), v ∈ V(G) →
        (v ∈ V(G₁) → Reach (G₁.restrict A) v s ∨ Reach (G₁.restrict A) v t) →
        (v ∈ V(G₂) → Reach (G₂.restrict B) v s ∨ Reach (G₂.restrict B) v t) →
        Reach (G.restrict (A ∪ B)) v s ∨ Reach (G.restrict (A ∪ B)) v t := fun A B v hv hA hB => by
      rw [h.verts] at hv
      rcases hv with hv | hv
      · exact (hA hv).imp (fun h' => h'.mono (h.restrict₁ Set.subset_union_left)) fun h' => h'.mono (h.restrict₁ Set.subset_union_left)
      · exact (hB hv).imp (fun h' => h'.mono (h.restrict₂ Set.subset_union_right)) fun h' => h'.mono (h.restrict₂ Set.subset_union_right)
    refine ⟨?_, fun c v hv => key _ _ v hv (ih₁.2 c.1 v) (ih₂.2 c.2 v)⟩
    rintro (c | c) v hv
    · exact key _ _ v hv (ih₁.1 c.1 v) (ih₂.2 c.2 v)
    · exact key _ _ v hv (ih₁.2 c.1 v) (ih₂.1 c.2 v)

/-- The function `cst` gives the lengths of walks in every graph that contains the edges of the state and, for a separated
state, a walk of length `D` between the terminals. -/
theorem Real.cost (h : Real X G s t) (ℓ : β → ℝ) (f : X.Lf) : ∃ x y, G.IsLink (X.lab f) x y ∧
    (∀ c, ∀ K : Graph α β, G.restrict ((Expr.edg X).1 c) ≤ K → Wk K ℓ x y ((Expr.cst ℓ X).1 c f)) ∧
    ∀ c D, ∀ K : Graph α β, G.restrict ((Expr.edg X).2 c) ≤ K → Wk K ℓ s t D → Wk K ℓ x y ((Expr.cst ℓ X).2 c D f) := by
  induction h with
  | leaf hst hV hE hl =>
    exact ⟨_, _, hl, fun c K hK => ⟨[(_, _)], isWalk_single (hK.isLink_mono ⟨rfl, hl⟩),
      by simp [walkLength]; rfl⟩, fun c D K hK hD => hD⟩
  | ser _ h₁ h₂ h ih₁ ih₂ =>
    rcases f with f | f
    · obtain ⟨x, y, h3, h4, h5⟩ := ih₁ f
      refine ⟨x, y, h3.mono h.le₁, fun c K hK => h4 c.1 K ((h.restrict₁ Set.subset_union_left).trans hK), ?_⟩
      rintro (c | c) D K hK hD
      · exact h5 c.1 _ K ((h.restrict₁ Set.subset_union_left).trans hK)
          (hD.trans (((h₂.walk ℓ c.2).mono ((h.restrict₂ Set.subset_union_right).trans hK)).symm))
      · exact h4 c.1 K ((h.restrict₁ Set.subset_union_left).trans hK)
    · obtain ⟨x, y, h3, h4, h5⟩ := ih₂ f
      refine ⟨x, y, h3.mono h.le₂, fun c K hK => h4 c.2 K ((h.restrict₂ Set.subset_union_right).trans hK), ?_⟩
      rintro (c | c) D K hK hD
      · exact h4 c.2 K ((h.restrict₂ Set.subset_union_right).trans hK)
      · have := (((h₁.walk ℓ c.1).mono ((h.restrict₁ Set.subset_union_left).trans hK)).symm).trans hD
        rw [add_comm] at this
        exact h5 c.2 _ K ((h.restrict₂ Set.subset_union_right).trans hK) this
  | par h₁ h₂ h ih₁ ih₂ =>
    rcases f with f | f
    · obtain ⟨x, y, h3, h4, h5⟩ := ih₁ f
      refine ⟨x, y, h3.mono h.le₁, ?_, fun c D K hK hD => h5 c.1 D K ((h.restrict₁ Set.subset_union_left).trans hK) hD⟩
      rintro (c | c) K hK
      · exact h4 c.1 K ((h.restrict₁ Set.subset_union_left).trans hK)
      · exact h5 c.1 _ K ((h.restrict₁ Set.subset_union_left).trans hK)
          ((h₂.walk ℓ c.2).mono ((h.restrict₂ Set.subset_union_right).trans hK))
    · obtain ⟨x, y, h3, h4, h5⟩ := ih₂ f
      refine ⟨x, y, h3.mono h.le₂, ?_, fun c D K hK hD => h5 c.2 D K ((h.restrict₂ Set.subset_union_right).trans hK) hD⟩
      rintro (c | c) K hK
      · exact h5 c.2 _ K ((h.restrict₂ Set.subset_union_right).trans hK)
          ((h₁.walk ℓ c.1).mono ((h.restrict₁ Set.subset_union_left).trans hK))
      · exact h4 c.2 K ((h.restrict₂ Set.subset_union_right).trans hK)

theorem Real.tree (h : Real X G s t) (hG : IsFiniteLoopless G) (c : X.St true) :
    IsSpanningTree (G.restrict ((Expr.edg X).1 c)) G := by
  rw [isSpanningTree_restrict_iff, Set.inter_eq_right.2 (h.edg_sub.1 c)]
  exact ⟨isConn_of_center s h.mem.1 (h.near.1 c), (h.card hG).1 c⟩

theorem pathDist_congr_link {F : Graph α β} {e : β} {x y x' y' : α} (h : G.IsLink e x y) (h' : G.IsLink e x' y') :
    pathDist F ℓ x y = pathDist F ℓ x' y' := by
  rcases h.eq_and_eq_or_eq_and_eq h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact pathDist_comm

/-- The network of an expression has a random spanning tree with stretch linear in the index. -/
theorem Real.str (h : Real X G s t) (hG : IsFiniteLoopless G) (hℓ : ∀ e ∈ E(G), 0 < ℓ e) {n : ℕ} (hn : X.idx ≤ n) :
    Str G ℓ (30 * (n + 1) + 1) := by
  obtain ⟨⟨κ, -, h2⟩, -⟩ := Expr.exists_laws (ℓ := ℓ) n X hn fun f => hℓ _ (h.lab_mem f)
  refine ⟨κ.map (Expr.edg X).1, fun ω => h.tree hG _, fun e x y he => ?_⟩
  obtain ⟨f, rfl⟩ := h.exists_leaf e he.edge_mem
  obtain ⟨x', y', h3, h4, -⟩ := h.cost ℓ f
  rw [Law.E_map]
  refine le_trans (Law.E_mono κ.all_true fun c _ => ?_) (h2 f)
  rw [pathDist_congr_link he h3]
  obtain ⟨p, h5, h6⟩ := h4 c _ le_rfl
  rw [← h6]
  exact pathDist_le (fun e he => hℓ e (Graph.restrict_le.edgeSet_mono he)) h5

end SpanningTreesIsometricSubgraphsNetwork
