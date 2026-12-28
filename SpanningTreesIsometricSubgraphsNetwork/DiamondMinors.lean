/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import SpanningTreesIsometricSubgraphsNetwork.SeriesParallel
public import SpanningTreesIsometricSubgraphsNetwork.ExampleDiamond

/-!
# Diamond minors of expressions

An expression of index at least `2h` contains the recursive diamond `D_h` as a minor (`Real.diamond`): a series node with two
children of the same even index doubles the pattern in series, a parallel node with two children of the same odd index
doubles it in parallel, and all other nodes keep the pattern of a child. A simple graph is a minor of a loopless graph `G` if and
only if it is a minor of the underlying simple graph of `G` (`mnr_simplification`).
-/

@[expose] public section

open scoped Graph

noncomputable section

namespace SpanningTreesIsometricSubgraphsNetwork

variable {α β : Type} {G G₁ G₂ : Graph α β} {s t c : α} {X Y : Expr β}

/-- Balanced patterns between two sets of vertices, with all other branch sets in `W`. For even `n = 2h` the pattern gives
a model of `D_h` if `S`, `T` and `W` satisfy the conditions of `Ter`. -/
def Bal (G : Graph α β) : ℕ → Set α → Set α → Set α → Prop
  | 0, S, T, _ => ∃ x ∈ S, ∃ y ∈ T, ∃ e, G.IsLink e x y
  | n + 1, S, T, W => (n % 2 = 0 ∧ ∃ M U U' : Set α, M ⊆ W ∧ U ⊆ W ∧ U' ⊆ W ∧ IsConn (G.induce M) ∧ Disjoint M U ∧ Disjoint M U' ∧
      Disjoint U U' ∧ Bal G n S M U ∧ Bal G n M T U') ∨
    (n % 2 = 1 ∧ ∃ U U' : Set α, U ⊆ W ∧ U' ⊆ W ∧ Disjoint U U' ∧ Bal G n S T U ∧ Bal G n S T U')

theorem Bal.mono {G' : Graph α β} (hG : G ≤ G') {n : ℕ} : ∀ {S T W S' T' W' : Set α}, Bal G n S T W → S ⊆ S' → T ⊆ T' → W ⊆ W' →
    Bal G' n S' T' W' := by
  induction n with
  | zero =>
    rintro S T W S' T' W' ⟨x, hx, y, hy, e, he⟩ hS hT -
    exact ⟨x, hS hx, y, hT hy, e, he.mono hG⟩
  | succ n ih =>
    rintro S T W S' T' W' h hS hT hW
    rcases h with ⟨hn, M, U, U', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ | ⟨hn, U, U', h1, h2, h3, h4, h5⟩
    · exact Or.inl ⟨hn, M, U, U', h1.trans hW, h2.trans hW, h3.trans hW, conn_induce_mono h4 hG, h5, h6, h7,
        ih h8 hS subset_rfl subset_rfl, ih h9 subset_rfl hT subset_rfl⟩
    · exact Or.inr ⟨hn, U, U', h1.trans hW, h2.trans hW, h3, ih h4 hS hT subset_rfl, ih h5 hS hT subset_rfl⟩

/-- A pattern in a network whose end sets contain the terminals. -/
structure Ter (G : Graph α β) (n : ℕ) (s t : α) (S T W : Set α) : Prop where
  subS : S ⊆ V(G)
  subT : T ⊆ V(G)
  subW : W ⊆ V(G)
  left : s ∈ S
  right : t ∈ T
  connS : IsConn (G.induce S)
  connT : IsConn (G.induce T)
  disj : Disjoint S T
  disjS : Disjoint S W
  disjT : Disjoint T W
  bal : Bal G n S T W

theorem Glue.eq_of_mem {C : Set α} (h : Glue G G₁ G₂ C) {v : α} (h1 : v ∈ V(G₁)) (h2 : v ∈ V(G₂)) : v ∈ C := h.inter ▸ ⟨h1, h2⟩

theorem Real.conn (h : Real X G s t) : IsConn G := by
  refine isConn_of_center s h.mem.1 fun v hv => ?_
  have hne : ∀ Z : Expr β, Nonempty (Z.St true) ∧ Nonempty (Z.St false) := fun Z => by
    induction Z with
    | leaf e => exact ⟨⟨()⟩, ⟨()⟩⟩
    | ser X Y hX hY => exact ⟨⟨(hX.1.some, hY.1.some)⟩, ⟨Sum.inl (hX.2.some, hY.1.some)⟩⟩
    | par X Y hX hY => exact ⟨⟨Sum.inl (hX.1.some, hY.2.some)⟩, ⟨(hX.2.some, hY.2.some)⟩⟩
  exact (h.near.1 (hne X).1.some v hv).mono Graph.restrict_le

/-- A pattern of a child of a series node is a pattern of the node: the other child is contracted. -/
theorem Ter.ser₁ {n : ℕ} {S T W : Set α} (h : Glue G G₁ G₂ {c}) (hc : IsConn G₂) (hcG : c ∈ V(G₂)) (ht : t ∈ V(G₂))
    (h1 : Ter G₁ n s c S T W) : Ter G n s t S (T ∪ V(G₂)) W where
  subS := h1.subS.trans h.le₁.vertexSet_mono
  subT := Set.union_subset (h1.subT.trans h.le₁.vertexSet_mono) h.le₂.vertexSet_mono
  subW := h1.subW.trans h.le₁.vertexSet_mono
  left := h1.left
  right := Or.inr ht
  connS := conn_induce_mono h1.connS h.le₁
  connT := conn_union (conn_induce_mono h1.connT h.le₁)
    (hc.mono ⟨subset_rfl, fun _ _ _ hl => ⟨hl.mono h.le₂, hl.left_mem, hl.right_mem⟩⟩ subset_rfl) ⟨c, h1.right, hcG⟩
  disj := Set.disjoint_union_right.2 ⟨h1.disj, Set.disjoint_left.2 fun v hv hv' => by
    have := h.eq_of_mem (h1.subS hv) hv'
    rw [Set.mem_singleton_iff] at this
    exact Set.disjoint_left.1 h1.disj hv (this ▸ h1.right)⟩
  disjS := h1.disjS
  disjT := Set.disjoint_union_left.2 ⟨h1.disjT, Set.disjoint_left.2 fun v hv hv' => by
    have := h.eq_of_mem (h1.subW hv') hv
    rw [Set.mem_singleton_iff] at this
    exact Set.disjoint_left.1 h1.disjT (this ▸ h1.right) hv'⟩
  bal := h1.bal.mono h.le₁ subset_rfl Set.subset_union_left subset_rfl

theorem Ter.ser₂ {n : ℕ} {S T W : Set α} (h : Glue G G₁ G₂ {c}) (hc : IsConn G₁) (hcG : c ∈ V(G₁)) (hs : s ∈ V(G₁))
    (h1 : Ter G₂ n c t S T W) : Ter G n s t (S ∪ V(G₁)) T W where
  subS := Set.union_subset (h1.subS.trans h.le₂.vertexSet_mono) h.le₁.vertexSet_mono
  subT := h1.subT.trans h.le₂.vertexSet_mono
  subW := h1.subW.trans h.le₂.vertexSet_mono
  left := Or.inr hs
  right := h1.right
  connS := conn_union (conn_induce_mono h1.connS h.le₂)
    (hc.mono ⟨subset_rfl, fun _ _ _ hl => ⟨hl.mono h.le₁, hl.left_mem, hl.right_mem⟩⟩ subset_rfl) ⟨c, h1.left, hcG⟩
  connT := conn_induce_mono h1.connT h.le₂
  disj := Set.disjoint_union_left.2 ⟨h1.disj, Set.disjoint_left.2 fun v hv hv' => by
    have := h.eq_of_mem hv (h1.subT hv')
    rw [Set.mem_singleton_iff] at this
    exact Set.disjoint_left.1 h1.disj (this ▸ h1.left) hv'⟩
  disjS := Set.disjoint_union_left.2 ⟨h1.disjS, Set.disjoint_left.2 fun v hv hv' => by
    have := h.eq_of_mem hv (h1.subW hv')
    rw [Set.mem_singleton_iff] at this
    exact Set.disjoint_left.1 h1.disjS (this ▸ h1.left) hv'⟩
  disjT := h1.disjT
  bal := h1.bal.mono h.le₂ Set.subset_union_left subset_rfl subset_rfl

theorem Ter.mono {n : ℕ} {S T W : Set α} (h : Ter G₁ n s t S T W) (hle : G₁ ≤ G) : Ter G n s t S T W where
  subS := h.subS.trans hle.vertexSet_mono
  subT := h.subT.trans hle.vertexSet_mono
  subW := h.subW.trans hle.vertexSet_mono
  left := h.left
  right := h.right
  connS := conn_induce_mono h.connS hle
  connT := conn_induce_mono h.connT hle
  disj := h.disj
  disjS := h.disjS
  disjT := h.disjT
  bal := h.bal.mono hle subset_rfl subset_rfl subset_rfl

theorem Ter.double_ser {n : ℕ} (hn : n % 2 = 0) {S T W S' T' W' : Set α} (h : Glue G G₁ G₂ {c}) (h1 : Ter G₁ n s c S T W)
    (h2 : Ter G₂ n c t S' T' W') : Ter G (n + 1) s t S T' (T ∪ S' ∪ (W ∪ W')) := by
  have g1 := h1.mono h.le₁
  have g2 := h2.mono h.le₂
  -- a set without `c` on one side is disjoint from every set on the other side
  have key : ∀ {A B : Set α}, A ⊆ V(G₁) → B ⊆ V(G₂) → (c ∉ A ∨ c ∉ B) → Disjoint A B := fun {A B} hA hB hc =>
    Set.disjoint_left.2 fun v hv hv' => by
      have := h.eq_of_mem (hA hv) (hB hv')
      rw [Set.mem_singleton_iff] at this
      subst this
      exact hc.elim (fun h => h hv) fun h => h hv'
  have cS : c ∉ S := fun h => Set.disjoint_left.1 h1.disj h h1.right
  have cW : c ∉ W := fun h => Set.disjoint_left.1 h1.disjT h1.right h
  have cT' : c ∉ T' := fun h => Set.disjoint_left.1 h2.disj h2.left h
  have cW' : c ∉ W' := fun h => Set.disjoint_left.1 h2.disjS h2.left h
  refine ⟨g1.subS, g2.subT, Set.union_subset (Set.union_subset g1.subT g2.subS) (Set.union_subset g1.subW g2.subW), g1.left, g2.right,
    g1.connS, g2.connT, key h1.subS h2.subT (Or.inl cS), ?_, ?_, Or.inl ⟨hn, T ∪ S', W, W', Set.subset_union_left,
      Set.subset_union_left.trans Set.subset_union_right, Set.subset_union_right.trans Set.subset_union_right,
      conn_union g1.connT g2.connS ⟨c, h1.right, h2.left⟩, ?_, ?_, key h1.subW h2.subW (Or.inl cW),
      g1.bal.mono le_rfl subset_rfl Set.subset_union_left subset_rfl,
      g2.bal.mono le_rfl Set.subset_union_right subset_rfl subset_rfl⟩⟩
  · exact Set.disjoint_union_right.2 ⟨Set.disjoint_union_right.2 ⟨h1.disj, key h1.subS h2.subS (Or.inl cS)⟩,
      Set.disjoint_union_right.2 ⟨h1.disjS, key h1.subS h2.subW (Or.inl cS)⟩⟩
  · exact Set.disjoint_union_right.2 ⟨Set.disjoint_union_right.2 ⟨(key h1.subT h2.subT (Or.inr cT')).symm, h2.disj.symm⟩,
      Set.disjoint_union_right.2 ⟨(key h1.subW h2.subT (Or.inr cT')).symm, h2.disjT⟩⟩
  · exact Set.disjoint_union_left.2 ⟨h1.disjT, (key h1.subW h2.subS (Or.inl cW)).symm⟩
  · exact Set.disjoint_union_left.2 ⟨key h1.subT h2.subW (Or.inr cW'), h2.disjS⟩

theorem Ter.double_par {n : ℕ} (hn : n % 2 = 1) {S T W S' T' W' : Set α} (h : Glue G G₁ G₂ {s, t}) (h1 : Ter G₁ n s t S T W)
    (h2 : Ter G₂ n s t S' T' W') : Ter G (n + 1) s t (S ∪ S') (T ∪ T') (W ∪ W') := by
  have g1 := h1.mono h.le₁
  have g2 := h2.mono h.le₂
  have key : ∀ {A B : Set α}, A ⊆ V(G₁) → B ⊆ V(G₂) → (s ∉ A ∨ s ∉ B) → (t ∉ A ∨ t ∉ B) → Disjoint A B := fun {A B} hA hB hc hc' =>
    Set.disjoint_left.2 fun v hv hv' => by
      rcases h.eq_of_mem (hA hv) (hB hv') with h | h
      · subst h; exact hc.elim (fun h => h hv) fun h => h hv'
      · rw [Set.mem_singleton_iff] at h; subst h; exact hc'.elim (fun h => h hv) fun h => h hv'
  have tS : t ∉ S := fun h => Set.disjoint_left.1 h1.disj h h1.right
  have sT : s ∉ T := fun h => Set.disjoint_left.1 h1.disj h1.left h
  have sW : s ∉ W := fun h => Set.disjoint_left.1 h1.disjS h1.left h
  have tW : t ∉ W := fun h => Set.disjoint_left.1 h1.disjT h1.right h
  have tS' : t ∉ S' := fun h => Set.disjoint_left.1 h2.disj h h2.right
  have sT' : s ∉ T' := fun h => Set.disjoint_left.1 h2.disj h2.left h
  have sW' : s ∉ W' := fun h => Set.disjoint_left.1 h2.disjS h2.left h
  have tW' : t ∉ W' := fun h => Set.disjoint_left.1 h2.disjT h2.right h
  refine ⟨Set.union_subset g1.subS g2.subS, Set.union_subset g1.subT g2.subT, Set.union_subset g1.subW g2.subW, Or.inl g1.left,
    Or.inl g1.right, conn_union g1.connS g2.connS ⟨s, h1.left, h2.left⟩, conn_union g1.connT g2.connT ⟨t, h1.right, h2.right⟩,
    ?_, ?_, ?_, Or.inr ⟨hn, W, W', Set.subset_union_left, Set.subset_union_right, key h1.subW h2.subW (Or.inl sW) (Or.inl tW),
      g1.bal.mono le_rfl Set.subset_union_left Set.subset_union_left subset_rfl,
      g2.bal.mono le_rfl Set.subset_union_right Set.subset_union_right subset_rfl⟩⟩
  · exact Set.disjoint_union_left.2 ⟨Set.disjoint_union_right.2 ⟨h1.disj, key h1.subS h2.subT (Or.inr sT') (Or.inl tS)⟩,
      Set.disjoint_union_right.2 ⟨(key h1.subT h2.subS (Or.inl sT) (Or.inr tS')).symm, h2.disj⟩⟩
  · exact Set.disjoint_union_left.2 ⟨Set.disjoint_union_right.2 ⟨h1.disjS, key h1.subS h2.subW (Or.inr sW') (Or.inl tS)⟩,
      Set.disjoint_union_right.2 ⟨(key h1.subW h2.subS (Or.inl sW) (Or.inr tS')).symm, h2.disjS⟩⟩
  · exact Set.disjoint_union_left.2 ⟨Set.disjoint_union_right.2 ⟨h1.disjT, key h1.subT h2.subW (Or.inl sT) (Or.inr tW')⟩,
      Set.disjoint_union_right.2 ⟨(key h1.subW h2.subT (Or.inr sT') (Or.inl tW)).symm, h2.disjT⟩⟩

theorem Real.ter (h : Real X G s t) : ∀ n ≤ X.idx, ∃ S T W, Ter G n s t S T W := by
  induction h with
  | @leaf G s t e hst hV hE hl =>
    intro n hn
    obtain rfl : n = 0 := Nat.le_zero.1 hn
    exact ⟨{s}, {t}, ∅, Set.singleton_subset_iff.2 hl.left_mem, Set.singleton_subset_iff.2 hl.right_mem, Set.empty_subset _, rfl, rfl,
      conn_singleton, conn_singleton, Set.disjoint_singleton.2 hst, Set.disjoint_empty _, Set.disjoint_empty _,
      s, rfl, t, rfl, e, hl⟩
  | @ser X Y G G₁ G₂ s t c hst h₁ h₂ h ih₁ ih₂ =>
    intro n hn
    have k1 : n ≤ X.idx → ∃ S T W, Ter G n s t S T W := fun hn => by
      obtain ⟨S, T, W, h3⟩ := ih₁ n hn
      exact ⟨_, _, _, h3.ser₁ h h₂.conn h₂.mem.1 h₂.mem.2.1⟩
    have k2 : n ≤ Y.idx → ∃ S T W, Ter G n s t S T W := fun hn => by
      obtain ⟨S, T, W, h3⟩ := ih₂ n hn
      exact ⟨_, _, _, h3.ser₂ h h₁.conn h₁.mem.2.1 h₁.mem.1⟩
    simp only [Expr.idx] at hn
    split_ifs at hn with hi
    · rcases Nat.lt_or_ge X.idx n with hlt | hge
      · obtain rfl : n = X.idx + 1 := by omega
        obtain ⟨S, T, W, h3⟩ := ih₁ X.idx le_rfl
        obtain ⟨S', T', W', h4⟩ := ih₂ X.idx hi.1.le
        exact ⟨_, _, _, Ter.double_ser hi.2 h h3 h4⟩
      · exact k1 hge
    · exact (le_max_iff.1 hn).elim k1 k2
  | @par X Y G G₁ G₂ s t h₁ h₂ h ih₁ ih₂ =>
    intro n hn
    have k1 : n ≤ X.idx → ∃ S T W, Ter G n s t S T W := fun hn => by
      obtain ⟨S, T, W, h3⟩ := ih₁ n hn
      exact ⟨_, _, _, h3.mono h.le₁⟩
    have k2 : n ≤ Y.idx → ∃ S T W, Ter G n s t S T W := fun hn => by
      obtain ⟨S, T, W, h3⟩ := ih₂ n hn
      exact ⟨_, _, _, h3.mono h.le₂⟩
    simp only [Expr.idx] at hn
    split_ifs at hn with hi
    · rcases Nat.lt_or_ge X.idx n with hlt | hge
      · obtain rfl : n = X.idx + 1 := by omega
        obtain ⟨S, T, W, h3⟩ := ih₁ X.idx le_rfl
        obtain ⟨S', T', W', h4⟩ := ih₂ X.idx hi.1.le
        exact ⟨_, _, _, Ter.double_par hi.2 h h3 h4⟩
      · exact k1 hge
    · exact (le_max_iff.1 hn).elim k1 k2

/-! ### From patterns to models of the diamonds -/

/-- The branch sets of a diamond. -/
def dset (S T : Set α) (F : List (Bool × Bool) → Bool → Set α) : DiamondVertex → Set α
  | .source => S
  | .sink => T
  | .mid w b => F w b

/-- Branch sets for the middle vertices of `D_h` inside `W`. -/
structure DMod (G : Graph α β) (h : ℕ) (S T W : Set α) (F : List (Bool × Bool) → Bool → Set α) : Prop where
  sub : ∀ w b, w.length < h → F w b ⊆ W
  conn : ∀ w b, w.length < h → IsConn (G.induce (F w b))
  disj : ∀ w b w' b', w.length < h → w'.length < h → (w, b) ≠ (w', b') → Disjoint (F w b) (F w' b')
  link : ∀ w, w.length = h → ∃ x ∈ dset S T F (diamondStart w), ∃ y ∈ dset S T F (diamondStop w), ∃ e, G.IsLink e x y

open Classical in
/-- The four smaller models inside a larger one, addressed by the last letter. -/
def dglue (M : Bool → Set α) (F : Bool × Bool → List (Bool × Bool) → Bool → Set α) (w : List (Bool × Bool)) (b : Bool) : Set α :=
  if h : w = [] then M b else F (w.getLast h) w.dropLast b

theorem dglue_nil (M : Bool → Set α) (F : Bool × Bool → List (Bool × Bool) → Bool → Set α) (b : Bool) : dglue M F [] b = M b := by
  simp [dglue]

theorem dglue_snoc (M : Bool → Set α) (F : Bool × Bool → List (Bool × Bool) → Bool → Set α) (w : List (Bool × Bool)) (a : Bool × Bool)
    (b : Bool) : dglue M F (w ++ [a]) b = F a w b := by
  simp [dglue]

theorem dset_glue {S T : Set α} (M : Bool → Set α) (F : Bool × Bool → List (Bool × Bool) → Bool → Set α) (a : Bool × Bool)
    (w : List (Bool × Bool)) :
    dset S T (dglue M F) (diamondStart (w ++ [a])) = dset (if a.2 then M a.1 else S) (if a.2 then T else M a.1) (F a) (diamondStart w) ∧
    dset S T (dglue M F) (diamondStop (w ++ [a])) = dset (if a.2 then M a.1 else S) (if a.2 then T else M a.1) (F a) (diamondStop w) := by
  induction w with
  | nil =>
    obtain ⟨b, _ | _⟩ := a
    · exact ⟨rfl, dglue_nil M F b⟩
    · exact ⟨dglue_nil M F b, rfl⟩
  | cons c w ih =>
    obtain ⟨c, _ | _⟩ := c
    · exact ⟨ih.1, dglue_snoc M F w a c⟩
    · exact ⟨dglue_snoc M F w a c, ih.2⟩

theorem Bal.model : ∀ (h : ℕ) {S T W : Set α}, Bal G (2 * h) S T W → ∃ F, DMod G h S T W F := by
  intro h
  induction h with
  | zero =>
    intro S T W hb
    refine ⟨fun _ _ => ∅, fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ _ h => absurd h (Nat.not_lt_zero _), fun w hw => ?_⟩
    rw [List.length_eq_zero_iff] at hw
    subst hw
    exact hb
  | succ h ih =>
    intro S T W hb
    rcases (show Bal G (2 * h + 1 + 1) S T W from hb) with ⟨hn, -⟩ | ⟨-, U₀, U₁, hU₀, hU₁, hU, hb₀, hb₁⟩
    · omega
    -- the two branches
    have key : ∀ U, Bal G (2 * h + 1) S T U → ∃ (M : Set α) (V : Bool → Set α) (F : Bool → List (Bool × Bool) → Bool → Set α),
        M ⊆ U ∧ IsConn (G.induce M) ∧ (∀ i, V i ⊆ U ∧ Disjoint M (V i)) ∧ Disjoint (V false) (V true) ∧
          ∀ i : Bool, DMod G h (if i then M else S) (if i then T else M) (V i) (F i) := by
      intro U hU
      rcases hU with ⟨-, M, V₀, V₁, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ | ⟨hn, -⟩
      · obtain ⟨F₀, hF₀⟩ := ih h8
        obtain ⟨F₁, hF₁⟩ := ih h9
        refine ⟨M, fun i => if i then V₁ else V₀, fun i => if i then F₁ else F₀, h1, h4, ?_, h7, ?_⟩
        · rintro (_ | _); exacts [⟨h2, h5⟩, ⟨h3, h6⟩]
        · rintro (_ | _); exacts [hF₀, hF₁]
      · omega
    obtain ⟨M₀, V₀, F₀, a1, a2, a3, a4, a5⟩ := key _ hb₀
    obtain ⟨M₁, V₁, F₁, b1, b2, b3, b4, b5⟩ := key _ hb₁
    let M : Bool → Set α := fun b => if b then M₁ else M₀
    let U : Bool → Set α := fun b => if b then U₁ else U₀
    let V : Bool × Bool → Set α := fun a => if a.1 then V₁ a.2 else V₀ a.2
    let F : Bool × Bool → List (Bool × Bool) → Bool → Set α := fun a => if a.1 then F₁ a.2 else F₀ a.2
    have hMU : ∀ b, M b ⊆ U b := by rintro (_ | _); exacts [a1, b1]
    have hMc : ∀ b, IsConn (G.induce (M b)) := by rintro (_ | _); exacts [a2, b2]
    have hVU : ∀ a, V a ⊆ U a.1 ∧ Disjoint (M a.1) (V a) := by rintro ⟨_ | _, i⟩; exacts [a3 i, b3 i]
    have hUW : ∀ b, U b ⊆ W := by rintro (_ | _); exacts [hU₀, hU₁]
    have hUd : ∀ b b', b ≠ b' → Disjoint (U b) (U b') := by
      rintro (_ | _) (_ | _) hne
      exacts [absurd rfl hne, hU, hU.symm, absurd rfl hne]
    have hVd : ∀ a a', a ≠ a' → Disjoint (V a) (V a') := by
      rintro ⟨b, i⟩ ⟨b', i'⟩ hne
      by_cases hb : b = b'
      · subst hb
        have hi : i ≠ i' := fun h => hne (h ▸ rfl)
        rcases b with _ | _ <;> rcases i with _ | _ <;> rcases i' with _ | _
        exacts [absurd rfl hi, a4, a4.symm, absurd rfl hi, absurd rfl hi, b4, b4.symm, absurd rfl hi]
      · exact (hUd b b' hb).mono (hVU (b, i)).1 (hVU (b', i')).1
    have hMV : ∀ b a, Disjoint (M b) (V a) := by
      intro b a
      by_cases hb : b = a.1
      · subst hb; exact (hVU a).2
      · exact (hUd b a.1 hb).mono (hMU b) (hVU a).1
    have hF : ∀ a, DMod G h (if a.2 then M a.1 else S) (if a.2 then T else M a.1) (V a) (F a) := by
      rintro ⟨_ | _, i⟩; exacts [a5 i, b5 i]
    have hcase : ∀ w : List (Bool × Bool), w.length < h + 1 → w = [] ∨ ∃ u a, w = u ++ [a] ∧ u.length < h := fun w hw => by
      rcases List.eq_nil_or_concat w with rfl | ⟨u, a, rfl⟩
      · exact Or.inl rfl
      · right; exact ⟨u, a, by simp, by simp at hw; omega⟩
    refine ⟨dglue M F, fun w b hw => ?_, fun w b hw => ?_, fun w b w' b' hw hw' hne => ?_, fun w hw => ?_⟩
    · rcases hcase w hw with rfl | ⟨u, a, rfl, hu⟩
      · rw [dglue_nil]; exact (hMU b).trans (hUW b)
      · rw [dglue_snoc]; exact (((hF a).sub u b hu).trans (hVU a).1).trans (hUW _)
    · rcases hcase w hw with rfl | ⟨u, a, rfl, hu⟩
      · rw [dglue_nil]; exact hMc b
      · rw [dglue_snoc]; exact (hF a).conn u b hu
    · rcases hcase w hw with rfl | ⟨u, a, rfl, hu⟩ <;> rcases hcase w' hw' with rfl | ⟨u', a', rfl, hu'⟩
      · rw [dglue_nil, dglue_nil]
        have : b ≠ b' := fun h => hne (h ▸ rfl)
        exact (hUd b b' this).mono (hMU b) (hMU b')
      · rw [dglue_nil, dglue_snoc]; exact (hMV b a').mono subset_rfl ((hF a').sub u' b' hu')
      · rw [dglue_nil, dglue_snoc]; exact ((hMV b' a).mono subset_rfl ((hF a).sub u b hu)).symm
      · rw [dglue_snoc, dglue_snoc]
        by_cases ha : a = a'
        · subst ha
          exact (hF a).disj u b u' b' hu hu' fun h => hne (by rw [Prod.mk.injEq] at h ⊢; exact ⟨by rw [h.1], h.2⟩)
        · exact (hVd a a' ha).mono ((hF a).sub u b hu) ((hF a').sub u' b' hu')
    · rcases List.eq_nil_or_concat w with rfl | ⟨u, a, rfl⟩
      · simp at hw
      · have hu : u.length = h := by simpa using hw
        rw [List.concat_eq_append, (dset_glue M F a u).1, (dset_glue M F a u).2]
        exact (hF a).link u hu

theorem Ter.diamond {h : ℕ} {S T W : Set α} (ht : Ter G (2 * h) s t S T W) : Mnr 2 (diamond h) G := by
  obtain ⟨F, hF⟩ := Bal.model h ht.bal
  refine mnr_of_sets (S := dset S T F) (diamond_simple h) ?_ ?_ ?_ ?_
  · intro v hv
    rcases mem_diamond.1 hv with rfl | rfl | ⟨w, b, hw, rfl⟩
    exacts [ht.subS, ht.subT, (hF.sub w b hw).trans ht.subW]
  · intro v hv
    rcases mem_diamond.1 hv with rfl | rfl | ⟨w, b, hw, rfl⟩
    exacts [ht.connS, ht.connT, hF.conn w b hw]
  · intro v hv v' hv' hne
    rcases mem_diamond.1 hv with rfl | rfl | ⟨w, b, hw, rfl⟩ <;> rcases mem_diamond.1 hv' with rfl | rfl | ⟨w', b', hw', rfl⟩
    · exact absurd rfl hne
    · exact ht.disj
    · exact ht.disjS.mono subset_rfl (hF.sub w' b' hw')
    · exact ht.disj.symm
    · exact absurd rfl hne
    · exact ht.disjT.mono subset_rfl (hF.sub w' b' hw')
    · exact (ht.disjS.mono subset_rfl (hF.sub w b hw)).symm
    · exact (ht.disjT.mono subset_rfl (hF.sub w b hw)).symm
    · exact hF.disj w b w' b' hw hw' fun h => hne (by rw [Prod.mk.injEq] at h; rw [h.1, h.2])
  · intro e a b hl
    have h1 := hl.1.2
    rw [hl.1.1, SimpleGraph.mem_edgeSet, SimpleGraph.fromRel_adj] at h1
    rcases h1.2 with ⟨w, hw, rfl, rfl⟩ | ⟨w, hw, rfl, rfl⟩
    · exact hF.link w hw
    · obtain ⟨x, hx, y, hy, f, hf⟩ := hF.link w hw
      exact ⟨y, hy, x, hx, f, hf.symm⟩

/-- An expression of index at least `2h` contains the diamond `D_h`. -/
theorem Real.diamond (h : Real X G s t) {n : ℕ} (hn : 2 * n ≤ X.idx) : Mnr 2 (diamond n) G := by
  obtain ⟨S, T, W, h1⟩ := h.ter _ hn
  exact h1.diamond

/-! ### The underlying simple graph -/

theorem simplification_simple (G : Graph α β) : (simplification G).Simple := ofSimpleGraph_simple _

theorem simplification_link {e : Sym2 V(G)} {a b : V(G)} (h : (simplification G).IsLink e a b) :
    e = s(a, b) ∧ a ≠ b ∧ ∃ f, G.IsLink f a b := by
  have h1 := h.2
  rw [h.1, SimpleGraph.mem_edgeSet] at h1
  exact ⟨h.1, h1.1, h1.2⟩

theorem simplification_of_link [G.Loopless] {f : β} {a b : V(G)} (h : G.IsLink f a b) :
    (simplification G).IsLink s(a, b) a b :=
  ⟨rfl, by
    rw [SimpleGraph.mem_edgeSet]
    exact ⟨fun h' => h.ne (congrArg Subtype.val h'), f, h⟩⟩

theorem simplification_minor (G : Graph α β) : Mnr 2 (simplification G) G := by
  refine mnr_of_sets (S := fun v => {(v : α)}) (simplification_simple G) (fun v _ => Set.singleton_subset_iff.2 v.2)
    (fun v _ => conn_singleton) (fun v _ w _ hne => Set.disjoint_singleton.2 fun h => hne (Subtype.ext h)) fun e a b hl => ?_
  obtain ⟨-, -, f, hf⟩ := simplification_link hl
  exact ⟨a, rfl, b, rfl, f, hf⟩

theorem simplification_conn [G.Loopless] {A : Set α} (hA : A ⊆ V(G)) (h : IsConn (G.induce A)) :
    IsConn ((simplification G).induce {v | (v : α) ∈ A}) := by
  obtain ⟨c, hc⟩ := h.1
  refine isConn_of_center ⟨c, hA hc⟩ hc fun v hv => ?_
  suffices H : ∀ u ∈ {u | ∃ hu : u ∈ V(G), Reach ((simplification G).induce {v | (v : α) ∈ A}) ⟨c, hA hc⟩ ⟨u, hu⟩}, True ∧
      ∃ hu : u ∈ V(G), Reach ((simplification G).induce {v | (v : α) ∈ A}) ⟨c, hA hc⟩ ⟨u, hu⟩ by
    have h1 : (v : α) ∈ {u | ∃ hu : u ∈ V(G), Reach ((simplification G).induce {v | (v : α) ∈ A}) ⟨c, hA hc⟩ ⟨u, hu⟩} := by
      refine (h.reach hc hv).closed ?_ ⟨hA hc, Reach.refl hc⟩
      rintro e a b hl ⟨ha, hr⟩
      exact ⟨hl.1.right_mem, hr.trans (Reach.of_link (e := s(⟨a, ha⟩, ⟨b, hl.1.right_mem⟩))
        ⟨simplification_of_link (a := ⟨a, ha⟩) (b := ⟨b, hl.1.right_mem⟩) hl.1, hl.2⟩)⟩
    exact h1.choose_spec.symm
  exact fun u hu => ⟨trivial, hu⟩

/-- For simple graphs, being a minor of `G` and of the underlying simple graph of `G` are the same. -/
theorem mnr_simplification {α' β' : Type} {Z : Graph α' β'} (hZ : Z.Simple) (hG : G.Loopless) :
    Mnr 2 Z (simplification G) ↔ Mnr 2 Z G := by
  refine ⟨fun h => h.trans (simplification_minor G), fun ⟨_, S, φ, h, _⟩ => ?_⟩
  refine mnr_of_sets (S := fun z => {v | (v : α) ∈ S z}) hZ (fun z _ v _ => trivial)
    (fun z hz => simplification_conn (h.sub z hz) (h.conn z hz)) (fun z hz w hw hne => ?_) fun e a b hl => ?_
  · exact Set.disjoint_left.2 fun v h1 h2 => Set.disjoint_left.1 (h.disj z hz w hw hne) h1 h2
  · obtain ⟨x, hx, y, hy, h1⟩ := h.link ⟨e, hl.edge_mem⟩ a b hl
    exact ⟨⟨x, h1.left_mem⟩, hx, ⟨y, h1.right_mem⟩, hy, _, simplification_of_link (a := ⟨x, h1.left_mem⟩) (b := ⟨y, h1.right_mem⟩) h1⟩

theorem le_diamondHeight (hG : G.Loopless) {h : ℕ} (hm : Mnr 2 (diamond h) G) : (h : EReal) ≤ diamondHeight G :=
  le_iSup₂_of_le h (Or.inr (isMinor_iff.2 ((mnr_simplification (diamond_simple h) hG).2 hm))) le_rfl

end SpanningTreesIsometricSubgraphsNetwork
