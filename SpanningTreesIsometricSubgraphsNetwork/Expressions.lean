/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import SpanningTreesIsometricSubgraphsNetwork.Wired

/-!
# Random states of series-parallel expressions

An expression describes a series-parallel network. A *connected state* of an expression stands for a spanning tree of the
network, and a *separated state* for a spanning forest with two components that separate the terminals. For a separated state
the terminals are joined outside the network by a path of length `D`. The function `cst` gives, for
every leaf, the length of the path between its ends in the tree that results. Everything in this file is about expressions; the graphs come in `Realization.lean`.

The index `idx` of an expression counts alternations: it grows only at a series node with two children of the same even index
and at a parallel node with two children of the same odd index. For positive lengths
the theorem `exists_laws` gives random states with bounds that grow linearly in the index. For the connected states they are used
in `Realization.lean`, where the expected distance of the ends of every edge is at most `30 (idx + 1) + 1` times its length.
-/

@[expose] public section

noncomputable section

namespace SpanningTreesIsometricSubgraphsNetwork

variable {β : Type}

/-- Series-parallel expressions with leaves labelled by edges. -/
inductive Expr (β : Type) : Type
  | leaf (e : β)
  | ser (X Y : Expr β)
  | par (X Y : Expr β)

namespace Expr

/-- The leaves of an expression. -/
@[reducible] def Lf : Expr β → Type
  | leaf _ => Unit
  | ser X Y => Lf X ⊕ Lf Y
  | par X Y => Lf X ⊕ Lf Y

/-- The edge of a leaf. -/
def lab : (X : Expr β) → Lf X → β
  | leaf e, _ => e
  | ser X Y, f => Sum.elim (lab X) (lab Y) f
  | par X Y, f => Sum.elim (lab X) (lab Y) f

/-- The states: connected for `true`, separated for `false`. In a separated series node one child is separated; in a connected
parallel node one child is connected. -/
@[reducible] def St : Expr β → Bool → Type
  | leaf _, _ => Unit
  | ser X Y, true => St X true × St Y true
  | ser X Y, false => (St X false × St Y true) ⊕ (St X true × St Y false)
  | par X Y, true => (St X true × St Y false) ⊕ (St X false × St Y true)
  | par X Y, false => St X false × St Y false

/-- The length of the path between the terminals in a connected state. -/
def len (ℓ : β → ℝ) : (X : Expr β) → St X true → ℝ
  | leaf e, _ => ℓ e
  | ser X Y, c => len ℓ X c.1 + len ℓ Y c.2
  | par X Y, c => Sum.elim (fun c => len ℓ X c.1) (fun c => len ℓ Y c.2) c

/-- The length of the path between the ends of a leaf: in a connected state, and in a separated state whose terminals are joined
outside by a path of length `D`. -/
def cst (ℓ : β → ℝ) : (X : Expr β) → (St X true → Lf X → ℝ) × (St X false → ℝ → Lf X → ℝ)
  | leaf e => (fun _ _ => ℓ e, fun _ D _ => D)
  | ser X Y => (fun c f => Sum.elim ((cst ℓ X).1 c.1) ((cst ℓ Y).1 c.2) f,
      fun c D f => Sum.elim (fun c => Sum.elim ((cst ℓ X).2 c.1 (D + len ℓ Y c.2)) ((cst ℓ Y).1 c.2) f)
        (fun c => Sum.elim ((cst ℓ X).1 c.1) ((cst ℓ Y).2 c.2 (D + len ℓ X c.1)) f) c)
  | par X Y => (fun c f => Sum.elim (fun c => Sum.elim ((cst ℓ X).1 c.1) ((cst ℓ Y).2 c.2 (len ℓ X c.1)) f)
        (fun c => Sum.elim ((cst ℓ X).2 c.1 (len ℓ Y c.2)) ((cst ℓ Y).1 c.2) f) c,
      fun c D f => Sum.elim ((cst ℓ X).2 c.1 D) ((cst ℓ Y).2 c.2 D) f)

/-- The distance of the terminals in the network. -/
def dist (ℓ : β → ℝ) : Expr β → ℝ
  | leaf e => ℓ e
  | ser X Y => dist ℓ X + dist ℓ Y
  | par X Y => min (dist ℓ X) (dist ℓ Y)

/-- The index: the number of alternations of type that a balanced part of the expression forces. -/
def idx : Expr β → ℕ
  | leaf _ => 0
  | ser X Y => if idx X = idx Y ∧ idx X % 2 = 0 then idx X + 1 else max (idx X) (idx Y)
  | par X Y => if idx X = idx Y ∧ idx X % 2 = 1 then idx X + 1 else max (idx X) (idx Y)

/-- All edges of the expression have positive length. -/
def Pos (ℓ : β → ℝ) (X : Expr β) : Prop := ∀ f : Lf X, 0 < ℓ (lab X f)

variable {ℓ : β → ℝ} {X Y : Expr β}

theorem Pos.ser (h : Pos ℓ (ser X Y)) : Pos ℓ X ∧ Pos ℓ Y := ⟨fun f => h (Sum.inl f), fun f => h (Sum.inr f)⟩

theorem Pos.par (h : Pos ℓ (par X Y)) : Pos ℓ X ∧ Pos ℓ Y := ⟨fun f => h (Sum.inl f), fun f => h (Sum.inr f)⟩

theorem dist_pos (h : Pos ℓ X) : 0 < dist ℓ X := by
  induction X with
  | leaf e => exact h ()
  | ser X Y hX hY => exact add_pos (hX h.ser.1) (hY h.ser.2)
  | par X Y hX hY => exact lt_min (hX h.par.1) (hY h.par.2)

theorem len_pos (h : Pos ℓ X) (c : St X true) : 0 < len ℓ X c := by
  induction X with
  | leaf e => exact h ()
  | ser X Y hX hY => exact add_pos (hX h.ser.1 c.1) (hY h.ser.2 c.2)
  | par X Y hX hY =>
    rcases c with c | c
    · exact hX h.par.1 c.1
    · exact hY h.par.2 c.2

/-! ### The laws that are combined -/

/-- States with excess `h`: a connected law whose terminals have the distance of the network, and separated laws in which the
exterior path counts with its true share. -/
def Tight (ℓ : β → ℝ) (X : Expr β) (h : ℝ) : Prop :=
  (∃ κ : Law (St X true), κ.All (fun c => len ℓ X c = dist ℓ X) ∧ ∀ f, κ.E (fun c => (cst ℓ X).1 c f) ≤ (h + 1) * ℓ (lab X f)) ∧
    ∀ D, 0 < D → ∃ σ : Law (St X false), ∀ f, σ.E (fun c => (cst ℓ X).2 c D f) ≤ (h + D / dist ℓ X) * ℓ (lab X f)

/-- The induction hypothesis along a region in which every series node has a child of smaller index. It is the wired-tree lemma
for expressions: `k f` is the coefficient of the exponential moment. -/
def Chain (ℓ : β → ℝ) (X : Expr β) (h : ℝ) : Prop :=
  ∃ k : Lf X → ℝ, (∀ f, 0 ≤ k f ∧ k f ≤ 8) ∧
    (∃ κ : Law (St X true), κ.All (fun c => len ℓ X c = dist ℓ X) ∧
      ∀ f, κ.E (fun c => (cst ℓ X).1 c f) ≤ (h + (8 * momentBound + 1) - k f * Real.exp (1 / 2)) * ℓ (lab X f)) ∧
    ∀ D, 0 < D → ∃ σ : Law (St X false), ∀ f, σ.E (fun c => (cst ℓ X).2 c D f) ≤
      (h + (8 * momentBound + 1) + k f * (Real.exp (D / (2 * dist ℓ X)) - momentBound)) * ℓ (lab X f)

/-- The induction hypothesis along a region in which every parallel node has a child of smaller index. The number `w` is the
preferred length. -/
def Pref (ℓ : β → ℝ) (X : Expr β) (h : ℝ) : Prop :=
  ∃ (w : ℝ) (u v z : Lf X → ℝ), dist ℓ X ≤ w ∧ w ≤ 2 * dist ℓ X ∧ (∀ f, 0 ≤ v f ∧ z f + 3 * v f ≤ 8 ∧ u f ≤ v f + z f) ∧
    (∃ κ : Law (St X true), κ.All (fun c => len ℓ X c = w) ∧ ∀ f, κ.E (fun c => (cst ℓ X).1 c f) ≤ (h + z f) * ℓ (lab X f)) ∧
    ∀ D, 0 < D → ∃ σ : Law (St X false), ∀ f, σ.E (fun c => (cst ℓ X).2 c D f) ≤ (h + u f + v f * (D / w)) * ℓ (lab X f)

/-- A connected law with stretch at most `m` whose terminals have at most twice their distance. -/
def Ordinary (ℓ : β → ℝ) (X : Expr β) (m : ℝ) : Prop :=
  ∃ κ : Law (St X true), κ.All (fun c => len ℓ X c ≤ 2 * dist ℓ X) ∧ ∀ f, κ.E (fun c => (cst ℓ X).1 c f) ≤ m * ℓ (lab X f)

/-! ### Exchange of the two children -/

/-- Exchange of the children of a node, as maps of states and leaves that change no distance. -/
structure Swap (ℓ : β → ℝ) (X X' : Expr β) where
  con : St X true → St X' true
  sep : St X false → St X' false
  lf : Lf X' → Lf X
  lab_eq : ∀ f, lab X (lf f) = lab X' f
  dist_eq : dist ℓ X' = dist ℓ X
  len_eq : ∀ c, len ℓ X' (con c) = len ℓ X c
  con_eq : ∀ c f, (cst ℓ X').1 (con c) f = (cst ℓ X).1 c (lf f)
  sep_eq : ∀ c D f, (cst ℓ X').2 (sep c) D f = (cst ℓ X).2 c D (lf f)

def swapSer (ℓ : β → ℝ) (X Y : Expr β) : Swap ℓ (ser X Y) (ser Y X) where
  con c := (c.2, c.1)
  sep c := Sum.elim (fun c => Sum.inr (c.2, c.1)) (fun c => Sum.inl (c.2, c.1)) c
  lf f := Sum.swap f
  lab_eq f := by rcases f with f | f <;> rfl
  dist_eq := add_comm _ _
  len_eq c := add_comm _ _
  con_eq c f := by rcases f with f | f <;> rfl
  sep_eq c D f := by rcases c with c | c <;> rcases f with f | f <;> rfl

def swapPar (ℓ : β → ℝ) (X Y : Expr β) : Swap ℓ (par X Y) (par Y X) where
  con c := Sum.elim (fun c => Sum.inr (c.2, c.1)) (fun c => Sum.inl (c.2, c.1)) c
  sep c := (c.2, c.1)
  lf f := Sum.swap f
  lab_eq f := by rcases f with f | f <;> rfl
  dist_eq := min_comm _ _
  len_eq c := by rcases c with c | c <;> rfl
  con_eq c f := by rcases c with c | c <;> rcases f with f | f <;> rfl
  sep_eq c D f := by rcases f with f | f <;> rfl

theorem Swap.tight {X X' : Expr β} (s : Swap ℓ X X') {h : ℝ} (hX : Tight ℓ X h) : Tight ℓ X' h := by
  obtain ⟨⟨κ, h1, h2⟩, h3⟩ := hX
  refine ⟨⟨κ.map s.con, h1.map fun c hc => by rw [s.len_eq, s.dist_eq, hc], fun f => ?_⟩, fun D hD => ?_⟩
  · rw [Law.E_map, ← s.lab_eq]; simp only [s.con_eq]; exact h2 _
  · obtain ⟨σ, h4⟩ := h3 D hD
    refine ⟨σ.map s.sep, fun f => ?_⟩
    rw [Law.E_map, ← s.lab_eq, s.dist_eq]; simp only [s.sep_eq]; exact h4 _

theorem Swap.chain {X X' : Expr β} (s : Swap ℓ X X') {h : ℝ} (hX : Chain ℓ X h) : Chain ℓ X' h := by
  obtain ⟨k, hk, ⟨κ, h1, h2⟩, h3⟩ := hX
  refine ⟨fun f => k (s.lf f), fun f => hk _, ⟨κ.map s.con, h1.map fun c hc => by rw [s.len_eq, s.dist_eq, hc], fun f => ?_⟩,
    fun D hD => ?_⟩
  · rw [Law.E_map, ← s.lab_eq]; simp only [s.con_eq]; exact h2 _
  · obtain ⟨σ, h4⟩ := h3 D hD
    refine ⟨σ.map s.sep, fun f => ?_⟩
    rw [Law.E_map, ← s.lab_eq, s.dist_eq]; simp only [s.sep_eq]; exact h4 _

theorem Swap.pref {X X' : Expr β} (s : Swap ℓ X X') {h : ℝ} (hX : Pref ℓ X h) : Pref ℓ X' h := by
  obtain ⟨w, u, v, z, hw, hw', hk, ⟨κ, h1, h2⟩, h3⟩ := hX
  refine ⟨w, fun f => u (s.lf f), fun f => v (s.lf f), fun f => z (s.lf f), s.dist_eq ▸ hw, s.dist_eq ▸ hw', fun f => hk _,
    ⟨κ.map s.con, h1.map fun c hc => by rw [s.len_eq, hc], fun f => ?_⟩, fun D hD => ?_⟩
  · rw [Law.E_map, ← s.lab_eq]; simp only [s.con_eq]; exact h2 _
  · obtain ⟨σ, h4⟩ := h3 D hD
    refine ⟨σ.map s.sep, fun f => ?_⟩
    rw [Law.E_map, ← s.lab_eq]; simp only [s.sep_eq]; exact h4 _

/-- The two outcomes of a coin, for one leaf. -/
theorem mix (q r a b L : ℝ) : q * (a * L) + r * (b * L) = (q * a + r * b) * L := by ring

/-! ### Regions of the first type -/

variable {h : ℝ}

theorem one_lt_exp_half : (1.5 : ℝ) ≤ Real.exp (1 / 2) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]

theorem Tight.chain (hX : Pos ℓ X) (ht : Tight ℓ X h) : Chain ℓ X h := by
  obtain ⟨⟨κ, h1, h2⟩, h3⟩ := ht
  have hexp := one_lt_exp_half
  refine ⟨fun _ => 8, fun _ => ⟨by norm_num, le_rfl⟩, ⟨κ, h1, fun f => (h2 f).trans (mul_le_mul_of_nonneg_right ?_ (hX f).le)⟩,
    fun D hD => ?_⟩
  · unfold momentBound; linarith
  · obtain ⟨σ, h4⟩ := h3 D hD
    refine ⟨σ, fun f => (h4 f).trans (mul_le_mul_of_nonneg_right ?_ (hX f).le)⟩
    have h5 := Real.add_one_le_exp (D / (2 * dist ℓ X))
    have hd := dist_pos hX
    have h6 : D / dist ℓ X = 2 * (D / (2 * dist ℓ X)) := by field_simp
    have h7 : 0 < D / (2 * dist ℓ X) := by positivity
    rw [h6]; linarith

theorem Chain.par_aux (hX : Pos ℓ X) (hY : Pos ℓ Y) (hXY : dist ℓ X ≤ dist ℓ Y) (h1 : Chain ℓ X h) (h2 : Chain ℓ Y h) :
    Chain ℓ (par X Y) h := by
  obtain ⟨k, hk, ⟨κ, h3, h4⟩, h5⟩ := h1
  obtain ⟨k', hk', -, h5'⟩ := h2
  have hdX := dist_pos hX
  have hdY := dist_pos hY
  have hd : dist ℓ (par X Y) = dist ℓ X := min_eq_left hXY
  obtain ⟨σ, h6⟩ := h5' (dist ℓ X) hdX
  refine ⟨Sum.elim k k', by rintro (f | f); exacts [hk f, hk' f], ⟨(κ.prod σ).map Sum.inl, ?_, ?_⟩, fun D hD => ?_⟩
  · exact (h3.prod σ.all_true).map fun c hc => hd ▸ hc.1
  · rintro (f | f)
    · rw [Law.E_map, Law.E_prod]
      refine le_trans (le_of_eq ?_) (h4 f)
      exact congrArg κ.E (funext fun c => σ.E_const ((cst ℓ X).1 c f))
    · rw [Law.E_map, Law.E_prod]
      refine Law.E_le_const h3 fun c hc => ?_
      refine le_trans (le_of_eq ?_) ((h6 f).trans (mul_le_mul_of_nonneg_right ?_ (hY f).le))
      · exact congrArg σ.E (funext fun c' => by change (cst ℓ Y).2 c' (len ℓ X c) f = _; rw [hc])
      · have h7 : Real.exp (dist ℓ X / (2 * dist ℓ Y)) ≤ Real.exp (1 / 2) := by
          rw [Real.exp_le_exp, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        have h8 := mul_le_mul_of_nonneg_left h7 (hk' f).1
        change _ ≤ h + (8 * momentBound + 1) - k' f * Real.exp (1 / 2)
        have h9 : k' f * momentBound = 2 * (k' f * Real.exp (1 / 2)) := by unfold momentBound; ring
        linarith
  · obtain ⟨σ₁, h7⟩ := h5 D hD
    obtain ⟨σ₂, h8⟩ := h5' D hD
    refine ⟨σ₁.prod σ₂, ?_⟩
    rintro (f | f)
    · rw [Law.E_prod, hd]
      refine le_trans (le_of_eq ?_) (h7 f)
      exact congrArg σ₁.E (funext fun c => σ₂.E_const ((cst ℓ X).2 c D f))
    · rw [Law.E_prod, hd]
      refine Law.E_le_const σ₁.all_true fun c _ => (h8 f).trans (mul_le_mul_of_nonneg_right ?_ (hY f).le)
      have h9 : Real.exp (D / (2 * dist ℓ Y)) ≤ Real.exp (D / (2 * dist ℓ X)) := by
        rw [Real.exp_le_exp]; exact div_le_div_of_nonneg_left hD.le (by positivity) (by linarith)
      have h10 := mul_le_mul_of_nonneg_left h9 (hk' f).1
      change _ ≤ h + (8 * momentBound + 1) + k' f * (Real.exp (D / (2 * dist ℓ X)) - momentBound)
      linarith

theorem Chain.par (hX : Pos ℓ X) (hY : Pos ℓ Y) (h1 : Chain ℓ X h) (h2 : Chain ℓ Y h) : Chain ℓ (par X Y) h := by
  rcases le_total (dist ℓ X) (dist ℓ Y) with hXY | hXY
  · exact Chain.par_aux hX hY hXY h1 h2
  · exact (swapPar ℓ Y X).chain (Chain.par_aux hY hX hXY h2 h1)

/-- The step of the wired-tree lemma: `X` is the tree edge, `Y` the rest of the branch. -/
theorem Chain.ser (hX : Pos ℓ X) (hY : Pos ℓ Y) (h1 : Tight ℓ X h) (h2 : Chain ℓ Y h) : Chain ℓ (ser X Y) h := by
  obtain ⟨⟨κ, h3, h4⟩, h5⟩ := h1
  obtain ⟨k, hk, ⟨κ', h3', h4'⟩, h5'⟩ := h2
  have hdX := dist_pos hX
  have hdY := dist_pos hY
  have hexp := one_lt_exp_half
  have hR : 0 < dist ℓ X + dist ℓ Y := add_pos hdX hdY
  obtain ⟨a, ha0, ha1, ha⟩ := keep_moment hdX hR hdY
  refine ⟨Sum.elim (fun _ => 8) (fun f => a * k f), ?_, ⟨κ.prod κ', ?_, ?_⟩, fun D hD => ?_⟩
  · rintro (f | f)
    · exact ⟨by norm_num, le_rfl⟩
    · have := hk f
      exact ⟨mul_nonneg ha0 this.1, by change a * k f ≤ 8; nlinarith⟩
  · exact fun ω => by
      have := (h3.prod h3') ω
      change len ℓ X _ + len ℓ Y _ = dist ℓ X + dist ℓ Y; rw [this.1, this.2]
  · rintro (f | f)
    · rw [Law.E_prod]
      refine le_trans (le_of_eq ?_) ((h4 f).trans (mul_le_mul_of_nonneg_right ?_ (hX f).le))
      · exact congrArg κ.E (funext fun c => κ'.E_const ((cst ℓ X).1 c f))
      · change _ ≤ h + (8 * momentBound + 1) - 8 * Real.exp (1 / 2); unfold momentBound; linarith
    · rw [Law.E_prod]
      refine Law.E_le_const κ.all_true fun c _ => (h4' f).trans (mul_le_mul_of_nonneg_right ?_ (hY f).le)
      change _ ≤ h + (8 * momentBound + 1) - a * k f * Real.exp (1 / 2)
      have : a * k f ≤ k f := by nlinarith [(hk f).1]
      nlinarith
  · obtain ⟨σ, h6⟩ := h5 (D + dist ℓ Y) (by linarith)
    obtain ⟨σ', h6'⟩ := h5' (D + dist ℓ X) (by linarith)
    have hq0 := keep_nonneg (dist ℓ X) (dist ℓ X + dist ℓ Y) (dist ℓ Y) D
    have hq1 := keep_le_one (R := dist ℓ X + dist ℓ Y) hdX hdY hD
    refine ⟨Law.coin (keep (dist ℓ X) (dist ℓ X + dist ℓ Y) (dist ℓ Y) D) hq0 hq1 ((κ.prod σ').map Sum.inr)
      ((σ.prod κ').map Sum.inl), ?_⟩
    set q := keep (dist ℓ X) (dist ℓ X + dist ℓ Y) (dist ℓ Y) D with hq
    rintro (f | f)
    · rw [Law.E_coin, Law.E_map, Law.E_map, Law.E_prod, Law.E_prod]
      have h7 : (σ'.E fun b => κ.E fun a => (cst ℓ (Expr.ser X Y)).2 (Sum.inr (a, b)) D (Sum.inl f)) ≤ (h + 1) * ℓ (lab X f) :=
        Law.E_le_const σ'.all_true fun b _ => h4 f
      have h8 : (κ'.E fun b => σ.E fun a => (cst ℓ (Expr.ser X Y)).2 (Sum.inl (a, b)) D (Sum.inl f)) ≤
          (h + (D + dist ℓ Y) / dist ℓ X) * ℓ (lab X f) := by
        refine Law.E_le_const h3' fun b hb => le_trans (le_of_eq ?_) (h6 f)
        exact congrArg σ.E (funext fun c' => by change (cst ℓ X).2 c' (D + len ℓ Y b) f = _; rw [hb])
      have h9 := keep_cost hdX hR hdY hD le_rfl
      rw [← hq] at h9
      have h10 : q * 1 + (1 - q) * ((D + dist ℓ Y) / dist ℓ X) ≤ 1 + 8 * Real.exp (D / (2 * (dist ℓ X + dist ℓ Y))) := by
        rw [← mul_le_mul_iff_right₀ hdX]
        refine le_trans (le_of_eq ?_) h9
        field_simp
      have h11 : (q * (h + 1) + (1 - q) * (h + (D + dist ℓ Y) / dist ℓ X)) * ℓ (lab X f) ≤
          (h + (8 * momentBound + 1) + 8 * (Real.exp (D / (2 * (dist ℓ X + dist ℓ Y))) - momentBound)) * ℓ (lab X f) :=
        mul_le_mul_of_nonneg_right (by linarith) (hX f).le
      refine le_trans ?_ h11
      rw [Law.E_comm] at h7 h8
      have h12 := mul_le_mul_of_nonneg_left h7 hq0
      have h13 := mul_le_mul_of_nonneg_left h8 (show 0 ≤ 1 - q by linarith)
      exact (add_le_add h12 h13).trans_eq (mix _ _ _ _ _)
    · rw [Law.E_coin, Law.E_map, Law.E_map, Law.E_prod, Law.E_prod]
      have h7 : (κ.E fun a => σ'.E fun b => (cst ℓ (Expr.ser X Y)).2 (Sum.inr (a, b)) D (Sum.inr f)) ≤
          (h + (8 * momentBound + 1) + k f * (Real.exp ((D + dist ℓ X) / (2 * dist ℓ Y)) - momentBound)) * ℓ (lab Y f) := by
        refine Law.E_le_const h3 fun b hb => le_trans (le_of_eq ?_) (h6' f)
        exact congrArg σ'.E (funext fun c' => by change (cst ℓ Y).2 c' (D + len ℓ X b) f = _; rw [hb])
      have h8 : (σ.E fun a => κ'.E fun b => (cst ℓ (Expr.ser X Y)).2 (Sum.inl (a, b)) D (Sum.inr f)) ≤
          (h + (8 * momentBound + 1) - k f * Real.exp (1 / 2)) * ℓ (lab Y f) :=
        Law.E_le_const σ.all_true fun a _ => h4' f
      have h9 := mul_le_mul_of_nonneg_left (ha D hD) (hk f).1
      rw [← hq] at h9
      have hmb : momentBound = 2 * Real.exp (1 / 2) := rfl
      have h11 : (q * (h + (8 * momentBound + 1) + k f * (Real.exp ((D + dist ℓ X) / (2 * dist ℓ Y)) - momentBound)) +
          (1 - q) * (h + (8 * momentBound + 1) - k f * Real.exp (1 / 2))) * ℓ (lab Y f) ≤
          (h + (8 * momentBound + 1) + a * k f * (Real.exp (D / (2 * (dist ℓ X + dist ℓ Y))) - momentBound)) * ℓ (lab Y f) := by
        refine mul_le_mul_of_nonneg_right ?_ (hY f).le
        have h14 : k f * Real.exp (1 / 2) = k f * momentBound - k f * Real.exp (1 / 2) := by rw [hmb]; ring
        have h15 : (1 - q) * (k f * Real.exp (1 / 2)) = (1 - q) * (k f * momentBound - k f * Real.exp (1 / 2)) := by rw [← h14]
        linarith
      refine le_trans ?_ h11
      have h12 := mul_le_mul_of_nonneg_left h7 hq0
      have h13 := mul_le_mul_of_nonneg_left h8 (show 0 ≤ 1 - q by linarith)
      exact (add_le_add h12 h13).trans_eq (mix _ _ _ _ _)

theorem Chain.ordinary (hX : Pos ℓ X) (h1 : Chain ℓ X h) : Ordinary ℓ X (h + 28) := by
  obtain ⟨k, hk, ⟨κ, h3, h4⟩, -⟩ := h1
  have hd := dist_pos hX
  refine ⟨κ, fun ω => (h3 ω).le.trans (by linarith), fun f => (h4 f).trans (mul_le_mul_of_nonneg_right ?_ (hX f).le)⟩
  have := exp_half_lt
  have h5 := mul_nonneg (hk f).1 (Real.exp_pos (1 / 2)).le
  unfold momentBound; linarith

/-! ### Regions of the second type -/

theorem Tight.pref (hX : Pos ℓ X) (ht : Tight ℓ X h) : Pref ℓ X h := by
  obtain ⟨hc, h3⟩ := ht
  have hd := dist_pos hX
  refine ⟨dist ℓ X, fun _ => 0, fun _ => 1, fun _ => 1, le_rfl, by linarith, fun _ => by norm_num, hc, fun D hD => ?_⟩
  obtain ⟨σ, h4⟩ := h3 D hD
  refine ⟨σ, fun f => ?_⟩
  rw [add_zero, one_mul]; exact h4 f

theorem Pref.ser (hX : Pos ℓ X) (hY : Pos ℓ Y) (h1 : Pref ℓ X h) (h2 : Pref ℓ Y h) : Pref ℓ (ser X Y) h := by
  obtain ⟨w, u, v, z, hw, hw', hk, ⟨κ, h3, h4⟩, h5⟩ := h1
  obtain ⟨w', u', v', z', hv, hv', hk', ⟨κ', h3', h4'⟩, h5'⟩ := h2
  have hw0 : 0 < w := (dist_pos hX).trans_le hw
  have hw0' : 0 < w' := (dist_pos hY).trans_le hv
  have hs : 0 < w + w' := add_pos hw0 hw0'
  refine ⟨w + w', Sum.elim (fun f => v f + z f) (fun f => v' f + z' f), Sum.elim v v', Sum.elim z z', add_le_add hw hv,
    by change _ ≤ 2 * (dist ℓ X + dist ℓ Y); linarith, ?_, ⟨κ.prod κ', ?_, ?_⟩, fun D hD => ?_⟩
  · rintro (f | f)
    · exact ⟨(hk f).1, (hk f).2.1, le_rfl⟩
    · exact ⟨(hk' f).1, (hk' f).2.1, le_rfl⟩
  · exact fun ω => by
      have := (h3.prod h3') ω
      change len ℓ X _ + len ℓ Y _ = _; rw [this.1, this.2]
  · rintro (f | f)
    · rw [Law.E_prod]
      refine le_trans (le_of_eq ?_) (h4 f)
      exact congrArg κ.E (funext fun c => κ'.E_const ((cst ℓ X).1 c f))
    · rw [Law.E_prod]
      exact Law.E_le_const κ.all_true fun c _ => h4' f
  · obtain ⟨σ, h6⟩ := h5 (D + w') (by linarith)
    obtain ⟨σ', h6'⟩ := h5' (D + w) (by linarith)
    have hq0 : 0 ≤ w / (w + w') := by positivity
    have hq1 : w / (w + w') ≤ 1 := (div_le_one hs).2 (by linarith)
    refine ⟨Law.coin (w / (w + w')) hq0 hq1 ((σ.prod κ').map Sum.inl) ((κ.prod σ').map Sum.inr), ?_⟩
    have hq' : 1 - w / (w + w') = w' / (w + w') := by field_simp; ring
    -- the arithmetic for a leaf of one side
    have harith : ∀ (w w' u v z : ℝ), 0 < w → 0 < w' → u ≤ v + z →
        w / (w + w') * (h + u + v * ((D + w') / w)) + w' / (w + w') * (h + z) ≤ h + (v + z) + v * (D / (w + w')) := by
      intro w w' u v z hw hw' hu
      have hs : 0 < w + w' := add_pos hw hw'
      have h1 : w / (w + w') * (h + u + v * ((D + w') / w)) + w' / (w + w') * (h + z) =
          h + (w / (w + w') * u + w' / (w + w') * (v + z)) + v * (D / (w + w')) := by field_simp; ring
      have h2 : w / (w + w') * u ≤ w / (w + w') * (v + z) := mul_le_mul_of_nonneg_left hu (by positivity)
      have h3 : w / (w + w') * (v + z) + w' / (w + w') * (v + z) = v + z := by field_simp
      rw [h1]; linarith
    rintro (f | f)
    · rw [Law.E_coin, Law.E_map, Law.E_map, Law.E_prod, Law.E_prod, hq']
      have h7 : (κ'.E fun b => σ.E fun a => (cst ℓ (Expr.ser X Y)).2 (Sum.inl (a, b)) D (Sum.inl f)) ≤
          (h + u f + v f * ((D + w') / w)) * ℓ (lab X f) := by
        refine Law.E_le_const h3' fun b hb => le_trans (le_of_eq ?_) (h6 f)
        exact congrArg σ.E (funext fun c' => by change (cst ℓ X).2 c' (D + len ℓ Y b) f = _; rw [hb])
      have h8 : (σ'.E fun b => κ.E fun a => (cst ℓ (Expr.ser X Y)).2 (Sum.inr (a, b)) D (Sum.inl f)) ≤ (h + z f) * ℓ (lab X f) :=
        Law.E_le_const σ'.all_true fun b _ => h4 f
      have h9 := mul_le_mul_of_nonneg_right (harith w w' (u f) (v f) (z f) hw0 hw0' (hk f).2.2) (hX f).le
      refine le_trans ?_ h9
      rw [Law.E_comm] at h7 h8
      have h12 := mul_le_mul_of_nonneg_left h7 hq0
      have h13 := mul_le_mul_of_nonneg_left h8 (show 0 ≤ w' / (w + w') by positivity)
      exact (add_le_add h12 h13).trans_eq (mix _ _ _ _ _)
    · rw [Law.E_coin, Law.E_map, Law.E_map, Law.E_prod, Law.E_prod, hq']
      have h7 : (κ.E fun a => σ'.E fun b => (cst ℓ (Expr.ser X Y)).2 (Sum.inr (a, b)) D (Sum.inr f)) ≤
          (h + u' f + v' f * ((D + w) / w')) * ℓ (lab Y f) := by
        refine Law.E_le_const h3 fun b hb => le_trans (le_of_eq ?_) (h6' f)
        exact congrArg σ'.E (funext fun c' => by change (cst ℓ Y).2 c' (D + len ℓ X b) f = _; rw [hb])
      have h8 : (σ.E fun a => κ'.E fun b => (cst ℓ (Expr.ser X Y)).2 (Sum.inl (a, b)) D (Sum.inr f)) ≤ (h + z' f) * ℓ (lab Y f) :=
        Law.E_le_const σ.all_true fun a _ => h4' f
      have h9 := harith w' w (u' f) (v' f) (z' f) hw0' hw0 (hk' f).2.2
      rw [add_comm w' w] at h9
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h9 (hY f).le)
      have h12 := mul_le_mul_of_nonneg_left h7 (show 0 ≤ w' / (w + w') by positivity)
      have h13 := mul_le_mul_of_nonneg_left h8 hq0
      exact (add_le_add h13 h12).trans_eq ((add_comm _ _).trans (mix _ _ _ _ _))

/-- A parallel node with a child `X` of smaller index: the preferred child is `Y` if its length is at most twice that of `X`. -/
theorem Pref.par (hX : Pos ℓ X) (hY : Pos ℓ Y) (h1 : Tight ℓ X h) (h2 : Pref ℓ Y h) : Pref ℓ (par X Y) h := by
  obtain ⟨⟨κ, h3, h4⟩, h5⟩ := h1
  obtain ⟨w, u, v, z, hw, hw', hk, ⟨κ', h3', h4'⟩, h5'⟩ := h2
  have hdX := dist_pos hX
  have hdY := dist_pos hY
  have hw0 : 0 < w := hdY.trans_le hw
  have hmin : dist ℓ (Expr.par X Y) = min (dist ℓ X) (dist ℓ Y) := rfl
  by_cases hc : w ≤ 2 * dist ℓ X
  · have hr0 : 0 < w / dist ℓ X := div_pos hw0 hdX
    have hr : w / dist ℓ X ≤ 2 := (div_le_iff₀ hdX).2 (by linarith)
    refine ⟨w, Sum.elim (fun _ => 0) u, Sum.elim (fun _ => w / dist ℓ X) v, Sum.elim (fun _ => w / dist ℓ X) z,
      (min_le_right _ _).trans hw, ?_, ?_, ?_, fun D hD => ?_⟩
    · rw [hmin]
      rcases min_choice (dist ℓ X) (dist ℓ Y) with h | h <;> rw [h] <;> assumption
    · rintro (f | f)
      · refine ⟨hr0.le, ?_, ?_⟩
        · change w / dist ℓ X + 3 * (w / dist ℓ X) ≤ 8; linarith
        · change (0 : ℝ) ≤ w / dist ℓ X + w / dist ℓ X; linarith
      · exact hk f
    · obtain ⟨σ, h6⟩ := h5 w hw0
      refine ⟨(σ.prod κ').map Sum.inr, (σ.all_true.prod h3').map fun c hc => hc.2, ?_⟩
      rintro (f | f)
      · rw [Law.E_map, Law.E_prod, Law.E_comm]
        refine Law.E_le_const h3' fun b hb => le_trans (le_of_eq ?_) (h6 f)
        exact congrArg σ.E (funext fun c' => by change (cst ℓ X).2 c' (len ℓ Y b) f = _; rw [hb])
      · rw [Law.E_map, Law.E_prod]
        exact Law.E_le_const σ.all_true fun a _ => h4' f
    · obtain ⟨σ, h6⟩ := h5 D hD
      obtain ⟨σ', h6'⟩ := h5' D hD
      refine ⟨σ.prod σ', ?_⟩
      rintro (f | f)
      · rw [Law.E_prod, Law.E_comm]
        refine Law.E_le_const σ'.all_true fun b _ => (h6 f).trans (le_of_eq ?_)
        change _ = (h + 0 + w / dist ℓ X * (D / w)) * ℓ (lab X f)
        congr 1; field_simp; ring
      · rw [Law.E_prod]
        exact Law.E_le_const σ.all_true fun a _ => h6' f
  · push Not at hc
    have hr0 : 0 < dist ℓ X / w := div_pos hdX hw0
    have hr : dist ℓ X / w ≤ 1 / 2 := by rw [div_le_div_iff₀ hw0 (by norm_num)]; linarith
    have hXY : dist ℓ X ≤ dist ℓ Y := by linarith
    refine ⟨dist ℓ X, Sum.elim (fun _ => 0) u, Sum.elim (fun _ => 1) (fun f => dist ℓ X / w * v f),
      Sum.elim (fun _ => 1) (fun f => u f + dist ℓ X / w * v f), min_le_left _ _, by rw [hmin, min_eq_left hXY]; linarith, ?_, ?_,
      fun D hD => ?_⟩
    · rintro (f | f)
      · norm_num
      · obtain ⟨h7, h8, h9⟩ := hk f
        have h10 : dist ℓ X / w * v f ≤ 1 / 2 * v f := mul_le_mul_of_nonneg_right hr h7
        have h11 := mul_nonneg hr0.le h7
        refine ⟨h11, ?_, ?_⟩
        · change u f + dist ℓ X / w * v f + 3 * (dist ℓ X / w * v f) ≤ 8; linarith
        · change u f ≤ dist ℓ X / w * v f + (u f + dist ℓ X / w * v f); linarith
    · obtain ⟨σ', h6⟩ := h5' (dist ℓ X) hdX
      refine ⟨(κ.prod σ').map Sum.inl, (h3.prod σ'.all_true).map fun c hc => hc.1, ?_⟩
      rintro (f | f)
      · rw [Law.E_map, Law.E_prod, Law.E_comm]
        exact Law.E_le_const σ'.all_true fun a _ => h4 f
      · rw [Law.E_map, Law.E_prod]
        refine Law.E_le_const h3 fun b hb => le_trans (le_of_eq ?_) ((h6 f).trans (le_of_eq ?_))
        · exact congrArg σ'.E (funext fun c' => by change (cst ℓ Y).2 c' (len ℓ X b) f = _; rw [hb])
        · change _ = (h + (u f + dist ℓ X / w * v f)) * ℓ (lab Y f); ring
    · obtain ⟨σ, h6⟩ := h5 D hD
      obtain ⟨σ', h6'⟩ := h5' D hD
      refine ⟨σ.prod σ', ?_⟩
      rintro (f | f)
      · rw [Law.E_prod, Law.E_comm]
        refine Law.E_le_const σ'.all_true fun b _ => (h6 f).trans (le_of_eq ?_)
        change _ = (h + 0 + 1 * (D / dist ℓ X)) * ℓ (lab X f); ring
      · rw [Law.E_prod]
        refine Law.E_le_const σ.all_true fun a _ => (h6' f).trans (le_of_eq ?_)
        change _ = (h + u f + dist ℓ X / w * v f * (D / dist ℓ X)) * ℓ (lab Y f)
        congr 1; field_simp

theorem Pref.ordinary (hX : Pos ℓ X) (h1 : Pref ℓ X h) : Ordinary ℓ X (h + 28) := by
  obtain ⟨w, u, v, z, hw, hw', hk, ⟨κ, h3, h4⟩, -⟩ := h1
  refine ⟨κ, fun ω => (h3 ω).le.trans hw', fun f => (h4 f).trans (mul_le_mul_of_nonneg_right ?_ (hX f).le)⟩
  have := hk f; linarith

/-! ### Exterior paths with coefficient one -/

theorem Tight.mono {h' : ℝ} (hX : Pos ℓ X) (h1 : Tight ℓ X h) (hh : h ≤ h') : Tight ℓ X h' := by
  obtain ⟨⟨κ, h3, h4⟩, h5⟩ := h1
  refine ⟨⟨κ, h3, fun f => (h4 f).trans (mul_le_mul_of_nonneg_right (by linarith) (hX f).le)⟩, fun D hD => ?_⟩
  obtain ⟨σ, h6⟩ := h5 D hD
  exact ⟨σ, fun f => (h6 f).trans (mul_le_mul_of_nonneg_right (by linarith) (hX f).le)⟩

theorem Tight.ser {m : ℝ} (hX : Pos ℓ X) (hY : Pos ℓ Y) (hm : m + 2 ≤ h) (h1 : Tight ℓ X h) (h2 : Tight ℓ Y h)
    (o1 : Ordinary ℓ X m) (o2 : Ordinary ℓ Y m) : Tight ℓ (ser X Y) h := by
  obtain ⟨⟨κ, h3, h4⟩, h5⟩ := h1
  obtain ⟨⟨κ', h3', h4'⟩, h5'⟩ := h2
  obtain ⟨μ, h6, h7⟩ := o1
  obtain ⟨μ', h6', h7'⟩ := o2
  have hdX := dist_pos hX
  have hdY := dist_pos hY
  have hs := add_pos hdX hdY
  refine ⟨⟨κ.prod κ', ?_, ?_⟩, fun D hD => ?_⟩
  · exact fun ω => by
      have := (h3.prod h3') ω
      change len ℓ X _ + len ℓ Y _ = dist ℓ X + dist ℓ Y; rw [this.1, this.2]
  · rintro (f | f)
    · rw [Law.E_prod, Law.E_comm]
      exact Law.E_le_const κ'.all_true fun c _ => h4 f
    · rw [Law.E_prod]
      exact Law.E_le_const κ.all_true fun c _ => h4' f
  · have h8 : ∀ c : St Y true, ∃ σ : Law (St X false), ∀ f, σ.E (fun a => (cst ℓ X).2 a (D + len ℓ Y c) f) ≤
        (h + (D + len ℓ Y c) / dist ℓ X) * ℓ (lab X f) := fun c => h5 _ (add_pos hD (len_pos hY c))
    have h8' : ∀ c : St X true, ∃ σ : Law (St Y false), ∀ f, σ.E (fun a => (cst ℓ Y).2 a (D + len ℓ X c) f) ≤
        (h + (D + len ℓ X c) / dist ℓ Y) * ℓ (lab Y f) := fun c => h5' _ (add_pos hD (len_pos hX c))
    choose σ hσ using h8
    choose σ' hσ' using h8'
    have hq0 : 0 ≤ dist ℓ X / (dist ℓ X + dist ℓ Y) := by positivity
    have hq1 : dist ℓ X / (dist ℓ X + dist ℓ Y) ≤ 1 := (div_le_one hs).2 (by linarith)
    have hq' : 1 - dist ℓ X / (dist ℓ X + dist ℓ Y) = dist ℓ Y / (dist ℓ X + dist ℓ Y) := by field_simp; ring
    refine ⟨Law.coin (dist ℓ X / (dist ℓ X + dist ℓ Y)) hq0 hq1 (μ'.bind fun c => (σ c).map fun a => Sum.inl (a, c))
      (μ.bind fun c => (σ' c).map fun a => Sum.inr (c, a)), ?_⟩
    have harith : ∀ (x y : ℝ), 0 < x → 0 < y → x / (x + y) * (h + (D + 2 * y) / x) + y / (x + y) * m ≤ h + D / (x + y) := by
      intro x y hx hy
      have h1 : x / (x + y) * (h + (D + 2 * y) / x) + y / (x + y) * m = x / (x + y) * h + y / (x + y) * (m + 2) + D / (x + y) := by
        field_simp; ring
      have h2 : y / (x + y) * (m + 2) ≤ y / (x + y) * h := mul_le_mul_of_nonneg_left hm (by positivity)
      have h3 : x / (x + y) * h + y / (x + y) * h = h := by field_simp
      rw [h1]; linarith
    rintro (f | f)
    · rw [Law.E_coin, Law.E_bind, Law.E_bind, hq']
      simp only [Law.E_map]
      have h9 : (μ'.E fun c => (σ c).E fun a => (cst ℓ (Expr.ser X Y)).2 (Sum.inl (a, c)) D (Sum.inl f)) ≤
          (h + (D + 2 * dist ℓ Y) / dist ℓ X) * ℓ (lab X f) := by
        refine Law.E_le_const h6' fun c hc => (hσ c f).trans (mul_le_mul_of_nonneg_right ?_ (hX f).le)
        have : (D + len ℓ Y c) / dist ℓ X ≤ (D + 2 * dist ℓ Y) / dist ℓ X := div_le_div_of_nonneg_right (by linarith) hdX.le
        linarith
      have h10 : (μ.E fun c => (σ' c).E fun a => (cst ℓ (Expr.ser X Y)).2 (Sum.inr (c, a)) D (Sum.inl f)) ≤ m * ℓ (lab X f) := by
        refine le_trans (le_of_eq ?_) (h7 f)
        exact congrArg μ.E (funext fun c => (σ' c).E_const ((cst ℓ X).1 c f))
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (harith _ _ hdX hdY) (hX f).le)
      have h12 := mul_le_mul_of_nonneg_left h9 hq0
      have h13 := mul_le_mul_of_nonneg_left h10 (show 0 ≤ dist ℓ Y / (dist ℓ X + dist ℓ Y) by positivity)
      exact (add_le_add h12 h13).trans_eq (mix _ _ _ _ _)
    · rw [Law.E_coin, Law.E_bind, Law.E_bind, hq']
      simp only [Law.E_map]
      have h9 : (μ.E fun c => (σ' c).E fun a => (cst ℓ (Expr.ser X Y)).2 (Sum.inr (c, a)) D (Sum.inr f)) ≤
          (h + (D + 2 * dist ℓ X) / dist ℓ Y) * ℓ (lab Y f) := by
        refine Law.E_le_const h6 fun c hc => (hσ' c f).trans (mul_le_mul_of_nonneg_right ?_ (hY f).le)
        have : (D + len ℓ X c) / dist ℓ Y ≤ (D + 2 * dist ℓ X) / dist ℓ Y := div_le_div_of_nonneg_right (by linarith) hdY.le
        linarith
      have h10 : (μ'.E fun c => (σ c).E fun a => (cst ℓ (Expr.ser X Y)).2 (Sum.inl (a, c)) D (Sum.inr f)) ≤ m * ℓ (lab Y f) := by
        refine le_trans (le_of_eq ?_) (h7' f)
        exact congrArg μ'.E (funext fun c => (σ c).E_const ((cst ℓ Y).1 c f))
      have h11 := harith _ _ hdY hdX
      rw [add_comm (dist ℓ Y) (dist ℓ X)] at h11
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h11 (hY f).le)
      have h12 := mul_le_mul_of_nonneg_left h9 (show 0 ≤ dist ℓ Y / (dist ℓ X + dist ℓ Y) by positivity)
      have h13 := mul_le_mul_of_nonneg_left h10 hq0
      exact (add_le_add h13 h12).trans_eq ((add_comm _ _).trans (mix _ _ _ _ _))

theorem Tight.par_aux (hX : Pos ℓ X) (hY : Pos ℓ Y) (hXY : dist ℓ X ≤ dist ℓ Y) (h1 : Tight ℓ X h) (h2 : Tight ℓ Y h) :
    Tight ℓ (par X Y) h := by
  obtain ⟨⟨κ, h3, h4⟩, h5⟩ := h1
  obtain ⟨-, h5'⟩ := h2
  have hdX := dist_pos hX
  have hdY := dist_pos hY
  have hd : dist ℓ (Expr.par X Y) = dist ℓ X := min_eq_left hXY
  refine ⟨?_, fun D hD => ?_⟩
  · obtain ⟨σ', h6⟩ := h5' (dist ℓ X) hdX
    refine ⟨(κ.prod σ').map Sum.inl, (h3.prod σ'.all_true).map fun c hc => hd ▸ hc.1, ?_⟩
    rintro (f | f)
    · rw [Law.E_map, Law.E_prod, Law.E_comm]
      exact Law.E_le_const σ'.all_true fun a _ => h4 f
    · rw [Law.E_map, Law.E_prod]
      refine Law.E_le_const h3 fun b hb => le_trans (le_of_eq ?_) ((h6 f).trans (mul_le_mul_of_nonneg_right ?_ (hY f).le))
      · exact congrArg σ'.E (funext fun c' => by change (cst ℓ Y).2 c' (len ℓ X b) f = _; rw [hb])
      · have := (div_le_one hdY).2 hXY; linarith
  · obtain ⟨σ, h6⟩ := h5 D hD
    obtain ⟨σ', h6'⟩ := h5' D hD
    refine ⟨σ.prod σ', ?_⟩
    rw [hd]
    rintro (f | f)
    · rw [Law.E_prod, Law.E_comm]
      exact Law.E_le_const σ'.all_true fun b _ => h6 f
    · rw [Law.E_prod]
      refine Law.E_le_const σ.all_true fun a _ => (h6' f).trans (mul_le_mul_of_nonneg_right ?_ (hY f).le)
      have := div_le_div_of_nonneg_left hD.le hdX hXY; linarith

theorem Tight.par (hX : Pos ℓ X) (hY : Pos ℓ Y) (h1 : Tight ℓ X h) (h2 : Tight ℓ Y h) : Tight ℓ (par X Y) h := by
  rcases le_total (dist ℓ X) (dist ℓ Y) with hXY | hXY
  · exact Tight.par_aux hX hY hXY h1 h2
  · exact (swapPar ℓ Y X).tight (Tight.par_aux hY hX hXY h2 h1)

theorem Tight.leaf {e : β} (he : 0 < ℓ e) : Tight ℓ (leaf e) 0 := by
  refine ⟨⟨Law.pure (), Law.all_pure rfl, fun f => ?_⟩, fun D hD => ⟨Law.pure (), fun f => ?_⟩⟩
  · rw [Law.E_pure, zero_add, one_mul]; exact le_rfl
  · rw [Law.E_pure, zero_add]
    change D ≤ D / ℓ e * ℓ e
    rw [div_mul_cancel₀ _ he.ne']

/-! ### The induction over the index -/

theorem idx_ser_cases {n : ℕ} (h : idx (ser X Y) ≤ n) (hn : n % 2 = 0) : (idx X < n ∧ idx Y ≤ n) ∨ (idx X ≤ n ∧ idx Y < n) := by
  simp only [idx] at h
  split_ifs at h with h1
  · omega
  · have := le_max_left (idx X) (idx Y)
    have := le_max_right (idx X) (idx Y)
    omega

theorem idx_par_cases {n : ℕ} (h : idx (par X Y) ≤ n) (hn : n % 2 = 1) : (idx X < n ∧ idx Y ≤ n) ∨ (idx X ≤ n ∧ idx Y < n) := by
  simp only [idx] at h
  split_ifs at h with h1
  · omega
  · have := le_max_left (idx X) (idx Y)
    have := le_max_right (idx X) (idx Y)
    omega

theorem idx_ser_le {n : ℕ} (h : idx (ser X Y) ≤ n) : idx X ≤ n ∧ idx Y ≤ n := by
  simp only [idx] at h
  split_ifs at h with h1
  · omega
  · exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩

theorem idx_par_le {n : ℕ} (h : idx (par X Y) ≤ n) : idx X ≤ n ∧ idx Y ≤ n := by
  simp only [idx] at h
  split_ifs at h with h1
  · omega
  · exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩

/-- One region: if all expressions of smaller index have tight laws with excess `h`, then those of index `n` have tight laws
with excess `h + 30`. -/
theorem region_step (n : ℕ) (h0 : 0 ≤ h) (ih : ∀ X : Expr β, idx X < n → Pos ℓ X → Tight ℓ X h) (X : Expr β) (hX : idx X ≤ n)
    (hp : Pos ℓ X) : Tight ℓ X (h + 30) := by
  have hord : ∀ X : Expr β, idx X ≤ n → Pos ℓ X → Ordinary ℓ X (h + 28) := by
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · have : ∀ X : Expr β, idx X ≤ n → Pos ℓ X → Chain ℓ X h := by
        intro X
        induction X with
        | leaf e => exact fun _ hp => ((Tight.leaf (hp ())).mono hp h0).chain hp
        | ser X Y hX hY =>
          intro hi hp
          rcases idx_ser_cases hi hn with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Chain.ser hp.ser.1 hp.ser.2 (ih X h1 hp.ser.1) (hY h2 hp.ser.2)
          · exact (swapSer ℓ Y X).chain (Chain.ser hp.ser.2 hp.ser.1 (ih Y h2 hp.ser.2) (hX h1 hp.ser.1))
        | par X Y hX hY =>
          intro hi hp
          exact Chain.par hp.par.1 hp.par.2 (hX (idx_par_le hi).1 hp.par.1) (hY (idx_par_le hi).2 hp.par.2)
      exact fun X hi hp => (this X hi hp).ordinary hp
    · have : ∀ X : Expr β, idx X ≤ n → Pos ℓ X → Pref ℓ X h := by
        intro X
        induction X with
        | leaf e => exact fun _ hp => ((Tight.leaf (hp ())).mono hp h0).pref hp
        | ser X Y hX hY =>
          intro hi hp
          exact Pref.ser hp.ser.1 hp.ser.2 (hX (idx_ser_le hi).1 hp.ser.1) (hY (idx_ser_le hi).2 hp.ser.2)
        | par X Y hX hY =>
          intro hi hp
          rcases idx_par_cases hi hn with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Pref.par hp.par.1 hp.par.2 (ih X h1 hp.par.1) (hY h2 hp.par.2)
          · exact (swapPar ℓ Y X).pref (Pref.par hp.par.2 hp.par.1 (ih Y h2 hp.par.2) (hX h1 hp.par.1))
      exact fun X hi hp => (this X hi hp).ordinary hp
  induction X with
  | leaf e => exact (Tight.leaf (hp ())).mono hp (by linarith)
  | ser X Y h1 h2 =>
    obtain ⟨h3, h4⟩ := idx_ser_le hX
    exact Tight.ser (m := h + 28) hp.ser.1 hp.ser.2 (by linarith) (h1 h3 hp.ser.1) (h2 h4 hp.ser.2) (hord X h3 hp.ser.1)
      (hord Y h4 hp.ser.2)
  | par X Y h1 h2 =>
    obtain ⟨h3, h4⟩ := idx_par_le hX
    exact Tight.par hp.par.1 hp.par.2 (h1 h3 hp.par.1) (h2 h4 hp.par.2)

/-- Random states of an expression with stretch linear in the index. -/
theorem exists_laws (n : ℕ) (X : Expr β) (hX : idx X ≤ n) (hp : Pos ℓ X) : Tight ℓ X (30 * (n + 1)) := by
  induction n generalizing X with
  | zero =>
    have := region_step (h := 0) 0 le_rfl (fun X hX => absurd hX (Nat.not_lt_zero _)) X hX hp
    convert this using 1; norm_num
  | succ n ih =>
    have := region_step (h := 30 * (n + 1)) (n + 1) (by positivity) (fun X hX hp => ih X (Nat.lt_succ_iff.1 hX) hp) X hX hp
    convert this using 1; push_cast; ring

end Expr

end SpanningTreesIsometricSubgraphsNetwork
