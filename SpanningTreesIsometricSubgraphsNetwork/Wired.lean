/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpanningTreesIsometricSubgraphsNetwork.Trees
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The wired-tree lemma

`Y` is the vertex set of a rooted tree in `G` with the parent pointers `par` and `pe`, and some vertices of `Y` have links
to a set `X` outside `Y`. All lengths are positive, and there is at least one such link. The theorem `wired` chooses at random for every vertex of `Y` a pointer along a tree edge or
along an edge to `X`, so that the pointers lead to `X`. Each tree edge that is not used by a pointer is expensive, and the
expected cost of every tree edge is at most `28` times its length.

The choice is made from the root downwards, with a conditional coin at a vertex whose pointer is not forced by the earlier choices. For a vertex `v` with distance `t` to `X` along the
pointers and with nearest descendant link to `X` at distance `r`, the quantity that stays bounded is the expectation of
`exp (t / (2 r))`.
-/

@[expose] public section

open scoped Graph

noncomputable section

namespace SpanningTreesIsometricSubgraphsNetwork

variable {α β : Type} {G : Graph α β} {ℓ : β → ℝ}

/-- A rooted tree on the vertex set `Y` inside `G`, given by its parent pointers, and a set `X` disjoint from `Y`. -/
structure RootedIn (G : Graph α β) (Y X : Set α) (ρ : α) (dep : α → ℕ) (par : α → α) (pe : α → β) : Prop where
  fin : Y.Finite
  root : ρ ∈ Y
  disj : Disjoint Y X
  link : ∀ v ∈ Y, v ≠ ρ → G.IsLink (pe v) v (par v)
  par_mem : ∀ v ∈ Y, v ≠ ρ → par v ∈ Y
  dep_lt : ∀ v ∈ Y, v ≠ ρ → dep (par v) < dep v

/-! ### The nearest descendant link to `X` -/

/-- `Desc … v L g w`: there is a downward path of length `L` from `v` to `X` whose first step is the edge `g` to `w`. -/
inductive Desc (G : Graph α β) (ℓ : β → ℝ) (Y X : Set α) (ρ : α) (par : α → α) (pe : α → β) : α → ℝ → β → α → Prop
  | mark {v g x} : v ∈ Y → G.IsLink g v x → x ∈ X → Desc G ℓ Y X ρ par pe v (ℓ g) g x
  | step {y L g w} : y ∈ Y → y ≠ ρ → Desc G ℓ Y X ρ par pe y L g w →
      Desc G ℓ Y X ρ par pe (par y) (ℓ (pe y) + L) (pe y) y

variable {Y X : Set α} {ρ : α} {dep : α → ℕ} {par : α → α} {pe : α → β}

theorem Desc.pos (hR : RootedIn G Y X ρ dep par pe) (hℓ : ∀ e ∈ E(G), 0 < ℓ e) {v : α} {L : ℝ} {g : β} {w : α}
    (h : Desc G ℓ Y X ρ par pe v L g w) : 0 < L := by
  induction h with
  | mark _ h _ => exact hℓ _ h.edge_mem
  | step h1 h2 _ ih => have := hℓ _ (hR.link _ h1 h2).edge_mem; linarith

theorem Desc.first (hR : RootedIn G Y X ρ dep par pe) {v : α} {L : ℝ} {g : β} {w : α}
    (h : Desc G ℓ Y X ρ par pe v L g w) : G.IsLink g v w ∧ ((w ∈ X ∧ L = ℓ g) ∨
      (w ∈ Y ∧ w ≠ ρ ∧ par w = v ∧ g = pe w ∧ ∃ L' g' w', Desc G ℓ Y X ρ par pe w L' g' w' ∧ L = ℓ g + L')) := by
  cases h with
  | mark h5 h6 h7 => exact ⟨h6, Or.inl ⟨h7, rfl⟩⟩
  | step h5 h6 h7 => exact ⟨(hR.link _ h5 h6).symm, Or.inr ⟨h5, h6, rfl, rfl, _, _, _, h7, rfl⟩⟩

theorem finite_desc (hR : RootedIn G Y X ρ dep par pe) (hE : E(G).Finite) (v : α) :
    {L | ∃ g w, Desc G ℓ Y X ρ par pe v L g w}.Finite := by
  obtain ⟨N, hN⟩ : ∃ N, ∀ v ∈ Y, dep v ≤ N := by
    obtain ⟨N, hN⟩ := (hR.fin.image dep).bddAbove
    exact ⟨N, fun v hv => hN ⟨v, hv, rfl⟩⟩
  have key : ∀ n v, N + 1 - dep v ≤ n → {L | ∃ g w, Desc G ℓ Y X ρ par pe v L g w}.Finite := by
    intro n
    induction n with
    | zero =>
      intro v hv
      refine Set.Finite.subset Set.finite_empty ?_
      rintro L ⟨g, w, h⟩
      have hvY : v ∈ Y := by
        cases h with
        | mark h _ _ => exact h
        | step h1 h2 _ => exact hR.par_mem _ h1 h2
      have := hN v hvY; omega
    | succ n ih =>
      intro v hv
      refine ((hE.image ℓ).union ((hR.fin.subset (Set.sep_subset Y fun y => y ≠ ρ ∧ par y = v)).biUnion (t := fun y =>
        (fun L => ℓ (pe y) + L) '' {L | ∃ g w, Desc G ℓ Y X ρ par pe y L g w}) fun y hy => (ih y ?_).image _)).subset ?_
      · have h1 := hR.dep_lt y hy.1 hy.2.1
        rw [hy.2.2] at h1
        have := hN y hy.1; omega
      · rintro L ⟨g, w, h⟩
        cases h with
        | mark h1 h2 _ => exact Or.inl ⟨g, h2.edge_mem, rfl⟩
        | @step y L g w' h1 h2 h3 =>
          exact Or.inr (Set.mem_biUnion (show w ∈ {y ∈ Y | y ≠ ρ ∧ par y = par w} from ⟨h1, h2, rfl⟩) ⟨L, ⟨_, _, h3⟩, rfl⟩)
  exact key _ v le_rfl

/-- The distance `r v` to the nearest descendant link to `X`, the set `D` of vertices that have one, and the first step
`dn v`, `dv v` of a shortest downward path. -/
theorem exists_nearest [Nonempty β] (hR : RootedIn G Y X ρ dep par pe) (hE : E(G).Finite) (hℓ : ∀ e ∈ E(G), 0 < ℓ e) :
    ∃ (r : α → ℝ) (D : α → Prop) (dn : α → β) (dv : α → α),
      (∀ v, D v → 0 < r v ∧ G.IsLink (dn v) v (dv v) ∧ ((dv v ∈ X ∧ r v = ℓ (dn v)) ∨
        (dv v ∈ Y ∧ dv v ≠ ρ ∧ par (dv v) = v ∧ dn v = pe (dv v) ∧ D (dv v) ∧ r v = ℓ (dn v) + r (dv v)))) ∧
      (∀ y ∈ Y, y ≠ ρ → D y → D (par y) ∧ r (par y) ≤ ℓ (pe y) + r y) ∧
      (∀ v ∈ Y, ∀ g x, G.IsLink g v x → x ∈ X → D v ∧ r v ≤ ℓ g) := by
  classical
  let D : α → Prop := fun v => ∃ L g w, Desc G ℓ Y X ρ par pe v L g w
  have h1 : ∀ v, ∃ a : ℝ × β × α, D v → Desc G ℓ Y X ρ par pe v a.1 a.2.1 a.2.2 ∧
      ∀ L g w, Desc G ℓ Y X ρ par pe v L g w → a.1 ≤ L := by
    intro v
    by_cases hv : D v
    · obtain ⟨L, ⟨g, w, h⟩, hmin⟩ := Set.exists_min_image _ id (finite_desc (ℓ := ℓ) hR hE v) hv
      exact ⟨(L, g, w), fun _ => ⟨h, fun L' g' w' h' => hmin L' ⟨g', w', h'⟩⟩⟩
    · exact ⟨(0, Classical.arbitrary β, v), fun h => absurd h hv⟩
  choose a ha using h1
  have h2 : ∀ y ∈ Y, y ≠ ρ → D y → D (par y) ∧ (a (par y)).1 ≤ ℓ (pe y) + (a y).1 := by
    intro y hy hyρ hD
    have h3 := Desc.step hy hyρ (ha y hD).1
    exact ⟨⟨_, _, _, h3⟩, (ha (par y) ⟨_, _, _, h3⟩).2 _ _ _ h3⟩
  refine ⟨fun v => (a v).1, D, fun v => (a v).2.1, fun v => (a v).2.2, ?_, h2, ?_⟩
  · intro v hv
    obtain ⟨h3, h4⟩ := ha v hv
    refine ⟨h3.pos hR hℓ, ?_⟩
    obtain ⟨h5, h6⟩ := h3.first hR
    refine ⟨h5, h6.imp id ?_⟩
    rintro ⟨h7, h8, h9, h10, L', g', w', h11, h12⟩
    refine ⟨h7, h8, h9, h10, ⟨_, _, _, h11⟩, le_antisymm ?_ ?_⟩
    · have h13 := Desc.step h7 h8 (ha _ ⟨_, _, _, h11⟩).1
      rw [h9] at h13
      show (a v).1 ≤ ℓ (a v).2.1 + (a (a v).2.2).1
      rw [h10]; exact h4 _ _ _ h13
    · have := (ha _ ⟨_, _, _, h11⟩).2 _ _ _ h11
      linarith
  · intro v hv g x h3 h4
    have h5 := Desc.mark (ℓ := ℓ) (ρ := ρ) (par := par) (pe := pe) hv h3 h4
    exact ⟨⟨_, _, _, h5⟩, (ha v ⟨_, _, _, h5⟩).2 _ _ _ h5⟩

/-! ### One coin -/

/-- The bound `2 √e` for the exponential moment. -/
def momentBound : ℝ := 2 * Real.exp (1 / 2)

theorem exp_half_lt : Real.exp (1 / 2) < 1.65 := by
  have h1 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  have h2 := Real.exp_one_lt_d9
  by_contra h
  push Not at h
  nlinarith

theorem quad_le_exp {s : ℝ} (hs : 0 ≤ s) : (1 + s) ^ 2 + s ≤ 8 * Real.exp (s / 2) := by
  have := Real.quadratic_le_exp_of_nonneg (x := s / 2) (by linarith)
  nlinarith

/-- The probability to keep the pointer upwards: `t` is the distance of the parent, `δ` the length of the edge, and `R`,
`r` are the nearest descendant distances of the parent and of the child. -/
def keep (δ R r t : ℝ) : ℝ := Real.exp (-(δ / r + t * max 0 (1 / r - 1 / R)))

theorem keep_nonneg (δ R r t : ℝ) : 0 ≤ keep δ R r t := (Real.exp_pos _).le

theorem keep_exponent {δ R r t : ℝ} (hδ : 0 < δ) (hr : 0 < r) (ht : 0 < t) :
    0 ≤ δ / r + t * max 0 (1 / r - 1 / R) :=
  add_nonneg (div_pos hδ hr).le (mul_nonneg ht.le (le_max_left _ _))

theorem keep_le_one {δ R r t : ℝ} (hδ : 0 < δ) (hr : 0 < r) (ht : 0 < t) : keep δ R r t ≤ 1 := by
  rw [keep, Real.exp_le_one_iff]; linarith [keep_exponent (R := R) hδ hr ht]

/-- The expected cost of one edge, given the distance `t` of the parent. -/
theorem keep_cost {δ R r t : ℝ} (hδ : 0 < δ) (hR : 0 < R) (hr : 0 < r) (ht : 0 < t) (h : R ≤ δ + r) :
    keep δ R r t * δ + (1 - keep δ R r t) * (t + r) ≤ δ * (1 + 8 * Real.exp (t / (2 * R))) := by
  set p := keep δ R r t with hp
  have hp0 : 0 ≤ p := keep_nonneg _ _ _ _
  have hp1 : p ≤ 1 := keep_le_one hδ hr ht
  obtain ⟨s, hs⟩ : ∃ s, s = t / R := ⟨_, rfl⟩
  have hs0 : 0 < s := hs ▸ div_pos ht hR
  have hts : t = s * R := by rw [hs]; field_simp
  have h1 : 1 - p ≤ δ / r * (1 + s) := by
    have h2 : 1 - (δ / r + t * max 0 (1 / r - 1 / R)) ≤ p := by
      have := Real.add_one_le_exp (-(δ / r + t * max 0 (1 / r - 1 / R)))
      rw [hp, keep]; linarith
    have h3 : t * max 0 (1 / r - 1 / R) ≤ δ / r * s := by
      rcases le_total 0 (1 / r - 1 / R) with h4 | h4
      · rw [max_eq_right h4, hts]
        have : s * R * (1 / r - 1 / R) = s * (R - r) / r := by field_simp
        rw [this, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hr]
        nlinarith
      · rw [max_eq_left h4]; have := div_pos hδ hr; simp; positivity
    linarith
  have h5 : t + r ≤ (1 + s) * r + s * δ := by rw [hts]; nlinarith
  have h6 : (1 - p) * (t + r) ≤ (1 - p) * ((1 + s) * r) + s * δ := by
    have h7 : (1 - p) * (t + r) ≤ (1 - p) * ((1 + s) * r + s * δ) := mul_le_mul_of_nonneg_left h5 (by linarith)
    have h8 : (1 - p) * (s * δ) ≤ 1 * (s * δ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith [mul_add (1 - p) ((1 + s) * r) (s * δ)]
  have h9 : (1 - p) * ((1 + s) * r) ≤ δ * (1 + s) ^ 2 := by
    calc (1 - p) * ((1 + s) * r) ≤ δ / r * (1 + s) * ((1 + s) * r) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = δ * (1 + s) ^ 2 := by field_simp
  have h10 : p * δ ≤ δ := by nlinarith
  have h11 := quad_le_exp hs0.le
  have h12 : t / (2 * R) = s / 2 := by rw [hs]; field_simp
  rw [h12]
  nlinarith

/-- The exponential moment does not leave its bound: the new value is at most an affine function of the old one that maps
`momentBound` to itself. -/
theorem keep_moment {δ R r : ℝ} (hδ : 0 < δ) (hR : 0 < R) (hr : 0 < r) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ ∀ t, 0 < t → keep δ R r t * Real.exp ((t + δ) / (2 * r)) + (1 - keep δ R r t) * Real.exp (1 / 2)
      ≤ momentBound + a * (Real.exp (t / (2 * R)) - momentBound) := by
  set κ := max 0 (1 / r - 1 / R) with hκ
  have hκ0 : 0 ≤ κ := le_max_left _ _
  have hm : 0 < momentBound := by unfold momentBound; positivity
  set t₀ := 2 * R * Real.log momentBound with ht₀
  have h0 : Real.exp (t₀ / (2 * R)) = momentBound := by
    rw [ht₀, mul_div_cancel_left₀ _ (by positivity), Real.exp_log hm]
  have ht₀0 : 0 < t₀ := by
    have : 1 < momentBound := by unfold momentBound; linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    have := Real.log_pos this
    positivity
  refine ⟨Real.exp (-(δ / r + t₀ * κ) / 2), (Real.exp_pos _).le, ?_, fun t ht => ?_⟩
  · rw [Real.exp_le_one_iff]
    have := keep_exponent (R := R) hδ hr ht₀0
    rw [← hκ] at this; linarith
  set a := Real.exp (-(δ / r + t * κ) / 2) with ha
  have ha0 : 0 < a := Real.exp_pos _
  have ha1 : a ≤ 1 := by
    rw [ha, Real.exp_le_one_iff]
    have := keep_exponent (R := R) hδ hr ht
    rw [← hκ] at this; linarith
  have hk : keep δ R r t = a ^ 2 := by
    rw [ha, ← Real.exp_nat_mul, keep]; congr 1; push_cast; ring
  have h1 : keep δ R r t * Real.exp ((t + δ) / (2 * r)) ≤ a * Real.exp (t / (2 * R)) := by
    rw [keep, ha, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have h2 : 1 / r - 1 / R ≤ κ := le_max_right _ _
    have h3 : t * (1 / r - 1 / R) ≤ t * κ := mul_le_mul_of_nonneg_left h2 ht.le
    have h4 : (t + δ) / (2 * r) = (δ / r + t * (1 / r)) / 2 := by field_simp; ring
    have h5 : t / (2 * R) = t * (1 / R) / 2 := by field_simp
    rw [h4, h5, ← hκ]
    linarith [mul_sub t (1 / r) (1 / R)]
  have h2 : (1 - keep δ R r t) * Real.exp (1 / 2) ≤ (1 - a) * momentBound := by
    rw [hk, momentBound]
    have := Real.exp_pos (1 / 2)
    have h3 : (1 - a ^ 2) = (1 - a) * (1 + a) := by ring
    rw [h3, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) this.le) (by linarith)
  have h3 : a * (Real.exp (t / (2 * R)) - momentBound) ≤
      Real.exp (-(δ / r + t₀ * κ) / 2) * (Real.exp (t / (2 * R)) - momentBound) := by
    rcases le_total t₀ t with h4 | h4
    · refine mul_le_mul_of_nonneg_right ?_ ?_
      · rw [ha, Real.exp_le_exp]; have := mul_le_mul_of_nonneg_right h4 hκ0; linarith
      · rw [← h0, sub_nonneg, Real.exp_le_exp]; exact div_le_div_of_nonneg_right h4 (by positivity)
    · refine mul_le_mul_of_nonpos_right ?_ ?_
      · rw [ha, Real.exp_le_exp]; have := mul_le_mul_of_nonneg_right h4 hκ0; linarith
      · rw [← h0, sub_nonpos, Real.exp_le_exp]; exact div_le_div_of_nonneg_right h4 (by positivity)
  linarith [mul_sub a (Real.exp (t / (2 * R))) momentBound]

/-! ### The random pointers -/

/-- A choice for every vertex: `up v` says that the pointer of `v` goes to its parent, and `t v` is the distance of `v`
to `X` along the pointers. -/
abbrev Choice (α : Type) : Type := (α → Prop) × (α → ℝ)

/-- What the construction guarantees at a vertex `v` that has been treated. -/
def GoodAt (ℓ : β → ℝ) (ρ : α) (par : α → α) (pe : α → β) (r : α → ℝ) (D : α → Prop) (dn : α → β) (c : Choice α) (v : α) :
    Prop :=
  0 < c.2 v ∧ (c.1 v → v ≠ ρ ∧ c.2 v = c.2 (par v) + ℓ (pe v) ∧ ¬ (¬ c.1 (par v) ∧ dn (par v) = pe v)) ∧
    (¬ c.1 v → D v ∧ c.2 v = r v)

open Classical in
/-- The cost of the tree edge from `v` to its parent: its length if a pointer uses it, and otherwise the sum of the
distances of its ends to `X`. -/
def edgeCost (ℓ : β → ℝ) (par : α → α) (pe : α → β) (dn : α → β) (c : Choice α) (v : α) : ℝ :=
  if c.1 v ∨ (¬ c.1 (par v) ∧ dn (par v) = pe v) then ℓ (pe v) else c.2 (par v) + c.2 v

open Classical in
/-- Change a choice at one vertex. -/
def setAt (c : Choice α) (v : α) (b : Prop) (t : ℝ) : Choice α := (Function.update c.1 v b, Function.update c.2 v t)

theorem setAt_self (c : Choice α) (v : α) (b : Prop) (t : ℝ) : (setAt c v b t).1 v = b ∧ (setAt c v b t).2 v = t := by
  simp [setAt]

theorem setAt_ne (c : Choice α) {v u : α} (h : u ≠ v) (b : Prop) (t : ℝ) :
    (setAt c v b t).1 u = c.1 u ∧ (setAt c v b t).2 u = c.2 u := by simp [setAt, h]

theorem GoodAt.setAt {r : α → ℝ} {D : α → Prop} {dn : α → β} {c : Choice α} {v u : α}
    (h : GoodAt ℓ ρ par pe r D dn c u) (hu : u ≠ v) (hp : u ≠ ρ → par u ≠ v) (b : Prop) (t : ℝ) :
    GoodAt ℓ ρ par pe r D dn (setAt c v b t) u := by
  unfold GoodAt at *
  rw [(setAt_ne c hu b t).1, (setAt_ne c hu b t).2]
  refine ⟨h.1, fun h1 => ?_, h.2.2⟩
  have h2 := h.2.1 h1
  rw [(setAt_ne c (hp h2.1) b t).1, (setAt_ne c (hp h2.1) b t).2]
  exact h2

theorem wired_chain [Nonempty β] (hR : RootedIn G Y X ρ dep par pe) (hℓ : ∀ e ∈ E(G), 0 < ℓ e) {r : α → ℝ} {D : α → Prop}
    {dn : α → β} {dv : α → α}
    (h1 : ∀ v, D v → 0 < r v ∧ G.IsLink (dn v) v (dv v) ∧ ((dv v ∈ X ∧ r v = ℓ (dn v)) ∨
        (dv v ∈ Y ∧ dv v ≠ ρ ∧ par (dv v) = v ∧ dn v = pe (dv v) ∧ D (dv v) ∧ r v = ℓ (dn v) + r (dv v))))
    (h2 : ∀ y ∈ Y, y ≠ ρ → D y → D (par y) ∧ r (par y) ≤ ℓ (pe y) + r y) (hρ : D ρ) :
    ∀ (n : ℕ) (s : Set α), s ⊆ Y → (∀ v ∈ s, v ≠ ρ → par v ∈ s) → s.ncard = n →
      ∃ μ : Law (Choice α), μ.All (fun c => ∀ v ∈ s, GoodAt ℓ ρ par pe r D dn c v) ∧
        (∀ v ∈ s, D v → μ.E (fun c => Real.exp (c.2 v / (2 * r v))) ≤ momentBound) ∧
        (∀ v ∈ s, v ≠ ρ → μ.E (fun c => edgeCost ℓ par pe dn c v) ≤ ℓ (pe v) * (1 + 8 * momentBound)) := by
  have hmb : 0 < momentBound := by unfold momentBound; positivity
  have hhalf : Real.exp (1 / 2) ≤ momentBound := by unfold momentBound; linarith [Real.exp_pos (1 / 2)]
  -- the first step of a shortest downward path from the parent, when it is the edge to `v`
  have hsel : ∀ v ∈ Y, v ≠ ρ → D (par v) → dn (par v) = pe v → D v ∧ r (par v) = ℓ (pe v) + r v := by
    intro v hv hvρ hD hdn
    obtain ⟨-, h3, h4⟩ := h1 _ hD
    rw [hdn] at h3
    have h5 : dv (par v) = v := h3.right_unique (hR.link v hv hvρ).symm
    rcases h4 with ⟨h6, -⟩ | ⟨-, -, -, -, h6, h7⟩
    · rw [h5] at h6; exact absurd h6 (Set.disjoint_left.1 hR.disj hv)
    · rw [h5] at h6 h7; rw [hdn] at h7; exact ⟨h6, h7⟩
  intro n
  induction n with
  | zero =>
    intro s hs _ hn
    have : s = ∅ := (Set.ncard_eq_zero (hR.fin.subset hs)).1 hn
    subst this
    exact ⟨Law.pure (fun _ => True, fun _ => 0), Law.all_pure (by simp), by simp, by simp⟩
  | succ n ih =>
    intro s hs hcl hn
    have hsf := hR.fin.subset hs
    obtain ⟨v, hv, hmax⟩ := Set.exists_max_image s dep hsf (Set.nonempty_of_ncard_ne_zero (by omega))
    have hpar : ∀ u ∈ s, u ≠ ρ → par u ≠ v := fun u hu huρ h => by
      have h3 := hR.dep_lt u (hs hu) huρ
      have := hmax u hu; rw [h] at h3; omega
    obtain ⟨μ, hg, hm, hc⟩ := ih (s \ {v}) (fun u hu => hs hu.1) (fun u hu huρ => ⟨hcl u hu.1 huρ, hpar u hu.1 huρ⟩)
      (by have := Set.ncard_sdiff_singleton_add_one hv hsf; omega)
    -- a random change at `v` does not touch the other vertices
    have hold : ∀ (c : Choice α) (b : Prop) (t : ℝ), (∀ u ∈ s \ {v}, GoodAt ℓ ρ par pe r D dn c u) →
        ∀ u ∈ s \ {v}, GoodAt ℓ ρ par pe r D dn (setAt c v b t) u :=
      fun c b t h u hu => (h u hu).setAt hu.2 (hpar u hu.1) b t
    have hsplit : ∀ c, GoodAt ℓ ρ par pe r D dn c v → (∀ u ∈ s \ {v}, GoodAt ℓ ρ par pe r D dn c u) →
        ∀ u ∈ s, GoodAt ℓ ρ par pe r D dn c u := fun c h3 h4 u hu => by
      by_cases huv : u = v
      · exact huv ▸ h3
      · exact h4 u ⟨hu, huv⟩
    have hcostold : ∀ (c : Choice α) (b : Prop) (t : ℝ) (u : α), u ∈ s \ {v} → u ≠ ρ →
        edgeCost ℓ par pe dn (setAt c v b t) u = edgeCost ℓ par pe dn c u := by
      intro c b t u hu huρ
      unfold edgeCost
      rw [(setAt_ne c hu.2 b t).1, (setAt_ne c hu.2 b t).2, (setAt_ne c (hpar u hu.1 huρ) b t).1,
        (setAt_ne c (hpar u hu.1 huρ) b t).2]
    by_cases hvρ : v = ρ
    · -- the root points downwards
      subst hvρ
      have hr := (h1 _ hρ).1
      refine ⟨μ.map fun c => setAt c v False (r v), hg.map fun c h => hsplit _ ?_ (hold c _ _ h), ?_, ?_⟩
      · unfold GoodAt; rw [(setAt_self c v _ _).1, (setAt_self c v _ _).2]; exact ⟨hr, False.elim, fun _ => ⟨hρ, rfl⟩⟩
      · intro u hu hD
        rw [Law.E_map]
        by_cases huv : u = v
        · subst huv
          refine Law.E_le_const μ.all_true fun c _ => ?_
          rw [(setAt_self c u _ _).2, show r u / (2 * r u) = 1 / 2 by field_simp]; exact hhalf
        · refine le_trans (le_of_eq ?_) (hm u ⟨hu, huv⟩ hD)
          congr 1; funext c; rw [(setAt_ne c huv _ _).2]
      · intro u hu huρ
        rw [Law.E_map]
        refine le_trans (le_of_eq ?_) (hc u ⟨hu, huρ⟩ huρ)
        congr 1; funext c; exact hcostold c _ _ u ⟨hu, huρ⟩ huρ
    · have hx : par v ∈ s \ {v} := ⟨hcl v hv hvρ, hpar v hv hvρ⟩
      have hvY := hs hv
      have hδ : 0 < ℓ (pe v) := hℓ _ (hR.link v hvY hvρ).edge_mem
      classical
      -- the rule at `v`
      let k : Choice α → Law (Choice α) := fun c =>
        if hs : ¬ c.1 (par v) ∧ dn (par v) = pe v then Law.pure (setAt c v False (r v))
        else if hD : D v ∧ 0 < c.2 (par v) then
          Law.coin (keep (ℓ (pe v)) (r (par v)) (r v) (c.2 (par v))) (keep_nonneg _ _ _ _)
            (keep_le_one hδ (h1 v hD.1).1 hD.2) (Law.pure (setAt c v True (c.2 (par v) + ℓ (pe v))))
              (Law.pure (setAt c v False (r v)))
        else Law.pure (setAt c v True (c.2 (par v) + ℓ (pe v)))
      -- every outcome is one of two changes at `v`
      have hform : ∀ c, ∀ P : Choice α → Prop, (∀ b t, P (setAt c v b t)) → (k c).All P := by
        intro c P hP
        simp only [k]
        split_ifs
        · exact Law.all_pure (hP _ _)
        · exact Law.All.coin (Law.all_pure (hP _ _)) (Law.all_pure (hP _ _))
        · exact Law.all_pure (hP _ _)
      have hup : ∀ c, (∀ u ∈ s \ {v}, GoodAt ℓ ρ par pe r D dn c u) → ¬ (¬ c.1 (par v) ∧ dn (par v) = pe v) →
          GoodAt ℓ ρ par pe r D dn (setAt c v True (c.2 (par v) + ℓ (pe v))) v := by
        intro c h h3
        unfold GoodAt
        rw [(setAt_self c v _ _).1, (setAt_self c v _ _).2, (setAt_ne c hx.2 _ _).1, (setAt_ne c hx.2 _ _).2]
        exact ⟨add_pos (h _ hx).1 hδ, fun _ => ⟨hvρ, rfl, h3⟩, fun h => absurd trivial h⟩
      have hdown : ∀ c, D v → GoodAt ℓ ρ par pe r D dn (setAt c v False (r v)) v := by
        intro c hD
        unfold GoodAt
        rw [(setAt_self c v _ _).1, (setAt_self c v _ _).2]
        exact ⟨(h1 v hD).1, False.elim, fun _ => ⟨hD, rfl⟩⟩
      refine ⟨μ.bind k, hg.bind fun c h => ?_, ?_, ?_⟩
      · simp only [k]
        split_ifs with h3 h4
        · have hDx := ((h _ hx).2.2 h3.1).1
          exact Law.all_pure (hsplit _ (hdown c (hsel v hvY hvρ hDx h3.2).1) (hold c _ _ h))
        · exact Law.All.coin (Law.all_pure (hsplit _ (hup c h h3) (hold c _ _ h)))
            (Law.all_pure (hsplit _ (hdown c h4.1) (hold c _ _ h)))
        · exact Law.all_pure (hsplit _ (hup c h h3) (hold c _ _ h))
      · intro u hu hD
        rw [Law.E_bind]
        by_cases huv : u = v
        · subst huv
          obtain ⟨hDx, hrr⟩ := h2 u hvY hvρ hD
          have hr := (h1 u hD).1
          have hRx := (h1 _ hDx).1
          obtain ⟨a, ha0, ha1, ha⟩ := keep_moment hδ hRx hr
          have h5 : μ.E (fun c => (k c).E fun c => Real.exp (c.2 u / (2 * r u))) ≤
              μ.E fun c => momentBound + a * (Real.exp (c.2 (par u) / (2 * r (par u))) - momentBound) := by
            refine Law.E_mono hg fun c h => ?_
            have ht := (h _ hx).1
            simp only [k]
            split_ifs with h3 h4
            · rw [Law.E_pure, (setAt_self c u _ _).2, show r u / (2 * r u) = 1 / 2 by field_simp,
                ((h _ hx).2.2 h3.1).2, show r (par u) / (2 * r (par u)) = 1 / 2 by field_simp]
              unfold momentBound; nlinarith [Real.exp_pos (1 / 2)]
            · rw [Law.E_coin, Law.E_pure, Law.E_pure, (setAt_self c u _ _).2, (setAt_self c u _ _).2,
                show r u / (2 * r u) = 1 / 2 by field_simp]
              exact ha _ ht
            · exact absurd ⟨hD, ht⟩ h4
          refine h5.trans ?_
          rw [Law.E_add, Law.E_const, Law.E_mul, Law.E_sub, Law.E_const]
          have := mul_le_mul_of_nonneg_left (hm _ hx hDx) ha0
          linarith [mul_sub a (μ.E fun c => Real.exp (c.2 (par u) / (2 * r (par u)))) momentBound]
        · refine le_trans (Law.E_mono' fun c => ?_) (hm u ⟨hu, huv⟩ hD)
          exact Law.E_le_const (hform c (fun c' => c'.2 u = c.2 u) fun b t => (setAt_ne c huv b t).2) fun c' h' => by rw [h']
      · intro u hu huρ
        rw [Law.E_bind]
        by_cases huv : u = v
        · subst huv
          have h5 : ∀ c, (∀ w ∈ s \ {u}, GoodAt ℓ ρ par pe r D dn c w) → D (par u) →
              (k c).E (fun c => edgeCost ℓ par pe dn c u) ≤
                ℓ (pe u) * (1 + 8 * Real.exp (c.2 (par u) / (2 * r (par u)))) := by
            intro c h hDx
            have ht := (h _ hx).1
            have h6 : ℓ (pe u) ≤ ℓ (pe u) * (1 + 8 * Real.exp (c.2 (par u) / (2 * r (par u)))) := by
              have := Real.exp_pos (c.2 (par u) / (2 * r (par u))); nlinarith
            have hcu : edgeCost ℓ par pe dn (setAt c u True (c.2 (par u) + ℓ (pe u))) u = ℓ (pe u) := by
              unfold edgeCost; rw [(setAt_self c u _ _).1, ite_eq_left (Or.inl trivial)]
            simp only [k]
            split_ifs with h3 h4
            · rw [Law.E_pure]; unfold edgeCost
              rw [(setAt_ne c hx.2 _ _).1, ite_eq_left (Or.inr h3)]; exact h6
            · rw [Law.E_coin, Law.E_pure, Law.E_pure, hcu]
              have h7 : edgeCost ℓ par pe dn (setAt c u False (r u)) u = c.2 (par u) + r u := by
                unfold edgeCost
                rw [(setAt_self c u _ _).1, (setAt_self c u _ _).2, (setAt_ne c hx.2 _ _).1, (setAt_ne c hx.2 _ _).2,
                  ite_eq_right (by simpa using h3)]
              rw [h7]
              exact keep_cost hδ (h1 _ hDx).1 (h1 u h4.1).1 ht (h2 u hvY hvρ h4.1).2
            · rw [Law.E_pure, hcu]; exact h6
          by_cases hDx : D (par u)
          · refine (Law.E_mono hg fun c h => h5 c h hDx).trans ?_
            rw [Law.E_mul, Law.E_add, Law.E_const, Law.E_mul]
            exact mul_le_mul_of_nonneg_left (by linarith [hm _ hx hDx]) hδ.le
          · refine (Law.E_le_const hg fun c h => ?_).trans (show ℓ (pe u) ≤ _ by nlinarith)
            have h3 : ¬ (¬ c.1 (par u) ∧ dn (par u) = pe u) := fun h3 => hDx ((h _ hx).2.2 h3.1).1
            have h4 : ¬ (D u ∧ 0 < c.2 (par u)) := fun h4 => hDx (h2 u hvY hvρ h4.1).1
            simp only [k]
            rw [dite_eq_right h3, dite_eq_right h4, Law.E_pure]
            unfold edgeCost; rw [(setAt_self c u _ _).1, ite_eq_left (Or.inl trivial)]
        · refine le_trans (Law.E_mono' fun c => ?_) (hc u ⟨hu, huv⟩ huρ)
          exact Law.E_le_const (hform c (fun c' => edgeCost ℓ par pe dn c' u = edgeCost ℓ par pe dn c u) fun b t =>
            hcostold c b t u ⟨hu, huv⟩ huρ) fun c' h' => by rw [h']

/-- The random pointers: `nx v` is the edge and `nv v` the vertex to which the pointer of `v` leads, `t v` is the length of
the way along the pointers from `v` to `X`, and `k v` is the cost of the tree edge from `v` to its parent. -/
structure Pointers (α β : Type) where
  nx : α → β
  nv : α → α
  t : α → ℝ
  k : α → ℝ

/-- The properties of the pointers that hold for every outcome. -/
structure Pointers.Good (G : Graph α β) (ℓ : β → ℝ) (Y X : Set α) (ρ : α) (par : α → α) (pe : α → β)
    (c : Pointers α β) : Prop where
  link : ∀ v ∈ Y, G.IsLink (c.nx v) v (c.nv v)
  mem : ∀ v ∈ Y, c.nv v ∈ Y ∨ c.nv v ∈ X
  pos : ∀ v ∈ Y, 0 < c.t v
  inner : ∀ v ∈ Y, c.nv v ∈ Y → c.t v = ℓ (c.nx v) + c.t (c.nv v)
  outer : ∀ v ∈ Y, c.nv v ∈ X → c.t v = ℓ (c.nx v)
  cost : ∀ v ∈ Y, v ≠ ρ → (c.k v = ℓ (pe v) ∧ ∃ u ∈ Y, c.nx u = pe v) ∨ c.k v = c.t (par v) + c.t v

/-- The wired-tree lemma: a law of pointers with expected cost at most `28 ℓ` for every edge of the tree, and with expected
distance `t v` at most `5 ℓ g` for every edge `g` from a vertex `v` of the tree to `X`. At least one such edge is assumed
to exist. -/
theorem wired [Nonempty β] (hR : RootedIn G Y X ρ dep par pe) (hE : E(G).Finite) (hℓ : ∀ e ∈ E(G), 0 < ℓ e)
    (hm : ∃ v ∈ Y, ∃ g, ∃ x ∈ X, G.IsLink g v x) :
    ∃ μ : Law (Pointers α β), μ.All (Pointers.Good G ℓ Y X ρ par pe) ∧
      (∀ v ∈ Y, v ≠ ρ → μ.E (fun c => c.k v) ≤ 28 * ℓ (pe v)) ∧
      (∀ v ∈ Y, ∀ g, ∀ x ∈ X, G.IsLink g v x → μ.E (fun c => c.t v) ≤ 5 * ℓ g) := by
  classical
  obtain ⟨r, D, dn, dv, h1, h2, h3⟩ := exists_nearest hR hE hℓ
  have hρ : D ρ := by
    obtain ⟨v, hv, g, x, hx, hl⟩ := hm
    have hD := (h3 v hv g x hl hx).1
    clear hl
    induction hn : dep v using Nat.strong_induction_on generalizing v with
    | _ n ih =>
      by_cases h : v = ρ
      · exact h ▸ hD
      · exact ih _ (hn ▸ hR.dep_lt v hv h) (par v) (hR.par_mem v hv h) (h2 v hv h hD).1 rfl
  obtain ⟨μ, hg, he, hc⟩ := wired_chain hR hℓ h1 h2 hρ _ Y subset_rfl (fun v hv h => hR.par_mem v hv h) rfl
  refine ⟨μ.map fun c => ⟨fun v => if c.1 v then pe v else dn v, fun v => if c.1 v then par v else dv v, c.2,
    edgeCost ℓ par pe dn c⟩, hg.map fun c h => ?_, ?_, ?_⟩
  · refine ⟨fun v hv => ?_, fun v hv => ?_, fun v hv => (h v hv).1, fun v hv => ?_, fun v hv => ?_, fun v hv hvρ => ?_⟩
    · dsimp only
      by_cases hu : c.1 v
      · rw [ite_eq_left hu, ite_eq_left hu]; exact hR.link v hv ((h v hv).2.1 hu).1
      · rw [ite_eq_right hu, ite_eq_right hu]; exact (h1 v ((h v hv).2.2 hu).1).2.1
    · dsimp only
      by_cases hu : c.1 v
      · rw [ite_eq_left hu]; exact Or.inl (hR.par_mem v hv ((h v hv).2.1 hu).1)
      · rw [ite_eq_right hu]
        rcases (h1 v ((h v hv).2.2 hu).1).2.2 with h4 | h4
        · exact Or.inr h4.1
        · exact Or.inl h4.1
    · dsimp only
      by_cases hu : c.1 v
      · rw [ite_eq_left hu, ite_eq_left hu]; intro _; rw [((h v hv).2.1 hu).2.1, add_comm]
      · rw [ite_eq_right hu, ite_eq_right hu]
        intro h5
        rcases (h1 v ((h v hv).2.2 hu).1).2.2 with h4 | ⟨-, h6, h7, h8, h9, h10⟩
        · exact absurd h4.1 (Set.disjoint_left.1 hR.disj h5)
        · rw [((h v hv).2.2 hu).2, h10]
          have h11 : ¬ c.1 (dv v) := fun h11 => ((h _ h5).2.1 h11).2.2 (by rw [h7]; exact ⟨hu, h8⟩)
          rw [((h _ h5).2.2 h11).2]
    · dsimp only
      by_cases hu : c.1 v
      · rw [ite_eq_left hu, ite_eq_left hu]; intro h5
        exact absurd h5 (Set.disjoint_left.1 hR.disj (hR.par_mem v hv ((h v hv).2.1 hu).1))
      · rw [ite_eq_right hu, ite_eq_right hu]
        intro h5
        rcases (h1 v ((h v hv).2.2 hu).1).2.2 with h4 | h4
        · rw [((h v hv).2.2 hu).2, h4.2]
        · exact absurd h5 (Set.disjoint_left.1 hR.disj h4.1)
    · dsimp only [edgeCost]
      split_ifs with h4
      · refine Or.inl ⟨rfl, ?_⟩
        rcases h4 with h4 | h4
        · exact ⟨v, hv, by simp [h4]⟩
        · exact ⟨par v, hR.par_mem v hv hvρ, by simp [h4.1, h4.2]⟩
      · exact Or.inr rfl
  · intro v hv hvρ
    rw [Law.E_map]
    refine (hc v hv hvρ).trans ?_
    have := hℓ _ (hR.link v hv hvρ).edge_mem
    have h4 := exp_half_lt
    unfold momentBound; nlinarith
  · intro v hv g x hx hl
    rw [Law.E_map]
    obtain ⟨hD, hr⟩ := h3 v hv g x hl hx
    have hr0 := (h1 v hD).1
    have h5 : μ.E (fun c => c.2 v) ≤ μ.E fun c => r v * (2 * Real.exp (c.2 v / (2 * r v)) - 2) := by
      refine Law.E_mono' fun c => ?_
      have h6 := Real.add_one_le_exp (c.2 v / (2 * r v))
      have h7 : r v * (2 * (c.2 v / (2 * r v))) = c.2 v := by field_simp
      nlinarith
    refine h5.trans ?_
    rw [Law.E_mul, Law.E_sub, Law.E_mul, Law.E_const]
    have h8 := he v hv hD
    have h9 := exp_half_lt
    unfold momentBound at h8
    nlinarith

end SpanningTreesIsometricSubgraphsNetwork
