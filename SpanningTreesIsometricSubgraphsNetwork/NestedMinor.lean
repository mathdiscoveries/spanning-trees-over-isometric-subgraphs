/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import SpanningTreesIsometricSubgraphsNetwork.NestedWords
public import SpanningTreesIsometricSubgraphsNetwork.DiamondLower

/-!
# The nested words and the diamonds

Lemma 9.6 of the written proof: the graph `H^s` of the instance `𝒲_h` is a minor of the diamond `D_(2h+1)`. The file writes down the branch
sets at once. The node `w` is placed in the copy of a smaller diamond with the address `ad w`, two levels for each letter. The relation
`Fib` lists the vertices of the diamond in the branch set of each vertex of `H^s`.
-/

@[expose] public section

open scoped Graph

noncomputable section

namespace SpanningTreesIsometricSubgraphsNetwork

/-- The two branch choices for each of the three pairs of children. -/
def bc (c : Fin 3) : Bool × Bool := (c == 2, c == 1)

theorem bc_inj {c c' : Fin 3} (h : bc c = bc c') : c = c' := by revert c c'; decide

/-- Whether the node is traversed backwards in the diamond. -/
def fl : List Child → Bool
  | [] => false
  | a :: w => (fl w).xor (a.1 == 1)

/-- The address of a node without the outermost letter. -/
def ae : List Child → List (Bool × Bool)
  | [] => []
  | a :: w => ((bc a.1).2, a.2.xor (fl (a :: w))) :: ((bc a.1).1, false) :: ae w

/-- The address of a node in the diamond. -/
def ad (w : List Child) : List (Bool × Bool) := ae w ++ [(false, false)]

theorem ad_cons (a : Child) (w : List Child) : ad (a :: w) = ((bc a.1).2, a.2.xor (fl (a :: w))) :: ((bc a.1).1, false) :: ad w := rfl

theorem ad_length : ∀ w, (ad w).length = 2 * w.length + 1
  | [] => rfl
  | a :: w => by rw [ad_cons, List.length_cons, List.length_cons, ad_length w, List.length_cons]; ring

/-- The middle vertex of the pair `c` in the node `w`, as a vertex of the diamond. -/
def canon (w : List Child) (c : Fin 3) : DiamondVertex := .mid (((bc c).1, false) :: ad w) (bc c).2

/-- The inner vertices of one path through the copy with the address `W`. -/
def FP (D : ℕ) (W : List (Bool × Bool)) (d : DiamondVertex) : Prop :=
  ∃ u : List (Bool × Bool), (∀ a ∈ u, a.1 = false) ∧ u.length + W.length < D ∧ d = .mid (u ++ W) false

/-- `Fib h d z`: the vertex `d` of the diamond belongs to the branch set of `z`. Here `none` is the vertex of the two ends `0` and `n`, and
`some (w, c)` is the middle vertex of the pair `c` in the node `w`. -/
inductive Fib (h : ℕ) : DiamondVertex → Option (List Child × Fin 3) → Prop
  | canon (w : List Child) (c : Fin 3) : w.length < h → Fib h (canon w c) (some (w, c))
  | source : Fib h .source none
  | sink : Fib h .sink none
  | mid (b : Bool) : Fib h (.mid [] b) none
  | outside (a : Bool × Bool) (d : DiamondVertex) : a ≠ (false, false) → FP (2 * h + 1) [a] d → Fib h d none
  | start (w : List Child) (b : Bool) (z) : w.length < h → Fib h (diamondStop (ad w)) z → Fib h (.mid (ad w) b) z
  | path (w : List Child) (b : Bool) (d : DiamondVertex) (z) : w.length < h → FP (2 * h + 1) ((b, true) :: ad w) d →
      Fib h (diamondStop (ad w)) z → Fib h d z

/-! ### Connectedness -/

theorem fp_reach {D : ℕ} (X : Set DiamondVertex) : ∀ (n : ℕ) (W : List (Bool × Bool)), W.length + n = D → diamondStart W ∈ X → diamondStop W ∈ X →
    (∀ d, FP D W d → d ∈ X) → Reach ((diamond D).induce X) (diamondStart W) (diamondStop W) ∧
      ∀ d, FP D W d → Reach ((diamond D).induce X) (diamondStart W) d
  | 0, W, hn, h1, h2, _ => ⟨Reach.of_link ⟨diamond_link hn, h1, h2⟩, fun d ⟨u, _, hu, _⟩ => by omega⟩
  | n + 1, W, hn, h1, h2, h3 => by
    have hm : DiamondVertex.mid W false ∈ X := h3 _ ⟨[], by simp, by simp; omega, rfl⟩
    have hsub : ∀ i d, FP D ((false, i) :: W) d → FP D W d := fun i d ⟨u, hu, hl, hd⟩ =>
      ⟨u ++ [(false, i)], fun a ha => by
        rcases List.mem_append.1 ha with ha | ha
        · exact hu a ha
        · rw [List.mem_singleton.1 ha], by simp at hl ⊢; omega, by rw [hd, List.append_assoc]; rfl⟩
    obtain ⟨a1, a2⟩ := fp_reach X n ((false, false) :: W) (by rw [List.length_cons]; omega) h1 hm fun d hd => h3 d (hsub _ d hd)
    obtain ⟨b1, b2⟩ := fp_reach X n ((false, true) :: W) (by rw [List.length_cons]; omega) hm h2 fun d hd => h3 d (hsub _ d hd)
    refine ⟨a1.trans b1, ?_⟩
    rintro d ⟨u, hu, hl, rfl⟩
    rcases List.eq_nil_or_concat u with rfl | ⟨u, ⟨b, i⟩, rfl⟩
    · exact a1
    · rw [List.concat_eq_append] at hu hl ⊢
      obtain rfl : b = false := hu (b, i) (by simp)
      have h4 : FP D ((false, i) :: W) (.mid (u ++ [(false, i)] ++ W) false) :=
        ⟨u, fun a ha => hu a (by simp [ha]), by simp at hl ⊢; omega, by rw [List.append_assoc]; rfl⟩
      cases i
      · exact a2 _ h4
      · exact a1.trans (b2 _ h4)

/-- A chosen vertex of each branch set. -/
def center : Option (List Child × Fin 3) → DiamondVertex
  | none => .source
  | some (w, c) => canon w c

theorem fib_reach {h : ℕ} {d z} (hd : Fib h d z) : Reach ((diamond (2 * h + 1)).induce {d | Fib h d z}) d (center z) := by
  have hN : ∀ a : Bool × Bool, a ≠ (false, false) → (∀ d, FP (2 * h + 1) [a] d → d ∈ {d | Fib h d none}) := fun a ha d hd => Fib.outside a d ha hd
  obtain ⟨a1, a2⟩ := fp_reach (D := 2 * h + 1) {d | Fib h d none} (2 * h) [(true, false)] (by simp; omega) Fib.source (Fib.mid true) (hN _ (by simp))
  obtain ⟨b1, b2⟩ := fp_reach (D := 2 * h + 1) {d | Fib h d none} (2 * h) [(true, true)] (by simp; omega) (Fib.mid true) Fib.sink (hN _ (by simp))
  obtain ⟨c1, c2⟩ := fp_reach (D := 2 * h + 1) {d | Fib h d none} (2 * h) [(false, true)] (by simp; omega) (Fib.mid false) Fib.sink (hN _ (by simp))
  have hsink := (a1.trans b1).symm
  have hmid := c1.trans hsink
  have hkey : ∀ (w : List Child) (b : Bool) z, w.length < h → Fib h (diamondStop (ad w)) z → 
      Reach ((diamond (2 * h + 1)).induce {d | Fib h d z}) (.mid (ad w) b) (diamondStop (ad w)) ∧
      ∀ d, FP (2 * h + 1) ((b, true) :: ad w) d → Reach ((diamond (2 * h + 1)).induce {d | Fib h d z}) (.mid (ad w) b) d := fun w b z hw hz =>
    fp_reach (D := 2 * h + 1) {d | Fib h d z} (2 * h - 2 * w.length - 1) ((b, true) :: ad w) (by rw [List.length_cons, ad_length]; omega)
      (Fib.start w b z hw hz) hz fun d hd => Fib.path w b d z hw hd hz
  induction hd with
  | canon w c hw => exact Reach.refl (Fib.canon w c hw)
  | source => exact Reach.refl Fib.source
  | sink => exact hsink
  | mid b => cases b; exacts [hmid, a1.symm]
  | outside a d ha hd =>
    obtain ⟨b, i⟩ := a
    cases b <;> cases i
    · exact absurd rfl ha
    · exact (c2 d hd).symm.trans hmid
    · exact (a2 d hd).symm
    · exact (b2 d hd).symm.trans a1.symm
  | start w b z hw hz ih => exact (hkey w b z hw hz).1.trans ih
  | path w b d z hw hd hz ih => exact ((hkey w b z hw hz).2 d hd).symm.trans ((hkey w b z hw hz).1.trans ih)

/-! ### Disjointness -/

/-- The nodes along an address, read from the outside, and the last letter if the address stops inside a node. -/
def dcd : List (Bool × Bool) → List (Bool × (Bool × Bool)) × Option Bool
  | [] => ([], none)
  | [y] => if y.2 then ([], none) else ([], some y.1)
  | y :: x :: r => if y.2 then ([], none) else ((y.1, x) :: (dcd r).1, (dcd r).2)

/-- The nodes along the address of `w`. -/
def pr : List Child → List (Bool × (Bool × Bool))
  | [] => []
  | a :: w => pr w ++ [((bc a.1).1, ((bc a.1).2, a.2.xor (fl (a :: w))))]

theorem dcd_ae : ∀ (w : List Child) (r : List (Bool × Bool)), dcd ((ae w).reverse ++ r) = (pr w ++ (dcd r).1, (dcd r).2)
  | [], r => rfl
  | a :: w, r => by
    have h1 : (ae (a :: w)).reverse ++ r = (ae w).reverse ++ (((bc a.1).1, false) :: ((bc a.1).2, a.2.xor (fl (a :: w))) :: r) := by simp [ae]
    rw [h1, dcd_ae w, pr]
    simp [dcd]

theorem pr_inj : ∀ {w w' : List Child}, pr w = pr w' → w = w'
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [pr] at h
  | _ :: _, [], h => by simp [pr] at h
  | a :: w, a' :: w', h => by
    rw [pr, pr] at h
    obtain ⟨h1, h2⟩ := List.append_inj' h rfl
    obtain rfl := pr_inj h1
    simp only [List.cons.injEq, Prod.mk.injEq, and_true] at h2
    obtain ⟨h3, h4, h5⟩ := h2
    have h6 : a.1 = a'.1 := bc_inj (Prod.ext h3 h4)
    have h7 : a.2 = a'.2 := by
      simp only [fl, h6] at h5
      revert h5
      cases a.2 <;> cases a'.2 <;> simp
    rw [Prod.ext h6 h7]

/-- The kind of a vertex of the diamond. -/
def kd : DiamondVertex → Option (List (Bool × (Bool × Bool)) × Option Bool)
  | .source => none
  | .sink => none
  | .mid A _ => match A.reverse with
    | [] => none
    | y :: R => if y = (false, false) then some (dcd R) else none

theorem kd_ad (w : List Child) (u : List (Bool × Bool)) (b : Bool) : kd (.mid (u ++ ad w) b) = some (pr w ++ (dcd u.reverse).1, (dcd u.reverse).2) := by
  have h1 : (u ++ ad w).reverse = (false, false) :: ((ae w).reverse ++ u.reverse) := by simp [ad]
  simp only [kd, h1, ite_true, dcd_ae]

theorem dcd_true (b : Bool) (r : List (Bool × Bool)) : dcd ((b, true) :: r) = ([], none) := by
  cases r <;> simp [dcd]

theorem kd_path {D : ℕ} {w : List Child} {b : Bool} {d : DiamondVertex} (hd : FP D ((b, true) :: ad w) d) : kd d = some (pr w, none) := by
  obtain ⟨u, -, -, rfl⟩ := hd
  have h1 : u ++ (b, true) :: ad w = (u ++ [(b, true)]) ++ ad w := by simp
  have h2 : (u ++ [(b, true)]).reverse = (b, true) :: u.reverse := by simp
  rw [h1, kd_ad, h2, dcd_true, List.append_nil]

theorem kd_canon (w : List Child) (c : Fin 3) : kd (canon w c) = some (pr w, some (bc c).1) := by
  have := kd_ad w [((bc c).1, false)] (bc c).2
  simpa [dcd, canon] using this

theorem kd_start (w : List Child) (b : Bool) : kd (.mid (ad w) b) = some (pr w, none) := by
  have := kd_ad w [] b
  simpa [dcd] using this

theorem fib_inv {h : ℕ} {d z} (hd : Fib h d z) : (kd d = none ∧ z = none) ∨
    (∃ w c, kd d = some (pr w, some (bc c).1) ∧ d = canon w c ∧ z = some (w, c)) ∨ (∃ w, kd d = some (pr w, none) ∧ Fib h (diamondStop (ad w)) z) := by
  cases hd with
  | canon w c hw =>
    exact Or.inr (Or.inl ⟨w, c, kd_canon w c, rfl, rfl⟩)
  | source => exact Or.inl ⟨rfl, rfl⟩
  | sink => exact Or.inl ⟨rfl, rfl⟩
  | mid b => exact Or.inl ⟨rfl, rfl⟩
  | outside a d ha hd =>
    obtain ⟨u, -, -, rfl⟩ := hd
    exact Or.inl ⟨by simp [kd, ha], rfl⟩
  | start w b z hw hz => exact Or.inr (Or.inr ⟨w, kd_start w b, hz⟩)
  | path w b d z hw hd hz => exact Or.inr (Or.inr ⟨w, kd_path hd, hz⟩)

theorem canon_inj {w w' : List Child} {c c' : Fin 3} (h : canon w c = canon w' c') : (w, c) = (w', c') := by
  obtain ⟨h1, h2⟩ := DiamondVertex.mid.inj h
  obtain ⟨h3, h4⟩ := List.cons.inj h1
  have h5 : c = c' := bc_inj (Prod.ext (Prod.mk.inj h3).1 h2)
  have h6 := kd_ad w [] false
  have h7 := kd_ad w' [] false
  rw [h4, h7] at h6
  simp [dcd] at h6
  rw [pr_inj h6.symm, h5]

theorem fib_none {h : ℕ} {d z} (hd : Fib h d z) (hk : kd d = none) : z = none := by
  rcases fib_inv hd with ⟨-, h1⟩ | ⟨w', c, h1, -, -⟩ | ⟨w', h1, -⟩
  · exact h1
  · rw [hk] at h1; simp at h1
  · rw [hk] at h1; simp at h1

theorem fib_stop {h : ℕ} {d z w} (hd : Fib h d z) (hk : kd d = some (pr w, none)) : Fib h (diamondStop (ad w)) z := by
  rcases fib_inv hd with ⟨h1, -⟩ | ⟨w', c, h1, -, -⟩ | ⟨w', h1, h2⟩
  · rw [hk] at h1; simp at h1
  · rw [hk] at h1; simp at h1
  · rw [hk] at h1
    simp only [Option.some.injEq, Prod.mk.injEq, and_true] at h1
    rwa [← pr_inj h1] at h2

/-- The branch sets are disjoint. -/
theorem fib_unique {h : ℕ} {d z z'} (hd : Fib h d z) (hd' : Fib h d z') : z = z' := by
  induction hd generalizing z' with
  | canon w c hw =>
    rcases fib_inv hd' with ⟨h1, -⟩ | ⟨w', c', -, h2, rfl⟩ | ⟨w', h1, -⟩
    · rw [kd_canon] at h1; simp at h1
    · rw [canon_inj h2]
    · rw [kd_canon] at h1; simp at h1
  | source => exact (fib_none hd' rfl).symm
  | sink => exact (fib_none hd' rfl).symm
  | mid b => exact (fib_none hd' rfl).symm
  | outside a d ha hd =>
    obtain ⟨u, -, -, rfl⟩ := hd
    exact (fib_none hd' (by simp [kd, ha])).symm
  | start w b z hw hz ih => exact ih (fib_stop hd' (kd_start w b))
  | path w b d z hw hd hz ih => exact ih (fib_stop hd' (kd_path hd))

theorem fib_mem {h : ℕ} {d z} (hd : Fib h d z) : d ∈ V(diamond (2 * h + 1)) := by
  rw [mem_diamond]
  cases hd with
  | canon w c hw => exact Or.inr (Or.inr ⟨_, _, by rw [List.length_cons, ad_length]; omega, rfl⟩)
  | source => exact Or.inl rfl
  | sink => exact Or.inr (Or.inl rfl)
  | mid b => exact Or.inr (Or.inr ⟨[], b, by simp, rfl⟩)
  | outside a d ha hd =>
    obtain ⟨u, -, h1, rfl⟩ := hd
    exact Or.inr (Or.inr ⟨_, _, by rwa [List.length_append], rfl⟩)
  | start w b z hw hz => exact Or.inr (Or.inr ⟨_, _, by rw [ad_length]; omega, rfl⟩)
  | path w b d z hw hd hz =>
    obtain ⟨u, -, h1, rfl⟩ := hd
    exact Or.inr (Or.inr ⟨_, _, by rwa [List.length_append], rfl⟩)

/-! ### The ends of a node -/

/-- The vertex of `H^s` at the start of a node (`false`) or at its end (`true`). -/
def ks : List Child → Bool → Option (List Child × Fin 3)
  | [], _ => none
  | (c, false) :: w, false => if c = 1 then ks w true else ks w false
  | (c, false) :: w, true => some (w, c)
  | (c, true) :: w, false => some (w, c)
  | (c, true) :: w, true => if c = 1 then ks w false else ks w true

/-- One of the two ends of the copy with the address `A`. -/
def en (A : List (Bool × Bool)) (b : Bool) : DiamondVertex := if b then diamondStop A else diamondStart A

theorem fib_ends {h : ℕ} : ∀ (w : List Child), w.length ≤ h → ∀ b, Fib h (en (ad w) (b.xor (fl w))) (ks w b)
  | [], _, b => by cases b; exacts [Fib.source, Fib.mid false]
  | (c, i) :: w, hw, b => by
    rw [List.length_cons] at hw
    have ih := fib_ends (h := h) w (by omega)
    have h1 := Fib.canon (h := h) w c (by omega)
    have h4 := ih false
    have h5 := ih true
    have h6 : Fib h (diamondStop (ad w)) (ks w (!fl w)) := by
      cases hf : fl w <;> rw [hf] at h4 h5
      exacts [h5, h4]
    have h2 := Fib.start w false _ (by omega) h6
    have h3 := Fib.start w true _ (by omega) h6
    rw [ad_cons]
    cases hf : fl w <;> rw [hf] at h2 h3 h4 h5 <;> fin_cases c <;> cases i <;> cases b <;>
      simp [fl, hf, en, bc, ks, canon, diamondStart, diamondStop] at h1 h2 h3 h4 h5 ⊢ <;> assumption

theorem ks_shift : ∀ (t L k : ℕ), k < 6 ^ L → ks (wo (L + t) (6 ^ t * k)) false = ks (wo L k) false
  | 0, L, k, _ => by simp
  | t + 1, L, k, hk => by
    rw [show 6 ^ (t + 1) * k = 6 ^ t * (6 * k + 0) by ring, show L + (t + 1) = L + 1 + t by ring,
      ks_shift t (L + 1) (6 * k + 0) (by rw [pow_succ]; omega), wo_child (by norm_num), dg_vals.1]
    rfl

theorem ks_succ : ∀ (L k : ℕ), k < 6 ^ L → ks (wo L k) true = if k + 1 = 6 ^ L then none else ks (wo L (k + 1)) false
  | 0, k, hk => by simp at hk; simp [hk, wo, ks]
  | L + 1, k, hk => by
    obtain ⟨q, m, hm, rfl⟩ : ∃ q m, m < 6 ∧ k = 6 * q + m := ⟨k / 6, k % 6, Nat.mod_lt _ (by norm_num), by omega⟩
    rw [pow_succ] at hk ⊢
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := dg_vals
    by_cases h5' : m = 5
    · subst h5'
      have ih := ks_succ L q (by omega)
      rw [wo_child hm, h5, show 6 * q + 5 + 1 = 6 * (q + 1) + 0 by ring, wo_child (by norm_num), h0]
      simp only [ks, Fin.reduceEq, zero_ne_one, ite_false, add_zero]
      rw [ih]
      by_cases h6 : q + 1 = 6 ^ L
      · rw [ite_eq_left h6, ite_eq_left (by omega)]
      · rw [ite_eq_right h6, ite_eq_right (by omega)]
    · rw [ite_eq_right (by omega), wo_child hm, add_assoc, wo_child (by omega)]
      interval_cases m
      · rw [h0, h1]; rfl
      · rw [h1, h2]; rfl
      · rw [h2, h3]; rfl
      · rw [h3, h4]; rfl
      · rw [h4, h5]; rfl
      · exact absurd rfl h5'

/-- The name of a position. -/
def kp (h j : ℕ) : Option (List Child × Fin 3) := if j = 6 ^ h then none else ks (wo h j) false

theorem kp_start {t L k h : ℕ} (hL : L + t = h) (hk : k < 6 ^ L) : kp h (6 ^ t * k) = ks (wo L k) false := by
  subst hL
  have h1 : 6 ^ t * k ≠ 6 ^ (L + t) := by
    rw [pow_add, mul_comm (6 ^ L)]
    exact fun h => hk.ne (Nat.eq_of_mul_eq_mul_left (by positivity) h)
  rw [kp, ite_eq_right h1, ks_shift t L k hk]

theorem kp_stop {t L k h : ℕ} (hL : L + t = h) (hk : k < 6 ^ L) : kp h (6 ^ t * (k + 1)) = ks (wo L k) true := by
  rw [ks_succ L k hk]
  by_cases h1 : k + 1 = 6 ^ L
  · rw [ite_eq_left h1, h1, kp, ite_eq_left (by rw [← hL, pow_add, mul_comm])]
  · rw [ite_eq_right h1, kp_start hL (by omega)]

theorem kp_guarded {h : ℕ} {e : Fin (6 ^ h + 1) × Fin (6 ^ h + 1)} (he : e ∈ nestedB h) : kp h e.1 = kp h e.2 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := dg_vals
  rcases mem_nestedB.1 he with rfl | ⟨t, k, ht, hk, h3⟩
  · have a1 := kp_start (h := h) (t := h) (L := 0) (k := 0) (by omega) (by simp)
    have a2 := kp_stop (h := h) (t := h) (L := 0) (k := 0) (by omega) (by simp)
    simp only [mul_zero, zero_add, mul_one] at a1 a2
    simp only [Fin.val_zero, Fin.val_last]
    rw [a1, a2]; rfl
  · have hk' : ∀ m < 6, 6 * k + m < 6 ^ (h - 1 - t + 1) := fun m hm => by rw [pow_succ]; omega
    have hL : h - 1 - t + 1 + t = h := by omega
    rcases h3 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rw [a1, a2]
    · rw [show 6 * k = 6 * k + 0 by rfl, kp_start hL (hk' 0 (by norm_num)), add_zero, kp_start hL (hk' 4 (by norm_num)), wo_child (by norm_num), 
        show 6 * k = 6 * k + 0 by rfl, wo_child (by norm_num), h0, h4]
      rfl
    · rw [kp_start hL (hk' 2 (by norm_num)), show 6 * k + 6 = 6 * k + 5 + 1 by rfl, kp_stop hL (hk' 5 (by norm_num)), wo_child (by norm_num), wo_child (by norm_num), h2, h5]
      rfl

section
variable {h : ℕ} (hh : 1 ≤ h)

/-- The component of the position with a given number. -/
def cq (j : ℕ) : V((nested h hh).atomicGraph) := cv (nested h hh) (Fin.ofNat (6 ^ h + 1) j)

theorem cq_guarded {a b : ℕ} (ha : a ≤ 6 ^ h) (hb : b ≤ 6 ^ h)
    (hab : ((⟨a, by omega⟩, ⟨b, by omega⟩) : Fin (6 ^ h + 1) × Fin (6 ^ h + 1)) ∈ nestedB h) : cq hh a = cq hh b := by
  have h1 : ∀ j ≤ 6 ^ h, ∀ hj : j < 6 ^ h + 1, Fin.ofNat (6 ^ h + 1) j = ⟨j, hj⟩ := fun j _ hj => Fin.ext (by simp [Nat.mod_eq_of_lt hj])
  rw [cq, cq, h1 a ha (by omega), h1 b hb (by omega)]
  have h2 : (intervalGraph (nestedB h)).Adj ⟨a, by omega⟩ ⟨b, by omega⟩ :=
    intervalGraph_adj.2 ⟨(nestedB_lt hab).ne, Or.inl hab⟩
  exact Subtype.ext (SimpleGraph.ConnectedComponent.sound h2.reachable)

theorem kp_comp (i j : Fin ((nested h hh).n + 1)) (hij : cv (nested h hh) i = cv (nested h hh) j) : kp h i = kp h j := by
  have h1 : (intervalGraph (nested h hh).guarded).Reachable i j := SimpleGraph.ConnectedComponent.exact (congrArg Subtype.val hij)
  obtain ⟨p⟩ := h1
  clear hij
  induction p with
  | nil => rfl
  | cons ha _ ih =>
    refine Eq.trans ?_ ih
    rcases (intervalGraph_adj.1 ha).2 with h2 | h2
    exacts [kp_guarded h2, (kp_guarded h2).symm]

/-- A position with a given name. -/
def cp (h : ℕ) : Option (List Child × Fin 3) → ℕ
  | none => 0
  | some (w, c) => 6 ^ (h - 1 - w.length) * (6 * val w + (2 * c + 1))

theorem cq_ends : ∀ w : List Child, w.length ≤ h → cq hh (6 ^ (h - w.length) * val w) = cq hh (cp h (ks w false)) ∧
    cq hh (6 ^ (h - w.length) * (val w + 1)) = cq hh (cp h (ks w true))
  | [], _ => by
    refine ⟨by simp [val, ks, cp], ?_⟩
    have := cq_guarded hh (Nat.zero_le _) le_rfl (mem_nestedB.2 (Or.inl rfl))
    simpa [val, ks, cp] using this.symm
  | a :: w, hw => by
    rw [List.length_cons] at hw ⊢
    obtain ⟨i1, i2⟩ := cq_ends w (by omega)
    have ht : h - (w.length + 1) < h := by omega
    have e0 : h - 1 - (h - (w.length + 1)) = w.length := by omega
    have e1 : h - w.length = h - (w.length + 1) + 1 := by omega
    have hk : val w < 6 ^ (h - 1 - (h - (w.length + 1))) := by rw [e0]; exact val_lt w
    have h1 := node_le ht hk
    have h2 : ∀ m ≤ 6, 6 ^ (h - (w.length + 1)) * (6 * val w + m) ≤ 6 ^ h := fun m hm => (Nat.mul_le_mul_left _ (by omega)).trans h1
    have g1 := cq_guarded hh (h2 0 (by norm_num)) (h2 4 (by norm_num)) (mem_nestedB.2 (Or.inr ⟨_, _, ht, hk, Or.inl ⟨rfl, rfl⟩⟩))
    have g2 := cq_guarded hh (h2 2 (by norm_num)) (h2 6 le_rfl) (mem_nestedB.2 (Or.inr ⟨_, _, ht, hk, Or.inr ⟨rfl, rfl⟩⟩))
    rw [e1, pow_succ, mul_assoc] at i1 i2
    rw [mul_add 6 (val w) 1, mul_one] at i2
    rw [add_zero] at g1
    have e2 : h - 1 - w.length = h - (w.length + 1) := by omega
    set P := 6 ^ (h - (w.length + 1))
    have key : ∀ m n : ℕ, m = n → cq hh (P * m) = cq hh (P * n) := fun m n hmn => by rw [hmn]
    obtain ⟨c, i⟩ := a
    fin_cases c <;> cases i
    · exact ⟨(key _ (6 * val w) (by simp [val, dn])).trans i1, ((key _ (6 * val w + (2 * 0 + 1)) (by simp [val, dn])).trans (by rw [ks, cp, e2]))⟩
    · exact ⟨((key _ (6 * val w + (2 * 0 + 1)) (by simp [val, dn]; try ring)).trans (by rw [ks, cp, e2])), (key _ (6 * val w + 2) (by simp [val, dn]; try ring)).trans (g2.trans i2)⟩
    · exact ⟨(key _ (6 * val w + 2) (by simp [val, dn]; try ring)).trans (g2.trans i2), ((key _ (6 * val w + (2 * 1 + 1)) (by simp [val, dn]; try ring)).trans (by rw [ks, cp, e2]))⟩
    · exact ⟨((key _ (6 * val w + (2 * 1 + 1)) (by simp [val, dn]; try ring)).trans (by rw [ks, cp, e2])), (key _ (6 * val w + 4) (by simp [val, dn]; try ring)).trans (g1.symm.trans i1)⟩
    · exact ⟨(key _ (6 * val w + 4) (by simp [val, dn]; try ring)).trans (g1.symm.trans i1), ((key _ (6 * val w + (2 * 2 + 1)) (by simp [val, dn]; try ring)).trans (by rw [ks, cp, e2]))⟩
    · exact ⟨((key _ (6 * val w + (2 * 2 + 1)) (by simp [val, dn]; try ring)).trans (by rw [ks, cp, e2])), (key _ (6 * val w + 6) (by simp [val, dn]; try ring)).trans i2⟩

theorem comp_kp (i : Fin ((nested h hh).n + 1)) : cv (nested h hh) i = cq hh (cp h (kp h i)) := by
  have h0 : (i : ℕ) < 6 ^ h + 1 := i.2
  have h1 : cv (nested h hh) i = cq hh i := congrArg (cv (nested h hh)) (Fin.ext (by simp [Nat.mod_eq_of_lt h0]))
  rw [h1, kp]
  split_ifs with h2
  · have := (cq_ends hh [] (Nat.zero_le _)).2
    simp only [val, List.length_nil, Nat.sub_zero, zero_add, mul_one, ks] at this
    rw [h2, this]
  · have h3 : (i : ℕ) < 6 ^ h := by omega
    have := (cq_ends hh (wo h i) (wo_length _ _).le).1
    rwa [wo_length, val_wo _ h3, Nat.sub_self, pow_zero, one_mul] at this

/-- The name of a vertex of `H^s`. -/
def kv (v : V((nested h hh).atomicGraph)) : Option (List Child × Fin 3) := kp h (Classical.choose (cv_surj v) : Fin ((nested h hh).n + 1))

theorem kv_cv (i : Fin ((nested h hh).n + 1)) : kv hh (cv (nested h hh) i) = kp h i :=
  kp_comp hh _ _ (Classical.choose_spec (cv_surj (cv (nested h hh) i)))

theorem kv_inj {v w : V((nested h hh).atomicGraph)} (hvw : kv hh v = kv hh w) : v = w := by
  obtain ⟨i, rfl⟩ := cv_surj v
  obtain ⟨j, rfl⟩ := cv_surj w
  rw [kv_cv, kv_cv] at hvw
  rw [comp_kp hh i, comp_kp hh j, hvw]

/-- The two ends of an atom lie in the branch sets of their components, and the diamond has an edge between them. -/
theorem atom_link (r : Fin (nested h hh).n) : ∃ x ∈ {d | Fib h d (kv hh (cv (nested h hh) r.castSucc))},
    ∃ y ∈ {d | Fib h d (kv hh (cv (nested h hh) r.succ))}, ∃ f, (diamond (2 * h + 1)).IsLink f x y := by
  have h0 : (r : ℕ) < 6 ^ h := r.2
  have hw : (wo h r).length = h := wo_length _ _
  have hl := diamond_link (h := 2 * h + 1) (w := ad (wo h r)) (by rw [ad_length, hw])
  have a1 := kp_start (h := h) (t := 0) (L := h) (k := r) (by omega) h0
  have a2 := kp_stop (h := h) (t := 0) (L := h) (k := r) (by omega) h0
  rw [pow_zero, one_mul] at a1 a2
  have b1 := fib_ends (h := h) (wo h r) hw.le false
  have b2 := fib_ends (h := h) (wo h r) hw.le true
  rw [← a1] at b1
  rw [← a2] at b2
  rw [kv_cv, kv_cv]
  simp only [Fin.val_succ, Fin.val_castSucc]
  cases hf : fl (wo h r) <;> rw [hf] at b1 b2
  · exact ⟨_, b1, _, b2, _, hl⟩
  · exact ⟨_, b1, _, b2, _, hl.symm⟩

/-- Lemma 9.6. -/
theorem nested_minor : Mnr 2 (hs (nested h hh)) (diamond (2 * h + 1)) := by
  refine mnr_of_sets (simplification_simple _) (S := fun v => {d | Fib h d (kv hh v)}) (fun z _ d hd => fib_mem hd) (fun z _ => ?_)
    (fun z _ w _ hzw => Set.disjoint_left.2 fun d hd hd' => hzw (kv_inj hh (fib_unique hd hd'))) fun e a b hl => ?_
  · obtain ⟨i, rfl⟩ := cv_surj z
    have h1 : ∃ d, Fib h d (kv hh (cv (nested h hh) i)) := by
      rw [kv_cv, kp]
      split_ifs with h2
      · exact ⟨_, Fib.source⟩
      · exact ⟨_, fib_ends (h := h) (wo h i) (wo_length _ _).le false⟩
    obtain ⟨d, hd⟩ := h1
    exact isConn_of_center _ (fib_reach hd).right_mem fun x hx => fib_reach hx
  · obtain ⟨-, -, r, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hs_link hl
    · exact atom_link hh r
    · obtain ⟨x, hx, y, hy, f, hf⟩ := atom_link hh r
      exact ⟨y, hy, x, hx, f, hf.symm⟩

end

end SpanningTreesIsometricSubgraphsNetwork
