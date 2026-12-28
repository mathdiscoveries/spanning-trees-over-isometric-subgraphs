/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import SpanningTreesIsometricSubgraphsNetwork.Walks
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Fintype.Fin

/-!
# A closed walk through a subdivided graph

The closed walk of Lemma 8.6 of the written proof, for the subdivision of a connected graph `G` in which the edge `e` becomes a path
with `m e ≥ 2` edges. Instead of an Euler tour of the doubled graph the file extends a closed walk step by step: at a vertex on the
walk it inserts the path of a new edge, forwards and backwards. So every edge is used, and every subdividing vertex is
visited at most twice.
-/

@[expose] public section

open scoped Graph

noncomputable section

namespace SpanningTreesIsometricSubgraphsNetwork

variable {α β : Type} {G : Graph α β}

/-- The vertices of the subdivision: the vertices of `G`, and the positions on the edges. -/
abbrev Letter (G : Graph α β) : Type := V(G) ⊕ (E(G) × ℕ)

section
variable (x y : E(G) → V(G)) (m : E(G) → ℕ)

/-- The vertex with number `j` on the path of `e`. -/
def pv (e : E(G)) (j : ℕ) : Letter G := if j = 0 then .inl (x e) else if j = m e then .inl (y e) else .inr (e, j)

/-- Neighbours in the subdivision. -/
def Step (u w : Letter G) : Prop := ∃ e j, j < m e ∧ ((u = pv x y m e j ∧ w = pv x y m e (j + 1)) ∨ (u = pv x y m e (j + 1) ∧ w = pv x y m e j))

/-- The letters strictly inside the path of `e`. -/
def mid (e : E(G)) : List (Letter G) := (List.range (m e - 1)).map fun i => .inr (e, i + 1)
end

/-- The letters `a`, `b` follow each other somewhere in the word. -/
def Occ {X : Type} (a b : X) (w : List X) : Prop := ¬ w.IsChain fun p q => ¬ (p = a ∧ q = b)

theorem occ_split {X : Type} {a b c : X} {l₁ l₂ : List X} : Occ a b (l₁ ++ c :: l₂) ↔ Occ a b (l₁ ++ [c]) ∨ Occ a b (c :: l₂) := by
  rw [Occ, List.isChain_split, not_and_or]; rfl

theorem occ_iff {X : Type} {a b : X} {w : List X} : Occ a b w ↔ ∃ (i : ℕ) (h : i + 1 < w.length), w[i] = a ∧ w[i + 1] = b := by
  rw [Occ, List.isChain_iff_getElem]
  push Not
  rfl

variable {x y : E(G) → V(G)} {m : E(G) → ℕ}

theorem Step.symm {u w : Letter G} (h : Step x y m u w) : Step x y m w u := by
  obtain ⟨e, j, hj, h⟩ := h
  exact ⟨e, j, hj, h.symm.imp (fun h => ⟨h.2, h.1⟩) fun h => ⟨h.2, h.1⟩⟩

theorem pv_zero (e : E(G)) : pv x y m e 0 = .inl (x e) := by simp [pv]

theorem pv_last {e : E(G)} (h : 0 < m e) : pv x y m e (m e) = .inl (y e) := by simp [pv, h.ne']

theorem pv_mid {e : E(G)} {j : ℕ} (h0 : 0 < j) (hj : j < m e) : pv x y m e j = .inr (e, j) := by simp [pv, h0.ne', hj.ne]

/-- The word of the whole path of an edge. -/
theorem path_word {e : E(G)} (h : 2 ≤ m e) : (List.range (m e + 1)).map (pv x y m e) = .inl (x e) :: (mid m e ++ [.inl (y e)]) := by
  obtain ⟨k, hk⟩ : ∃ k, m e = k + 1 := ⟨m e - 1, by omega⟩
  rw [List.range_succ_eq_map, List.map_cons, pv_zero, List.map_map]
  congr 1
  have h1 : List.range (m e) = List.range k ++ [k] := by rw [hk, List.range_succ]
  rw [h1, List.map_append, mid]
  have h2 : m e - 1 = k := by omega
  rw [h2]
  congr 1
  · refine List.map_congr_left fun i hi => ?_
    exact pv_mid (Nat.succ_pos _) (by have := List.mem_range.1 hi; omega)
  · simp only [List.map_cons, List.map_nil, Function.comp_apply, Nat.succ_eq_add_one]
    rw [← hk, pv_last (by omega)]

theorem path_chain {e : E(G)} (h : 2 ≤ m e) : (Sum.inl (x e) :: (mid m e ++ [Sum.inl (y e)])).IsChain (Step x y m) := by
  rw [← path_word h, List.isChain_iff_getElem]
  intro i hi
  simp only [List.length_map, List.length_range] at hi
  simp only [List.getElem_map, List.getElem_range]
  exact ⟨e, i, by omega, Or.inl ⟨rfl, rfl⟩⟩

theorem path_occ {e : E(G)} (h : 2 ≤ m e) {j : ℕ} (hj : j < m e) :
    Occ (pv x y m e j) (pv x y m e (j + 1)) (Sum.inl (x e) :: (mid m e ++ [Sum.inl (y e)])) := by
  rw [← path_word h, occ_iff]
  exact ⟨j, by simp only [List.length_map, List.length_range]; omega, by simp⟩

theorem path_chain' {e : E(G)} (h : 2 ≤ m e) : (Sum.inl (y e) :: ((mid m e).reverse ++ [Sum.inl (x e)])).IsChain (Step x y m) := by
  have h1 : (Sum.inl (y e) :: ((mid m e).reverse ++ [Sum.inl (x e)])) = (Sum.inl (x e) :: (mid m e ++ [Sum.inl (y e)])).reverse := by simp
  rw [h1, List.isChain_reverse]
  exact (path_chain h).imp fun _ _ h => h.symm

variable (x y m) in
/-- A closed walk at `c` that uses all edges of the paths of the edges in `F` and visits the subdividing vertices of these paths at
most twice and no other subdividing vertices. -/
structure WordFor (c : V(G)) (F : Set E(G)) (w : List (Letter G)) : Prop where
  head : w.head? = some (.inl c)
  last : w.getLast? = some (.inl c)
  chain : w.IsChain (Step x y m)
  occ : ∀ e ∈ F, ∀ j < m e, Occ (pv x y m e j) (pv x y m e (j + 1)) w
  count : ∀ (e : E(G)) (j : ℕ) (a b d : ℕ) (hab : a < b) (hbd : b < d) (hd : d < w.length),
    ¬ (w[a] = .inr (e, j) ∧ w[b] = .inr (e, j) ∧ w[d] = .inr (e, j))
  none : ∀ e ∉ F, ∀ j, Sum.inr (e, j) ∉ w

/-- Three positions with the same letter are three occurrences. -/
theorem count_three {X : Type} [i : BEq X] [LawfulBEq X] {w : List X} {l : X} : (∀ (a b d : ℕ) (_ : a < b) (_ : b < d) (_ : d < w.length),
    ¬ (w[a] = l ∧ w[b] = l ∧ w[d] = l)) ↔ w.count l ≤ 2 := by
  classical
  obtain rfl : i = instBEqOfDecidableEq := lawful_beq_subsingleton _ _
  let v : List.Vector X w.length := ⟨w, rfl⟩
  have h1 : (Finset.univ.filter fun i => v.get i = l).card = w.count l := Fin.card_filter_univ_eq_vector_get_eq_count l v
  rw [← h1, ← not_iff_not, not_le, Finset.two_lt_card]
  push Not
  have hg : ∀ i : Fin w.length, v.get i = w[i] := fun i => rfl
  constructor
  · rintro ⟨a, b, d, hab, hbd, hd, h3, h4, h5⟩
    refine ⟨⟨a, by omega⟩, ?_, ⟨b, by omega⟩, ?_, ⟨d, hd⟩, ?_, ?_, ?_, ?_⟩ <;> simp [hg, h3, h4, h5, Fin.ext_iff] <;> omega
  · rintro ⟨a, ha, b, hb, d, hd, hab, had, hbd⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hg] at ha hb hd
    have key : ∀ a b d : Fin w.length, w[a] = l → w[b] = l → w[d] = l → a < b → b < d →
        ∃ (a b d : ℕ) (_ : a < b) (_ : b < d) (_ : d < w.length), w[a] = l ∧ w[b] = l ∧ w[d] = l := fun a b d ha hb hd h1 h2 =>
      ⟨a, b, d, h1, h2, d.2, ha, hb, hd⟩
    rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne had with h2 | h2 <;> rcases lt_or_gt_of_ne hbd with h3 | h3
    · exact key a b d ha hb hd h1 h3
    · exact key a d b ha hd hb h2 h3
    · omega
    · exact key d a b hd ha hb h2 h1
    · exact key b a d hb ha hd h1 h2
    · omega
    · exact key b d a hb hd ha h3 h2
    · exact key d b a hd hb ha h3 h1

/-- Inserting a detour at the letter `u`. -/
theorem WordFor.insert (hm : ∀ e, 2 ≤ m e) {c : V(G)} {F : Set E(G)} {w : List (Letter G)} (h : WordFor x y m c F w) {e : E(G)} (he : e ∉ F)
    {u z : V(G)} {l : List (Letter G)} (hl : (u = x e ∧ z = y e ∧ l = mid m e) ∨ (u = y e ∧ z = x e ∧ l = (mid m e).reverse))
    (hu : Sum.inl u ∈ w) : ∃ w', WordFor x y m c (Insert.insert e F) w' := by
  classical
  obtain ⟨w₁, w₂, rfl⟩ := List.append_of_mem hu
  have hch : (Sum.inl u :: (l ++ [Sum.inl z])).IsChain (Step x y m) := by
    rcases hl with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact path_chain (hm e)
    · exact path_chain' (hm e)
  have hch' : (Sum.inl z :: (l.reverse ++ [Sum.inl u])).IsChain (Step x y m) := by
    rcases hl with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact path_chain' (hm e)
    · rw [List.reverse_reverse]; exact path_chain (hm e)
  have hoc : ∀ j < m e, Occ (pv x y m e j) (pv x y m e (j + 1)) (Sum.inl u :: (l ++ [Sum.inl z])) ∨
      Occ (pv x y m e j) (pv x y m e (j + 1)) (Sum.inl z :: (l.reverse ++ [Sum.inl u])) := fun j hj => by
    rcases hl with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact Or.inl (path_occ (hm e) hj)
    · rw [List.reverse_reverse]; exact Or.inr (path_occ (hm e) hj)
  have hcount : ∀ (f : E(G)) j, l.count (Sum.inr (f, j)) ≤ if f = e then 1 else 0 := fun f j => by
    have h1 : (mid m e).count (Sum.inr (f, j)) ≤ if f = e then 1 else 0 := by
      split_ifs with hf
      · refine List.nodup_iff_count_le_one.1 (List.Nodup.map (fun a b hab => ?_) List.nodup_range) _
        simpa using hab
      · refine (List.count_eq_zero.2 fun hmem => ?_).le
        obtain ⟨i, -, hi⟩ := List.mem_map.1 hmem
        exact hf (congrArg Prod.fst (Sum.inr_injective hi)).symm
    rcases hl with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
    · exact h1
    · rw [List.count_reverse]; exact h1
  let w' := w₁ ++ Sum.inl u :: (l ++ Sum.inl z :: (l.reverse ++ Sum.inl u :: w₂))
  have e1 : ∀ R : Letter G → Letter G → Prop, w'.IsChain R ↔ (w₁ ++ [Sum.inl u]).IsChain R ∧ (Sum.inl u :: (l ++ [Sum.inl z])).IsChain R ∧
      (Sum.inl z :: (l.reverse ++ [Sum.inl u])).IsChain R ∧ (Sum.inl u :: w₂).IsChain R := by
    intro R
    have a1 := List.isChain_split (R := R) (c := Sum.inl u) (l₁ := w₁) (l₂ := l ++ Sum.inl z :: (l.reverse ++ Sum.inl u :: w₂))
    have a2 := List.isChain_split (R := R) (c := Sum.inl z) (l₁ := Sum.inl u :: l) (l₂ := l.reverse ++ Sum.inl u :: w₂)
    have a3 := List.isChain_split (R := R) (c := Sum.inl u) (l₁ := Sum.inl z :: l.reverse) (l₂ := w₂)
    simp only [List.cons_append] at a2 a3
    rw [a1, a2, a3]
  have hocc : ∀ a b, Occ a b w' ↔ Occ a b (w₁ ++ Sum.inl u :: w₂) ∨ Occ a b (Sum.inl u :: (l ++ [Sum.inl z])) ∨ Occ a b (Sum.inl z :: (l.reverse ++ [Sum.inl u])) := by
    intro a b
    have h3 := occ_split (a := a) (b := b) (c := Sum.inl u) (l₁ := w₁) (l₂ := w₂)
    have h2 := e1 fun p q => ¬ (p = a ∧ q = b)
    simp only [Occ] at h3 ⊢
    rw [h3, h2]; tauto
  have hcnt : ∀ f j, w'.count (Sum.inr (f, j)) = (w₁ ++ Sum.inl u :: w₂).count (Sum.inr (f, j)) + 2 * l.count (Sum.inr (f, j)) := fun f j => by
    simp only [w', List.count_append, List.count_cons, List.count_reverse]
    simp; ring
  have hcz : ∀ f ∉ F, ∀ j, (w₁ ++ Sum.inl u :: w₂).count (Sum.inr (f, j)) = 0 := fun f hf j => List.count_eq_zero.2 (h.none f hf j)
  refine ⟨w', ?_, ?_, ?_, fun f hf j hj => ?_, fun f j => ?_, fun f hf j => ?_⟩
  · have := h.head
    cases w₁ with
    | nil => simpa [w'] using this
    | cons a w₁ => simpa [w'] using this
  · have := h.last
    rw [List.getLast?_append_cons] at this
    have h2 : w' = (w₁ ++ Sum.inl u :: (l ++ Sum.inl z :: l.reverse)) ++ Sum.inl u :: w₂ := by simp [w']
    rw [h2, List.getLast?_append_cons]; exact this
  · obtain ⟨h1, h2⟩ := List.isChain_split.1 h.chain
    exact (e1 _).2 ⟨h1, hch, hch', h2⟩
  · rw [hocc]
    rcases hf with rfl | hf
    · exact Or.inr (hoc j hj)
    · exact Or.inl (h.occ f hf j hj)
  · rw [count_three, hcnt]
    have h1 := hcount f j
    by_cases hf : f = e
    · subst hf
      rw [hcz f he j]; rw [ite_eq_left rfl] at h1; omega
    · rw [ite_eq_right hf] at h1
      have := count_three.1 (h.count f j)
      omega
  · have h1 := hcount f j
    rw [Set.mem_insert_iff, not_or] at hf
    rw [ite_eq_right hf.1] at h1
    rw [← List.count_eq_zero, hcnt, hcz f hf.2 j]; omega

/-- The vertices of `G` on the closed walk of all edges, and the walk itself. -/
theorem exists_word [Finite E(G)] (hc : IsConn G) (hl : ∀ e : E(G), G.IsLink e (x e) (y e)) (hm : ∀ e, 2 ≤ m e) :
    ∃ c w, WordFor x y m c Set.univ w ∧ ∀ v, Sum.inl v ∈ w := by
  classical
  have : Fintype E(G) := Fintype.ofFinite _
  obtain ⟨c, hcV⟩ := hc.1
  let c' : V(G) := ⟨c, hcV⟩
  have hpos : ∀ e, 0 < m e := fun e => by have := hm e; omega
  have hends : ∀ {F : Set E(G)} {w}, WordFor x y m c' F w → ∀ e ∈ F, Sum.inl (x e) ∈ w ∧ Sum.inl (y e) ∈ w := by
    intro F w h e he
    constructor
    · obtain ⟨i, hi, h1, -⟩ := occ_iff.1 (h.occ e he 0 (hpos e))
      rw [pv_zero] at h1; rw [← h1]; exact List.getElem_mem _
    · obtain ⟨i, hi, -, h1⟩ := occ_iff.1 (h.occ e he (m e - 1) (by have := hpos e; omega))
      rw [Nat.sub_add_cancel (hpos e), pv_last (hpos e)] at h1; rw [← h1]; exact List.getElem_mem _
  have hstart : ∀ {F : Set E(G)} {w}, WordFor x y m c' F w → Sum.inl c' ∈ w := fun h => List.mem_of_mem_head? h.head
  -- the walk can be extended while an edge is missing
  have hstep : ∀ {F : Set E(G)} {w}, WordFor x y m c' F w → (∀ e ∉ F, Sum.inl (x e) ∉ w ∧ Sum.inl (y e) ∉ w) → ∀ v, Sum.inl v ∈ w := by
    intro F w h hno v
    have h1 := (hc.reach hcV v.2).closed (W := {a | ∃ ha : a ∈ V(G), Sum.inl ⟨a, ha⟩ ∈ w}) (fun f a b hf ha => ?_) ⟨hcV, hstart h⟩
    · exact h1.choose_spec
    · obtain ⟨ha, haw⟩ := ha
      refine ⟨hf.right_mem, ?_⟩
      let e : E(G) := ⟨f, hf.edge_mem⟩
      have heq : ((x e : α) = a ∧ (y e : α) = b) ∨ ((x e : α) = b ∧ (y e : α) = a) := (hl e).eq_and_eq_or_eq_and_eq hf
      have heF : e ∈ F := by
        by_contra he
        rcases heq with ⟨h2, -⟩ | ⟨-, h2⟩
        · exact (hno e he).1 (by rw [show x e = ⟨a, ha⟩ from Subtype.ext h2]; exact haw)
        · exact (hno e he).2 (by rw [show y e = ⟨a, ha⟩ from Subtype.ext h2]; exact haw)
      rcases heq with ⟨-, h2⟩ | ⟨h2, -⟩
      · rw [← show y e = ⟨b, hf.right_mem⟩ from Subtype.ext h2]; exact (hends h e heF).2
      · rw [← show x e = ⟨b, hf.right_mem⟩ from Subtype.ext h2]; exact (hends h e heF).1
  have key : ∀ k : ℕ, ∃ (F : Finset E(G)) (w : _), WordFor x y m c' F w ∧ (k ≤ F.card ∨ F = Finset.univ) := by
    intro k
    induction k with
    | zero =>
      refine ⟨∅, [Sum.inl c'], ⟨rfl, rfl, List.IsChain.singleton _, fun e he => absurd he (by simp), fun e j a b d hab hbd hd => ?_, fun e _ j => by simp⟩,
        Or.inl (Nat.zero_le _)⟩
      simp only [List.length_singleton] at hd; omega
    | succ k ih =>
      obtain ⟨F, w, h, hF⟩ := ih
      by_cases hu : F = Finset.univ
      · exact ⟨F, w, h, Or.inr hu⟩
      have hF := hF.resolve_right hu
      obtain ⟨e, he, hew⟩ : ∃ e ∉ (F : Set E(G)), Sum.inl (x e) ∈ w ∨ Sum.inl (y e) ∈ w := by
        by_contra hno
        push Not at hno
        have hall := hstep h hno
        exact hu (Finset.eq_univ_of_forall fun e => by
          by_contra he
          exact (hno e (by simpa using he)).1 (hall _))
      have hins : ∃ w', WordFor x y m c' (Insert.insert e (F : Set E(G))) w' := by
        rcases hew with hew | hew
        · exact h.insert hm he (Or.inl ⟨rfl, rfl, rfl⟩) hew
        · exact h.insert hm he (Or.inr ⟨rfl, rfl, rfl⟩) hew
      obtain ⟨w', h'⟩ := hins
      refine ⟨Insert.insert e F, w', by rwa [Finset.coe_insert], Or.inl ?_⟩
      rw [Finset.card_insert_of_notMem (by simpa using he)]; omega
  obtain ⟨F, w, h, hF⟩ := key (Fintype.card E(G) + 1)
  have hF : F = Finset.univ := hF.resolve_left fun h => by have := Finset.card_le_univ F; omega
  subst hF
  rw [Finset.coe_univ] at h
  exact ⟨c', w, h, hstep h fun e he => absurd (Set.mem_univ e) he⟩

end SpanningTreesIsometricSubgraphsNetwork
