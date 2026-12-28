/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import SpanningTreesIsometricSubgraphsNetwork.Instances
public import SpanningTreesIsometricSubgraphsNetwork.Subdivisions
public import SpanningTreesIsometricSubgraphsNetwork.ClosedWalks

/-!
# The instance of a closed walk

Lemma 8.6 of the written proof. The positions of a closed walk are the numbers `0, …, n`, and the protected intervals join the
first position of each letter to its later positions. For the closed walk through a subdivided graph the graph `H^s` is this
subdivision, and the number `U` is at most `3/2`.
-/

@[expose] public section

open scoped Graph

noncomputable section

namespace SpanningTreesIsometricSubgraphsNetwork

section Word

variable {X : Type} {n : ℕ} (w : Fin (n + 1) → X)

theorem exists_first (j : Fin (n + 1)) : ∃ i, w i = w j ∧ ∀ k, w k = w j → i ≤ k := by
  classical
  have h : (Finset.univ.filter fun i => w i = w j).Nonempty := ⟨j, by simp⟩
  exact ⟨_, (Finset.mem_filter.1 (Finset.min'_mem _ h)).2, fun k hk => Finset.min'_le _ _ (by simpa using hk)⟩

/-- The first position with the same letter as the position `j`. -/
def fst (j : Fin (n + 1)) : Fin (n + 1) := (exists_first w j).choose

theorem fst_letter (j : Fin (n + 1)) : w (fst w j) = w j := (exists_first w j).choose_spec.1

theorem fst_le {j k : Fin (n + 1)} (h : w k = w j) : fst w j ≤ k := (exists_first w j).choose_spec.2 k h

theorem fst_congr {i j : Fin (n + 1)} (h : w i = w j) : fst w i = fst w j :=
  le_antisymm (fst_le w ((fst_letter w j).trans h.symm)) (fst_le w ((fst_letter w i).trans h))

open Classical in
/-- The intervals from the first position of a letter to its later positions. -/
def wordB : Finset (Fin (n + 1) × Fin (n + 1)) := Finset.univ.filter fun e => e.1 < e.2 ∧ e.1 = fst w e.2

theorem mem_wordB {e : Fin (n + 1) × Fin (n + 1)} : e ∈ wordB w ↔ e.1 < e.2 ∧ e.1 = fst w e.2 := by simp [wordB]

theorem wordB_acyclic : (intervalGraph (wordB w)).IsAcyclic := by
  classical
  refine acyclic_of_solve fun ξ => ⟨fun j => if fst w j = j then 0 else ξ (fst w j, j), fun e he => ?_⟩
  obtain ⟨h1, h2⟩ := (mem_wordB w).1 he
  have h3 : fst w e.1 = e.1 := by rw [h2]; exact fst_congr w (fst_letter w _)
  have h4 : fst w e.2 ≠ e.2 := by rw [← h2]; exact h1.ne
  dsimp only
  rw [ite_eq_left h3, ite_eq_right h4, ← h2, sub_zero]

/-- The instance of a word with equal first and last letters. -/
def wordInstance (hn : 2 ≤ n) (hw : w 0 = w (Fin.last n)) : RecoveryInstance :=
  mkInstance n hn (wordB w) (fun _ he => ((mem_wordB w).1 he).1)
    ((mem_wordB w).2 ⟨Fin.pos_iff_ne_zero.2 fun h => by have := congrArg Fin.val h; simp at this; omega,
      le_antisymm (Fin.zero_le _) (fst_le w hw)⟩) (wordB_acyclic w)

variable {w} {hn : 2 ≤ n} {hw : w 0 = w (Fin.last n)}

theorem word_comp {i j : Fin (n + 1)} : comp (wordInstance w hn hw) i = comp (wordInstance w hn hw) j ↔ w i = w j := by
  constructor
  · intro h
    obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.eq.1 h
    induction p with
    | nil => rfl
    | cons hadj p ih =>
      refine Eq.trans ?_ (ih (SimpleGraph.ConnectedComponent.eq.2 ⟨p⟩))
      have h1 : ∀ {e : Fin (n + 1) × Fin (n + 1)}, e ∈ wordB w → w e.1 = w e.2 := fun he => by
        rw [((mem_wordB w).1 he).2, fst_letter w]
      rcases (intervalGraph_adj.1 hadj).2 with h2 | h2
      · exact h1 h2
      · exact (h1 h2).symm
  · intro h
    let c : Fin (n + 1) → (intervalGraph (wordB w)).ConnectedComponent := fun j => comp (wordInstance w hn hw) j
    have key : ∀ j, c (fst w j) = c j := fun j => by
      by_cases h1 : fst w j = j
      · rw [h1]
      · have h2 : fst w j < j := lt_of_le_of_ne (fst_le w rfl) h1
        exact SimpleGraph.ConnectedComponent.eq.2 (SimpleGraph.Adj.reachable (intervalGraph_adj.2 ⟨h1, Or.inl ((mem_wordB w).2 ⟨h2, rfl⟩)⟩))
    change c i = c j
    rw [← key i, ← key j, fst_congr w h]

/-- The bound for `U` in Lemma 8.6 for a walk in which one of two neighbouring letters is visited at most twice. -/
theorem word_uprop (A : Set X) (h1 : ∀ r : Fin n, w r.castSucc ∈ A ∨ w r.succ ∈ A)
    (h2 : ∀ a b d : Fin (n + 1), a < b → b < d → w a ∈ A → ¬ (w b = w a ∧ w d = w a)) : UProp (wordInstance w hn hw) (3 / 2) := by
  classical
  refine uprop_of_potential mk_unit ?_
  change ∀ ξ : Fin (n + 1) × Fin (n + 1) → ℝ, (∀ e ∈ wordB w, |ξ e| ≤ 1) → ∃ φ : Fin (n + 1) → ℝ, (∀ e ∈ wordB w, φ e.2 - φ e.1 = ξ e) ∧ ∀ r : Fin n, |φ r.succ - φ r.castSucc| ≤ 3 / 2
  intro ξ hξ
  let φ : Fin (n + 1) → ℝ := fun i => if w i ∈ A then
      if h : ∃ j, (i, j) ∈ wordB w then -(ξ (i, h.choose) / 2) else if fst w i = i then 0 else ξ (fst w i, i) / 2
    else if fst w i = i then 0 else ξ (fst w i, i)
  have hmem : ∀ i, fst w i ≠ i → (fst w i, i) ∈ wordB w := fun i h => (mem_wordB w).2 ⟨lt_of_le_of_ne (fst_le w rfl) h, rfl⟩
  have hA : ∀ i, w i ∈ A → |φ i| ≤ 1 / 2 := fun i hi => by
    simp only [φ, hi, ite_true]
    split_ifs with h3 h4
    · have := hξ _ h3.choose_spec
      rw [abs_neg, abs_div, abs_two]; linarith
    · norm_num
    · have := hξ _ (hmem i h4)
      rw [abs_div, abs_two]; linarith
  have hall : ∀ i, |φ i| ≤ 1 := fun i => by
    by_cases hi : w i ∈ A
    · exact (hA i hi).trans (by norm_num)
    · simp only [φ, hi, ite_false]
      split_ifs with h4
      · norm_num
      · exact hξ _ (hmem i h4)
  refine ⟨φ, fun e he => ?_, fun r => ?_⟩
  · obtain ⟨a, b⟩ := e
    obtain ⟨h3, h4⟩ := (mem_wordB w).1 he
    dsimp only at h3 h4 ⊢
    have h5 : w b = w a := by rw [h4, fst_letter w]
    have h6 : fst w a = a := by rw [← fst_congr w h5, ← h4]
    have h7 : fst w b ≠ b := by rw [← h4]; exact h3.ne
    have h8 : ¬ ∃ j, (b, j) ∈ wordB w := fun ⟨j, hj⟩ => by
      obtain ⟨h9, h10⟩ := (mem_wordB w).1 hj
      dsimp only at h9 h10
      have h11 : w j = w b := by rw [h10, fst_letter w]
      exact h7 (by rw [← fst_congr w h11, ← h10])
    by_cases hi : w a ∈ A
    · have hi' : w b ∈ A := h5 ▸ hi
      have h9 : ∃ j, (a, j) ∈ wordB w := ⟨b, he⟩
      have h10 : h9.choose = b := by
        obtain ⟨h11, h12⟩ := (mem_wordB w).1 h9.choose_spec
        dsimp only at h11 h12
        have h13 : w h9.choose = w a := by conv_rhs => rw [h12]
                                           exact (fst_letter w _).symm
        rcases lt_trichotomy h9.choose b with h | h | h
        · exact absurd ⟨h13, h5⟩ (h2 a _ b h11 h hi)
        · exact h
        · exact absurd ⟨h5, h13⟩ (h2 a b _ h3 h hi)
      simp only [φ, hi, hi', ite_true, h8, dite_false, h7, ite_false, h9, dite_true]
      rw [h10, ← h4]; ring
    · have hi' : w b ∉ A := h5 ▸ hi
      simp only [φ, hi, hi', ite_false, h7, h6, ite_true]
      rw [← h4, sub_zero]
  · refine (abs_sub _ _).trans ?_
    rcases h1 r with h | h
    · linarith [hA _ h, hall r.succ]
    · linarith [hA _ h, hall r.castSucc]

end Word

/-! ### The closed walk through a subdivided graph -/

variable {α β : Type} {G : Graph α β}

/-- Lemma 8.6: an instance whose graph `H^s` is the subdivision of `G` with the given numbers of edges on the paths. -/
theorem exists_walk_instance (hG : IsFiniteLoopless G) (hc : IsConn G) (he : E(G).Nonempty) (m : E(G) → ℕ) (hm : ∀ e, 2 ≤ m e) :
    ∃ I : RecoveryInstance, I.IsUnitWidth ∧ I.IsAtomicOrGuarded ∧ (∀ r : Fin I.n, (r.castSucc, r.succ) ∈ I.reports) ∧ UProp I (3 / 2) ∧
      ∃ D : SubData (hs I) G, D.m = m := by
  classical
  have hEf : Finite E(G) := hG.2.1
  have hl0 : ∀ e : E(G), ∃ x y : V(G), G.IsLink e x y := fun e => by
    obtain ⟨a, b, h⟩ := Graph.exists_isLink_of_mem_edgeSet e.2
    exact ⟨⟨a, h.left_mem⟩, ⟨b, h.right_mem⟩, h⟩
  choose x y hl using hl0
  have hne : ∀ e, x e ≠ y e := fun e h => hG.ne (hl e) (congrArg Subtype.val h)
  obtain ⟨c, l, hw, hall⟩ := exists_word hc hl hm
  have hpos : ∀ e, 0 < m e := fun e => by have := hm e; omega
  obtain ⟨e₀, he₀⟩ := he
  have hget0 : ∀ h : 0 < l.length, l[0] = .inl c := fun h => by
    have := hw.head; rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h] at this; exact Option.some_injective _ this
  have hgetl : ∀ h : l.length - 1 < l.length, l[l.length - 1] = .inl c := fun h => by
    have := hw.last; rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem h] at this; exact Option.some_injective _ this
  -- the length
  have hlen : 3 ≤ l.length := by
    obtain ⟨i, hi, -, h1⟩ := occ_iff.1 (hw.occ ⟨e₀, he₀⟩ trivial 0 (hpos _))
    rw [pv_mid (Nat.succ_pos _) (hm _)] at h1
    by_contra h2
    have h3 : i + 1 = l.length - 1 := by omega
    have h4 := hgetl (by omega)
    simp only [← h3] at h4
    rw [h1] at h4; exact absurd h4 (by simp)
  obtain ⟨n, hn⟩ : ∃ n, l.length = n + 1 := ⟨l.length - 1, by omega⟩
  let w : Fin (n + 1) → Letter G := fun i => l[i.1]'(by omega)
  have hw0 : w 0 = w (Fin.last n) := by
    change l[0] = l[n]
    have h1 := hgetl (by omega)
    simp only [hn, Nat.add_sub_cancel] at h1
    rw [hget0 (by omega), h1]
  let I := wordInstance w (by omega) hw0
  have hstep : ∀ r : Fin n, Step x y m (w r.castSucc) (w r.succ) := fun r => List.isChain_iff_getElem.1 hw.chain r (by omega)
  have hoccur : ∀ e j, j < m e → ∃ r : Fin n, w r.castSucc = pv x y m e j ∧ w r.succ = pv x y m e (j + 1) := fun e j hj => by
    obtain ⟨i, hi, h1, h2⟩ := occ_iff.1 (hw.occ e trivial j hj)
    exact ⟨⟨i, by omega⟩, h1, h2⟩
  -- the letters
  let A : Set (Letter G) := Set.range Sum.inr
  have hin : ∀ e j, j < m e → pv x y m e j ∈ A ∨ pv x y m e (j + 1) ∈ A := fun e j hj => by
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · exact Or.inr (by rw [pv_mid (Nat.succ_pos _) (hm _)]; exact ⟨_, rfl⟩)
    · exact Or.inl (by rw [pv_mid h0 hj]; exact ⟨_, rfl⟩)
  have hU : UProp I (3 / 2) := by
    refine word_uprop A (fun r => ?_) fun a b d hab hbd ha h => ?_
    · obtain ⟨e, j, hj, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hstep r
      · rw [h1, h2]; exact hin e j hj
      · rw [h1, h2]; exact (hin e j hj).symm
    · obtain ⟨⟨e, j⟩, hej⟩ := ha
      exact hw.count e j a b d hab hbd (by omega) ⟨hej.symm, h.1.trans hej.symm, h.2.trans hej.symm⟩
  -- the vertex of a letter
  let K : Letter G → V(I.atomicGraph) := fun u => if h : ∃ i, w i = u then cv I h.choose else cv I (0 : Fin (n + 1))
  have hK : ∀ i, K (w i) = cv I i := fun i => by
    have h : ∃ i', w i' = w i := ⟨i, rfl⟩
    simp only [K, h, dite_true]
    exact Subtype.ext (word_comp.2 h.choose_spec)
  have hKinj : ∀ i j, K (w i) = K (w j) → w i = w j := fun i j h => by
    rw [hK, hK] at h; exact word_comp.1 (congrArg Subtype.val h)
  have hinl : ∀ z, ∃ i, w i = .inl z := fun z => by
    obtain ⟨i, hi, h⟩ := List.mem_iff_getElem.1 (hall z); exact ⟨⟨i, by omega⟩, h⟩
  have hpvo : ∀ e j, j ≤ m e → ∃ i, w i = pv x y m e j := fun e j hj => by
    rcases hj.eq_or_lt with rfl | hj
    · rw [pv_last (hpos e)]; exact hinl _
    · obtain ⟨r, h, -⟩ := hoccur e j hj; exact ⟨_, h⟩
  have hKi : ∀ {u u'}, (∃ i, w i = u) → (∃ i, w i = u') → K u = K u' → u = u' := by
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩ h; exact hKinj i j h
  have hpvinj : ∀ e i j, i ≤ m e → j ≤ m e → pv x y m e i = pv x y m e j → i = j := by
    intro e i j hi hj h
    have h1 := hne e
    have h2 := hpos e
    unfold pv at h
    split_ifs at h with h3 h4 h5 h6 h7 h8 h9
    all_goals first | omega | (simp at h; done) | (exact absurd (Sum.inl_injective h) h1) | (exact absurd (Sum.inl_injective h).symm h1) | (exact congrArg Prod.snd (Sum.inr_injective h))
  have hlink : ∀ e j, j < m e → (hs I).IsLink s(K (pv x y m e j), K (pv x y m e (j + 1))) (K (pv x y m e j)) (K (pv x y m e (j + 1))) := fun e j hj => by
    obtain ⟨r, h1, h2⟩ := hoccur e j hj
    rw [← h1, ← h2, hK, hK]
    refine link_hs (I := I) (r := r) fun h => ?_
    have h3 : w r.castSucc = w r.succ := word_comp.1 (congrArg Subtype.val h)
    rw [h1, h2] at h3
    have := hpvinj e j (j + 1) hj.le hj h3
    omega
  have hcase : ∀ i, ∃ e j, j ≤ m e ∧ w i = pv x y m e j := fun i => by
    have hcase' : (∃ r : Fin n, i = r.castSucc) ∨ ∃ r : Fin n, i = r.succ := by
      rcases Nat.lt_or_ge i.1 n with h | h
      · exact Or.inl ⟨⟨i, h⟩, rfl⟩
      · exact Or.inr ⟨⟨n - 1, by omega⟩, Fin.ext (by have := i.2; simp; omega)⟩
    rcases hcase' with ⟨r, rfl⟩ | ⟨r, rfl⟩ <;> obtain ⟨e, j, hj, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hstep r
    · exact ⟨e, j, hj.le, h1⟩
    · exact ⟨e, j + 1, hj, h1⟩
    · exact ⟨e, j + 1, hj, h2⟩
    · exact ⟨e, j, hj.le, h2⟩
  refine ⟨I, mk_unit, mk_atomic, mk_atoms, hU, ⟨fun z => K (.inl z), m, x, y, fun e j => K (pv x y m e j),
    fun e j => s(K (pv x y m e j), K (pv x y m e (j + 1))), ?_, fun z => trivial, hl, hpos, fun e => by rw [pv_zero], fun e => by rw [pv_last (hpos e)],
    fun e j => hlink e j j.2, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · exact fun a b h => Sum.inl_injective (hKi (hinl a) (hinl b) h)
  · intro e j h0 hj z h
    have := hKi (hpvo e j hj.le) (hinl z) h
    rw [pv_mid h0 hj] at this; exact absurd this (by simp)
  · intro e f i j hi hi' hj hj' h
    have := hKi (hpvo e i hi'.le) (hpvo f j hj'.le) h
    rw [pv_mid hi hi', pv_mid hj hj'] at this
    exact Prod.ext_iff.1 (Sum.inr_injective this)
  · intro e f i j h
    have h1 : (pv x y m e i = pv x y m f j ∧ pv x y m e (i + 1) = pv x y m f (j + 1)) ∨
        (pv x y m e i = pv x y m f (j + 1) ∧ pv x y m e (i + 1) = pv x y m f j) := by
      rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨hKi (hpvo _ _ i.2.le) (hpvo _ _ j.2.le) h1, hKi (hpvo _ _ i.2) (hpvo _ _ j.2) h2⟩
      · exact Or.inr ⟨hKi (hpvo _ _ i.2.le) (hpvo _ _ j.2) h1, hKi (hpvo _ _ i.2) (hpvo _ _ j.2.le) h2⟩
    have hA : ∀ f i, (∀ q, pv x y m f i = .inr q → q.1 = f) := fun f i q hq => by
      unfold pv at hq
      split_ifs at hq
      exact (congrArg Prod.fst (Sum.inr_injective hq)).symm
    obtain rfl : e = f := by
      rcases hin e i i.2 with ⟨q, hq⟩ | ⟨q, hq⟩ <;> have h2 := hA _ _ q hq.symm
      · rcases h1 with ⟨h3, -⟩ | ⟨h3, -⟩ <;> rw [h3] at hq <;> exact h2.symm.trans (hA _ _ q hq.symm)
      · rcases h1 with ⟨-, h3⟩ | ⟨-, h3⟩ <;> rw [h3] at hq <;> exact h2.symm.trans (hA _ _ q hq.symm)
    rcases h1 with ⟨h3, -⟩ | ⟨h3, h4⟩
    · rw [Fin.ext (hpvinj e i j i.2.le j.2.le h3)]
    · have := hpvinj e i (j + 1) i.2.le j.2 h3
      have := hpvinj e (i + 1) j i.2 j.2.le h4
      omega
  · intro u _
    obtain ⟨i, rfl⟩ := cv_surj u
    rw [← hK i]
    obtain ⟨e, j, hj, h⟩ := hcase i
    rw [h]
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · exact Or.inl ⟨x e, by rw [pv_zero]⟩
    · rcases hj.eq_or_lt with rfl | hj
      · exact Or.inl ⟨y e, by rw [pv_last (hpos e)]⟩
      · exact Or.inr ⟨e, j, h0, hj, rfl⟩
  · intro a ha
    obtain ⟨p, q, hpq⟩ := Graph.exists_isLink_of_mem_edgeSet ha
    obtain ⟨rfl, -, r, hr⟩ : a = s(p, q) ∧ p ≠ q ∧ ∃ r : Fin n, (p = cv I r.castSucc ∧ q = cv I r.succ) ∨ (p = cv I r.succ ∧ q = cv I r.castSucc) :=
      hs_link hpq
    have h1 : s(p, q) = s(K (w r.castSucc), K (w r.succ)) := by
      rw [hK r.castSucc, hK r.succ]
      rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Sym2.eq_swap
    obtain ⟨e, j, hj, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ := hstep r
    · exact ⟨e, ⟨j, hj⟩, by rw [h1, h2, h3]⟩
    · exact ⟨e, ⟨j, hj⟩, by rw [h1, h2, h3]; exact Sym2.eq_swap⟩

end SpanningTreesIsometricSubgraphsNetwork
