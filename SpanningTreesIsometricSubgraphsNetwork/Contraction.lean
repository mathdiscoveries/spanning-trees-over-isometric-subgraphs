/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import SpanningTreesIsometricSubgraphsNetwork.ThreeConnected

/-!
# The classes are not closed under contraction

Proof of Proposition 5.9 with other graphs than in the text. The vertices are arranged in layers, and all pairs of different
vertices in the same layer or in consecutive layers are adjacent. In the box `box m w` there are `m` layers of `w` vertices.
Deleting a path through all layers leaves at most `w - 1` vertices per layer, which gives upper bounds for the level
(`classU_layered`). By `three_conn` the box with `w = c + 2` and `m ≥ 2 · 3^c` is not in `𝒱_c` (`box_not_mem`). Let `k ≥ 1`.
The graph that leaves the classes is a box with `8 · 3^(k-1)` layers of `w = k + 1` vertices between two single vertices `s` and
`t` that are joined by an edge. It is in `𝒰_k`. After contraction of the edge `s t` the layers form a cycle, any two vertices
are joined by a path that stays away from many consecutive layers, and the graph is not in `𝒱_k`. As `𝒰_k ⊆ 𝒱_k`, one graph
serves both kinds of classes.
-/

@[expose] public section

open scoped Graph

noncomputable section

namespace SpanningTreesIsometricSubgraphsNetwork

variable {α β : Type} {G : Graph α β}

/-- Layers `i` and `j` are equal or consecutive in the cyclic order of `0, …, n`. -/
def Nr (n i j : ℕ) : Prop := i = j ∨ j = i + 1 ∨ i = j + 1 ∨ (i = 0 ∧ j = n) ∨ (j = 0 ∧ i = n)

theorem Nr.symm {n i j : ℕ} (h : Nr n i j) : Nr n j i := by unfold Nr at *; omega

/-- The layered graph on the set `A` of vertices. The first coordinate is the layer. -/
def lad (n : ℕ) (A : Set (ℕ × ℕ)) : Graph (ℕ × ℕ) (Sym2 (ℕ × ℕ)) :=
  (Graph.ofSimpleGraph (SimpleGraph.fromRel fun x y => Nr n x.1 y.1)).induce A

theorem lad_link {n : ℕ} {A : Set (ℕ × ℕ)} {e : Sym2 (ℕ × ℕ)} {x y : ℕ × ℕ} :
    (lad n A).IsLink e x y ↔ (e = s(x, y) ∧ x ≠ y ∧ Nr n x.1 y.1) ∧ x ∈ A ∧ y ∈ A := by
  refine and_congr_left fun _ => and_congr_right fun he => ?_
  subst he
  rw [SimpleGraph.mem_edgeSet, SimpleGraph.fromRel_adj]
  exact and_congr_right fun _ => ⟨fun h => h.elim id Nr.symm, Or.inl⟩

theorem lad_of {n : ℕ} {A : Set (ℕ × ℕ)} {x y : ℕ × ℕ} (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) (h : Nr n x.1 y.1) :
    (lad n A).IsLink s(x, y) x y := lad_link.2 ⟨⟨rfl, hxy, h⟩, hx, hy⟩

theorem lad_simple (n : ℕ) (A : Set (ℕ × ℕ)) : (lad n A).Simple where
  not_isLoopAt _ _ h := (lad_link.1 h).1.2.1 rfl
  eq_of_isLink _ _ _ _ h h' := (lad_link.1 h).1.1.trans (lad_link.1 h').1.1.symm

theorem lad_finite {n : ℕ} {A : Set (ℕ × ℕ)} (hA : A.Finite) : IsFiniteLoopless (lad n A) := by
  refine ⟨hA, ?_, (lad_simple n A).toLoopless⟩
  refine ((hA.prod hA).image fun q : (ℕ × ℕ) × (ℕ × ℕ) => s(q.1, q.2)).subset fun e he => ?_
  obtain ⟨x, y, hl⟩ := Graph.exists_isLink_of_mem_edgeSet he
  have h := lad_link.1 hl
  exact ⟨(x, y), ⟨h.2.1, h.2.2⟩, h.1.1.symm⟩

/-- The layers `1, …, m` with `w` vertices each. -/
def box (m w : ℕ) : Set (ℕ × ℕ) := {v | 1 ≤ v.1 ∧ v.1 ≤ m ∧ v.2 < w}

theorem box_finite (m w : ℕ) : (box m w).Finite :=
  ((Set.finite_Iic m).prod (Set.finite_Iio w)).subset fun _ hv => ⟨hv.2.1, hv.2.2⟩

/-- A box is a minor of a graph that contains sufficiently many vertices of consecutive layers. -/
theorem box_minor {n m lo w : ℕ} {A D : Set (ℕ × ℕ)} {g : ℕ → ℕ → ℕ} (hg : ∀ i, Function.Injective (g i))
    (h : ∀ i a, 1 ≤ i → i ≤ m → a < w → (lo + i, g i a) ∈ A ∧ (lo + i, g i a) ∉ D) (hm : 1 ≤ m) :
    Mnr 1 (lad 0 (box m w)) ((lad n A).deleteVerts D) := by
  have _ := hm
  refine mnr_one (lad_simple _ _) (ψ := fun v => (lo + v.1, g v.1 v.2)) (fun v hv => ?_) (fun v hv v' hv' heq => ?_) fun e x y hl => ?_
  · exact mem_deleteVerts.2 (h v.1 v.2 hv.1 hv.2.1 hv.2.2)
  · simp only [Prod.mk.injEq] at heq
    have h1 : v.1 = v'.1 := by omega
    have h2 := heq.2
    rw [h1] at h2
    exact Prod.ext h1 (hg _ h2)
  · obtain ⟨⟨-, hxy, hn⟩, hx, hy⟩ := lad_link.1 hl
    have h1 := h x.1 x.2 hx.1 hx.2.1 hx.2.2
    have h2 := h y.1 y.2 hy.1 hy.2.1 hy.2.2
    refine ⟨_, deleteVerts_link.2 ⟨lad_of h1.1 h2.1 (fun heq => hxy ?_) ?_, h1.2, h2.2⟩⟩
    · simp only [Prod.mk.injEq] at heq
      have h3 : x.1 = y.1 := by omega
      have h4 := heq.2
      rw [h3] at h4
      exact Prod.ext h3 (hg _ h4)
    · have h3 := hx.1
      have h4 := hy.1
      unfold Nr at hn ⊢
      dsimp only
      omega

theorem Reach.chain {f : ℕ → α} {i j : ℕ} (hij : i ≤ j) (hi : f i ∈ V(G)) (h : ∀ l, i ≤ l → l < j → Reach G (f l) (f (l + 1))) :
    Reach G (f i) (f j) := by
  induction j, hij using Nat.le_induction with
  | base => exact .refl hi
  | succ j hij ih => exact (ih fun l h1 h2 => h l h1 (by omega)).trans (h j hij (by omega))

/-- A layered graph is connected if at most one of its layers is empty. -/
theorem lad_conn {n d : ℕ} {A D : Set (ℕ × ℕ)} (hn : 1 ≤ n) (hA : ∀ v ∈ A, v.1 ≤ n) (hd : ∀ i ≤ n, i ≠ d → ∃ a, (i, a) ∈ A ∧ (i, a) ∉ D) :
    IsConn ((lad n A).deleteVerts D) := by
  choose! r hr using hd
  have hstep : ∀ i j, i ≤ n → j ≤ n → i ≠ d → j ≠ d → Nr n i j → Reach ((lad n A).deleteVerts D) (i, r i) (j, r j) := by
    intro i j hi hj hid hjd h
    by_cases hij : i = j
    · subst hij; exact .refl (mem_deleteVerts.2 (hr i hi hid))
    · exact .of_link (deleteVerts_link.2 ⟨lad_of (hr i hi hid).1 (hr j hj hjd).1 (fun h => hij (congrArg Prod.fst h)) h, (hr i hi hid).2, (hr j hj hjd).2⟩)
  have hup : ∀ i j, i ≤ j → j ≤ n → (d < i ∨ j < d) → Reach ((lad n A).deleteVerts D) (i, r i) (j, r j) := fun i j hij hj hd' =>
    Reach.chain (f := fun l => (l, r l)) hij (mem_deleteVerts.2 (hr i (by omega) (by omega))) fun l h1 h2 =>
      hstep l (l + 1) (by omega) (by omega) (by omega) (by omega) (by unfold Nr; omega)
  have hall : ∀ i j, i ≤ j → j ≤ n → i ≠ d → j ≠ d → Reach ((lad n A).deleteVerts D) (i, r i) (j, r j) := by
    intro i j hij hj hid hjd
    by_cases h : d < i ∨ j < d
    · exact hup i j hij hj h
    · have h1 := hup 0 i (Nat.zero_le i) (by omega) (by omega)
      have h2 := hstep 0 n (by omega) le_rfl (by omega) (by omega) (by unfold Nr; omega)
      have h3 := hup j n hj le_rfl (by omega)
      exact h1.symm.trans (h2.trans h3.symm)
  have hall' : ∀ i j, i ≤ n → j ≤ n → i ≠ d → j ≠ d → Reach ((lad n A).deleteVerts D) (i, r i) (j, r j) := fun i j hi hj hid hjd => by
    rcases le_total i j with h | h
    · exact hall i j h hj hid hjd
    · exact (hall j i h hi hjd hid).symm
  -- every vertex is joined to a chosen vertex
  have hv : ∀ v ∈ V((lad n A).deleteVerts D), ∃ i ≤ n, i ≠ d ∧ Reach ((lad n A).deleteVerts D) v (i, r i) := by
    intro v hv
    obtain ⟨hv, hv'⟩ := mem_deleteVerts.1 hv
    have hvn := hA v hv
    obtain ⟨i, hi, hid, hvi⟩ : ∃ i ≤ n, i ≠ d ∧ Nr n v.1 i := by
      by_cases h : v.1 = d
      · by_cases h0 : v.1 = 0
        · exact ⟨1, hn, by omega, by unfold Nr; omega⟩
        · exact ⟨v.1 - 1, by omega, by omega, by unfold Nr; omega⟩
      · exact ⟨v.1, hvn, h, Or.inl rfl⟩
    refine ⟨i, hi, hid, ?_⟩
    by_cases heq : v = (i, r i)
    · exact heq ▸ .refl (mem_deleteVerts.2 ⟨hv, hv'⟩)
    · exact .of_link (deleteVerts_link.2 ⟨lad_of hv (hr i hi hid).1 heq hvi, hv', (hr i hi hid).2⟩)
  obtain ⟨i, hi, hid⟩ : ∃ i ≤ n, i ≠ d := by
    by_cases h : d = 0
    · exact ⟨1, hn, by omega⟩
    · exact ⟨0, by omega, fun h' => h h'.symm⟩
  refine isConn_of_center (i, r i) (mem_deleteVerts.2 (hr i hi hid)) fun v hv' => ?_
  obtain ⟨j, hj, hjd, h⟩ := hv v hv'
  exact h.trans (hall' j i hj hi hjd hid)

theorem two_avoid (a c : ℕ) : ∃ x < 3, x ≠ a ∧ x ≠ c := by
  by_cases h0 : 0 ≠ a ∧ 0 ≠ c
  · exact ⟨0, by omega, h0⟩
  by_cases h1 : 1 ≠ a ∧ 1 ≠ c
  · exact ⟨1, by omega, h1⟩
  · exact ⟨2, by omega, by omega, by omega⟩

/-- A box is connected if no layer is deleted completely. -/
theorem box_conn {m w : ℕ} {D : Set (ℕ × ℕ)} (hm : 1 ≤ m) (h : ∀ i, 1 ≤ i → i ≤ m → ∃ a < w, (i, a) ∉ D) :
    IsConn ((lad 0 (box m w)).deleteVerts D) := by
  choose! r hr using h
  have hmem : ∀ i, 1 ≤ i → i ≤ m → (i, r i) ∈ box m w := fun i h1 h2 => ⟨h1, h2, (hr i h1 h2).1⟩
  refine isConn_of_center (1, r 1) (mem_deleteVerts.2 ⟨hmem 1 le_rfl hm, (hr 1 le_rfl hm).2⟩) fun v hv => ?_
  obtain ⟨hv, hv'⟩ := mem_deleteVerts.1 hv
  have h1 : Reach ((lad 0 (box m w)).deleteVerts D) (1, r 1) (v.1, r v.1) :=
    Reach.chain (f := fun l => (l, r l)) hv.1 (mem_deleteVerts.2 ⟨hmem 1 le_rfl hm, (hr 1 le_rfl hm).2⟩) fun l h1 h2 =>
      .of_link (deleteVerts_link.2 ⟨lad_of (hmem l h1 (h2.le.trans hv.2.1)) (hmem (l + 1) (by omega) (Nat.succ_le_of_lt h2 |>.trans hv.2.1))
        (fun h => by simpa using congrArg Prod.fst h) (Or.inr (Or.inl rfl)), (hr l h1 (h2.le.trans hv.2.1)).2,
        (hr (l + 1) (by omega) (Nat.succ_le_of_lt h2 |>.trans hv.2.1)).2⟩)
  refine Reach.trans ?_ h1.symm
  by_cases heq : v = (v.1, r v.1)
  · exact heq ▸ .refl (mem_deleteVerts.2 ⟨hv, hv'⟩)
  · exact .of_link (deleteVerts_link.2 ⟨lad_of hv (hmem v.1 hv.1 hv.2.1) heq (Or.inl rfl), hv', (hr v.1 hv.1 hv.2.1).2⟩)

/-- Two vertices in layers with a distance of at least two are joined by a path with one vertex in each layer between them. -/
theorem reach_between {n : ℕ} {A : Set (ℕ × ℕ)} {x y : ℕ × ℕ} (hx : x ∈ A) (hy : y ∈ A) (hxy : x.1 + 2 ≤ y.1)
    (hA : ∀ l, x.1 < l → l < y.1 → (l, 0) ∈ A) (hn : x.1 ≠ 0 ∨ y.1 ≠ n) :
    Reach (((lad n A).deleteEdges {f | (lad n A).IsLink f x y}).induce ({x, y} ∪ {v | x.1 < v.1 ∧ v.1 < y.1 ∧ v.2 = 0})) x y := by
  classical
  let f : ℕ → ℕ × ℕ := fun l => if l = x.1 then x else if l = y.1 then y else (l, 0)
  have hf1 : ∀ l, (f l).1 = l := fun l => by
    simp only [f]; split_ifs with h h'
    exacts [h.symm, h'.symm, rfl]
  have hfA : ∀ l, x.1 ≤ l → l ≤ y.1 → f l ∈ A ∧ f l ∈ ({x, y} ∪ {v | x.1 < v.1 ∧ v.1 < y.1 ∧ v.2 = 0} : Set (ℕ × ℕ)) := fun l h1 h2 => by
    simp only [f]; split_ifs with h h'
    · exact ⟨hx, Or.inl (Or.inl rfl)⟩
    · exact ⟨hy, Or.inl (Or.inr rfl)⟩
    · exact ⟨hA l (by omega) (by omega), Or.inr ⟨by omega, by omega, rfl⟩⟩
  have hfx : f x.1 = x := by simp [f]
  have hfy : f y.1 = y := by
    simp only [f, ite_true]; rw [ite_eq_right (by omega)]
  have h := Reach.chain (G := ((lad n A).deleteEdges {f | (lad n A).IsLink f x y}).induce ({x, y} ∪ {v | x.1 < v.1 ∧ v.1 < y.1 ∧ v.2 = 0}))
    (f := f) (i := x.1) (j := y.1) (by omega) (hfA x.1 le_rfl (by omega)).2 fun l h1 h2 => by
      refine .of_link (e := s(f l, f (l + 1))) ⟨?_, (hfA l h1 h2.le).2, (hfA (l + 1) (by omega) h2).2⟩
      rw [Graph.deleteEdges_isLink]
      refine ⟨lad_of (hfA l h1 h2.le).1 (hfA (l + 1) (by omega) h2).1 (fun h => ?_) ?_, fun h => ?_⟩
      · have := congrArg Prod.fst h; rw [hf1, hf1] at this; omega
      · rw [hf1, hf1]; exact Or.inr (Or.inl rfl)
      · have h3 := (lad_link.1 h).1.1
        have h4 := (lad_link.1 h).1.2.2
        unfold Nr at h4
        omega
  rwa [hfx, hfy] at h

/-- The deletion of a path in a set `S` of vertices. -/
theorem path_in_set {k : ℕ} {Z : Graph (ℕ × ℕ) (Sym2 (ℕ × ℕ))} {F : Set (Sym2 (ℕ × ℕ))} {x y : ℕ × ℕ} (hx : x ∈ V(Z))
    (h : ∀ p, IsPath (Z.deleteEdges F) x p y → cls true k (Z.deleteVerts {v | v ∈ walkSupport x p})) {S : Set (ℕ × ℕ)}
    (hr : Reach ((Z.deleteEdges F).induce S) x y) : ∃ P ⊆ S, cls true k (Z.deleteVerts P) := by
  obtain ⟨p, hp, hpS⟩ := path_in (N := Z.deleteEdges F) hx hr
  exact ⟨_, hpS, h p hp⟩

theorem reach_two {α β : Type} {Z : Graph α β} {x y u : α} {e f : β} (h1 : Z.IsLink e x u) (h2 : Z.IsLink f u y)
    (hux : u ≠ x) (huy : u ≠ y) : Reach ((Z.deleteEdges {f | Z.IsLink f x y}).induce {x, u, y}) x y := by
  refine Reach.trans (y := u) (.of_link (e := e) ⟨?_, by simp, by simp⟩) (.of_link (e := f) ⟨?_, by simp, by simp⟩)
  · rw [Graph.deleteEdges_isLink]
    exact ⟨h1, fun h => by
      rcases h1.eq_and_eq_or_eq_and_eq h with h | h
      · exact huy h.2
      · exact hux h.2⟩
  · rw [Graph.deleteEdges_isLink]
    exact ⟨h2, fun h => by
      rcases h2.eq_and_eq_or_eq_and_eq h with h | h
      · exact hux h.1
      · exact huy h.1⟩

theorem links_comm {α β : Type} {Z : Graph α β} {x y : α} : {f | Z.IsLink f x y} = {f | Z.IsLink f y x} :=
  Set.ext fun _ => ⟨fun h => h.symm, fun h => h.symm⟩

theorem skip_inj (c : ℕ) : Function.Injective fun a => if a < c then a else a + 1 := fun a b h => by
  dsimp only at h; split_ifs at h <;> omega

/-- Replacement of Lemma 5.7(iii). -/
theorem box_not_mem : ∀ (c m : ℕ), 2 * 3 ^ c ≤ m → ¬ cls true c (lad 0 (box m (c + 2)))
  | 0, m, hm, h => by
    have hK : Mnr 1 (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))) (lad 0 (box m 2)) := by
      refine mnr_one (ofSimpleGraph_simple _) (ψ := fun i => ((i : ℕ) / 2 + 1, (i : ℕ) % 2)) (fun i _ => ?_) (fun i _ j _ hij => ?_)
        fun e i j hl => ?_
      · have := i.2; exact ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
      · simp only [Prod.mk.injEq] at hij; exact Fin.ext (by omega)
      · have hij : i ≠ j := by rintro rfl; exact (ofSimpleGraph_simple _).toLoopless.not_isLoopAt e i hl
        have hij' : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
        have h1 := i.2
        have h2 := j.2
        refine ⟨_, lad_of ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
          ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩ (fun h => ?_) (by unfold Nr; dsimp only; omega)⟩
        simp only [Prod.mk.injEq] at h; omega
    exact (classV_zero_iff.1 h).2 hK.isMinor
  | c + 1, m, hm, h => by
    have hp : 1 ≤ 3 ^ c := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_succ] at hm
    have ih := box_not_mem c (2 * 3 ^ c) le_rfl
    have hD : ∀ a b : ℕ × ℕ, ∀ i, 1 ≤ i → i ≤ m → ∃ e < c + 1 + 2, (i, e) ∉ ({a, b} : Set (ℕ × ℕ)) := fun a b i _ _ => by
      obtain ⟨e, he, h1, h2⟩ := two_avoid a.2 b.2
      refine ⟨e, by omega, ?_⟩
      rintro (h | h)
      · exact h1 (congrArg Prod.snd h)
      · exact h2 (congrArg Prod.snd h)
    have hcon : IsConn (lad 0 (box m (c + 1 + 2))) := by
      have := box_conn (m := m) (w := c + 1 + 2) (D := ∅) (by omega) fun i _ _ => ⟨0, by omega, id⟩
      refine this.mono Graph.deleteVerts_le fun v hv => mem_deleteVerts.2 ⟨hv, id⟩
    have hE : E(lad 0 (box m (c + 1 + 2))).Nonempty := ⟨_, (lad_of (n := 0) (A := box m (c + 1 + 2)) (x := (1, 0)) (y := (1, 1))
      ⟨le_rfl, by dsimp only; omega, by dsimp only; omega⟩ ⟨le_rfl, by dsimp only; omega, by dsimp only; omega⟩ (by simp) (Or.inl rfl)).edge_mem⟩
    rcases three_conn (lad_finite (box_finite _ _)) (lad_simple _ _) hcon hE (fun a b => box_conn (by omega) (hD a b)) h with h | ⟨x, hx, y, hy, hxy, h⟩
    · refine ih (cls_mnr_one h ((box_minor (n := 0) (lo := 0) (A := box m (c + 1 + 2)) (D := ∅) (g := fun _ a => a) (fun _ _ _ h => h) (fun i a h1 h2 h3 =>
        ⟨⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩, id⟩) (by omega)).mono Graph.deleteVerts_le))
    · -- a path that meets each of `2 · 3 ^ c` consecutive layers at most once
      obtain ⟨S, lo, hlo, hSr, hS⟩ : ∃ (S : Set (ℕ × ℕ)) (lo : ℕ), lo + 2 * 3 ^ c ≤ m ∧
          Reach (((lad 0 (box m (c + 1 + 2))).deleteEdges {f | (lad 0 (box m (c + 1 + 2))).IsLink f x y}).induce S) x y ∧
          ∀ i, 1 ≤ i → i ≤ 2 * 3 ^ c → ∃ a, ∀ v ∈ S, v.1 = lo + i → v.2 = a := by
        have hx' := hx
        have hy' := hy
        obtain ⟨hx1, hx2, hx3⟩ := hx'
        obtain ⟨hy1, hy2, hy3⟩ := hy'
        by_cases hfar : x.1 + 2 ≤ y.1 ∨ y.1 + 2 ≤ x.1
        · refine ⟨{x, y} ∪ {v | min x.1 y.1 < v.1 ∧ v.1 < max x.1 y.1 ∧ v.2 = 0}, 0, by omega, ?_, fun i _ _ =>
            ⟨if i = x.1 then x.2 else if i = y.1 then y.2 else 0, ?_⟩⟩
          · rcases hfar with hfar | hfar
            · have := reach_between (n := 0) hx hy hfar (fun l h1 h2 => ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩) (by omega)
              rwa [min_eq_left (by omega), max_eq_right (by omega)]
            · have := reach_between (n := 0) hy hx hfar (fun l h1 h2 => ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩) (by omega)
              rw [min_eq_right (by omega), max_eq_left (by omega), Set.pair_comm]
              rw [links_comm]; exact this.symm
          · rintro v ((rfl | hv) | hv) hvi
            · rw [ite_eq_left (by omega)]
            · rw [Set.mem_singleton_iff] at hv; subst hv
              rw [ite_eq_right (by omega), ite_eq_left (by omega)]
            · obtain ⟨h1, h2, h3⟩ := hv
              rw [ite_eq_right (by omega), ite_eq_right (by omega), h3]
        · obtain ⟨e, he, h1, h2⟩ := two_avoid x.2 y.2
          have hux : (x.1, e) ≠ x := fun h => h1 (congrArg Prod.snd h)
          have huy : (x.1, e) ≠ y := fun h => h2 (congrArg Prod.snd h)
          have hu : (x.1, e) ∈ box m (c + 1 + 2) := ⟨hx1, hx2, by dsimp only; omega⟩
          have hr := reach_two (lad_of (n := 0) hx hu hux.symm (Or.inl rfl)) (lad_of hu hy huy (by unfold Nr; dsimp only; omega)) hux huy
          by_cases hb : 2 * 3 ^ c < min x.1 y.1
          · refine ⟨_, 0, by omega, hr, fun i _ _ => ⟨0, ?_⟩⟩
            rintro v (rfl | rfl | rfl) hv <;> omega
          · refine ⟨_, max x.1 y.1, by omega, hr, fun i _ _ => ⟨0, ?_⟩⟩
            rintro v (rfl | rfl | rfl) hv <;> omega
      choose! a ha using hS
      obtain ⟨P, hP, hcls⟩ := path_in_set hx h hSr
      refine ih (cls_mnr_one hcls (box_minor (lo := lo) (g := fun i e => if e < a i then e else e + 1) (fun i => skip_inj _)
        (fun i e h1 h2 h3 => ⟨⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; split_ifs <;> omega⟩, fun hPm => ?_⟩) (by omega)))
      have := ha i h1 h2 _ (hP hPm) rfl
      dsimp only at this
      split_ifs at this <;> omega

/-- Two vertices in layers with a distance of at least two are also joined by a path through the layers outside. -/
theorem reach_around {n : ℕ} {A : Set (ℕ × ℕ)} {x y : ℕ × ℕ} (hx : x ∈ A) (hy : y ∈ A) (hxy : x.1 + 2 ≤ y.1) (hyn : y.1 ≤ n)
    (hA : ∀ l ≤ n, (l, 0) ∈ A) (hn : x.1 ≠ 0 ∨ y.1 ≠ n) :
    Reach (((lad n A).deleteEdges {f | (lad n A).IsLink f x y}).induce ({x, y} ∪ {v | (v.1 < x.1 ∨ y.1 < v.1) ∧ v.2 = 0})) x y := by
  classical
  let f : ℕ → ℕ × ℕ := fun l => if l = x.1 then x else (l, 0)
  let g : ℕ → ℕ × ℕ := fun l => if l = y.1 then y else (l, 0)
  have hf1 : ∀ l, (f l).1 = l := fun l => by
    simp only [f]; split_ifs with h
    exacts [h.symm, rfl]
  have hg1 : ∀ l, (g l).1 = l := fun l => by
    simp only [g]; split_ifs with h
    exacts [h.symm, rfl]
  have hfA : ∀ l, l ≤ x.1 → f l ∈ A ∧ f l ∈ ({x, y} ∪ {v | (v.1 < x.1 ∨ y.1 < v.1) ∧ v.2 = 0} : Set (ℕ × ℕ)) := fun l h1 => by
    simp only [f]; split_ifs with h
    · exact ⟨hx, Or.inl (Or.inl rfl)⟩
    · exact ⟨hA l (by omega), Or.inr ⟨Or.inl (show l < x.1 by omega), rfl⟩⟩
  have hgA : ∀ l, y.1 ≤ l → l ≤ n → g l ∈ A ∧ g l ∈ ({x, y} ∪ {v | (v.1 < x.1 ∨ y.1 < v.1) ∧ v.2 = 0} : Set (ℕ × ℕ)) := fun l h1 h2 => by
    simp only [g]; split_ifs with h
    · exact ⟨hy, Or.inl (Or.inr rfl)⟩
    · exact ⟨hA l h2, Or.inr ⟨Or.inr (show y.1 < l by omega), rfl⟩⟩
  have hstep : ∀ a c : ℕ × ℕ, a ∈ A → c ∈ A → a ∈ ({x, y} ∪ {v | (v.1 < x.1 ∨ y.1 < v.1) ∧ v.2 = 0} : Set (ℕ × ℕ)) →
      c ∈ ({x, y} ∪ {v | (v.1 < x.1 ∨ y.1 < v.1) ∧ v.2 = 0} : Set (ℕ × ℕ)) → a.1 ≠ c.1 → Nr n a.1 c.1 →
      Reach (((lad n A).deleteEdges {f | (lad n A).IsLink f x y}).induce ({x, y} ∪ {v | (v.1 < x.1 ∨ y.1 < v.1) ∧ v.2 = 0})) a c := by
    intro a c ha hc ha' hc' hac hN
    refine .of_link (e := s(a, c)) ⟨?_, ha', hc'⟩
    rw [Graph.deleteEdges_isLink]
    refine ⟨lad_of ha hc (fun h => hac (congrArg Prod.fst h)) hN, fun h => ?_⟩
    have h4 := (lad_link.1 h).1.2.2
    unfold Nr at h4
    omega
  have h1 := Reach.chain (G := ((lad n A).deleteEdges {f | (lad n A).IsLink f x y}).induce ({x, y} ∪ {v | (v.1 < x.1 ∨ y.1 < v.1) ∧ v.2 = 0}))
    (f := f) (i := 0) (j := x.1) (Nat.zero_le _) (hfA 0 (Nat.zero_le _)).2 fun l _ h2 =>
      hstep _ _ (hfA l h2.le).1 (hfA (l + 1) h2).1 (hfA l h2.le).2 (hfA (l + 1) h2).2 (by rw [hf1, hf1]; omega) (by rw [hf1, hf1]; exact Or.inr (Or.inl rfl))
  have h2 := Reach.chain (G := ((lad n A).deleteEdges {f | (lad n A).IsLink f x y}).induce ({x, y} ∪ {v | (v.1 < x.1 ∨ y.1 < v.1) ∧ v.2 = 0}))
    (f := g) (i := y.1) (j := n) hyn (hgA y.1 le_rfl hyn).2 fun l h1 h2 =>
      hstep _ _ (hgA l h1 h2.le).1 (hgA (l + 1) (by omega) h2).1 (hgA l h1 h2.le).2 (hgA (l + 1) (by omega) h2).2
        (by rw [hg1, hg1]; omega) (by rw [hg1, hg1]; exact Or.inr (Or.inl rfl))
  have h3 := hstep _ _ (hfA 0 (Nat.zero_le _)).1 (hgA n hyn le_rfl).1 (hfA 0 (Nat.zero_le _)).2 (hgA n hyn le_rfl).2
    (by rw [hf1, hg1]; omega) (by rw [hf1, hg1]; unfold Nr; omega)
  have hfx : f x.1 = x := by simp [f]
  have hgy : g y.1 = y := by simp [g]
  rw [hfx] at h1
  rw [hgy] at h2
  exact h1.symm.trans (h3.trans h2.symm)

/-- The graph `Γ°` with complete layers: the box together with one vertex that is adjacent to the first and to the last layer. -/
def ring (n w : ℕ) : Set (ℕ × ℕ) := box n w ∪ {(0, 0)}

/-- Any two vertices of the ring are joined by a path, not an edge, that avoids `m₀` consecutive layers. -/
theorem ring_escape {n w m₀ : ℕ} (hw : 2 ≤ w) (hm : 2 ≤ m₀) (hn : 4 * m₀ ≤ n) {x y : ℕ × ℕ} (hx : x ∈ ring n w) (hy : y ∈ ring n w)
    (hxy : x ≠ y) (hle : x.1 ≤ y.1) : ∃ (S : Set (ℕ × ℕ)) (lo : ℕ), lo + m₀ ≤ n ∧
      Reach (((lad n (ring n w)).deleteEdges {f | (lad n (ring n w)).IsLink f x y}).induce S) x y ∧
      ∀ v ∈ S, v.1 ≤ lo ∨ lo + m₀ < v.1 := by
  have hA : ∀ l ≤ n, (l, 0) ∈ ring n w := fun l hl => by
    by_cases h : l = 0
    · exact Or.inr (by rw [h]; rfl)
    · exact Or.inl ⟨by dsimp only; omega, hl, by dsimp only; omega⟩
  have hx1 : x.1 = 0 → x = (0, 0) := fun h => by
    rcases hx with hx | hx
    · have := hx.1; omega
    · exact hx
  have hy1 : y.1 ≠ 0 := fun h => by
    rcases hy with hy | hy
    · have := hy.1; omega
    · exact hxy ((hx1 (by omega)).trans hy.symm)
  have hyb : y.1 ≤ n ∧ y.2 < w := by
    rcases hy with hy | hy
    · exact hy.2
    · exact absurd (congrArg Prod.fst hy) hy1
  -- a neighbour of both vertices in the layer of `y` or in a layer next to it
  by_cases hnear : y.1 ≤ x.1 + 1 ∨ (x.1 = 0 ∧ y.1 = n)
  · obtain ⟨u, hu, hux, huy, h1, h2, h3⟩ : ∃ u ∈ ring n w, u ≠ x ∧ u ≠ y ∧ Nr n x.1 u.1 ∧ Nr n u.1 y.1 ∧
        (u.1 = y.1 ∨ (u.1 = y.1 + 1 ∧ y.1 < n ∧ x.1 = y.1) ∨ (y.1 = n ∧ u.1 + 1 = n ∧ x.1 = n)) := by
      by_cases hxy1 : x.1 = y.1
      · by_cases hyn : y.1 = n
        · exact ⟨(n - 1, 0), hA _ (by omega), fun h => by have := congrArg Prod.fst h; dsimp only at this; omega,
            fun h => by have := congrArg Prod.fst h; dsimp only at this; omega, by unfold Nr; dsimp only; omega,
            by unfold Nr; dsimp only; omega, by dsimp only; omega⟩
        · exact ⟨(y.1 + 1, 0), hA _ (by omega), fun h => by have := congrArg Prod.fst h; dsimp only at this; omega,
            fun h => by have := congrArg Prod.fst h; dsimp only at this; omega, by unfold Nr; dsimp only; omega,
            by unfold Nr; dsimp only; omega, by dsimp only; omega⟩
      · obtain ⟨e, he, hey⟩ : ∃ e < 2, e ≠ y.2 := by
          by_cases h : y.2 = 0
          · exact ⟨1, by omega, by omega⟩
          · exact ⟨0, by omega, by omega⟩
        exact ⟨(y.1, e), Or.inl ⟨by dsimp only; omega, hyb.1, by dsimp only; omega⟩, fun h => hxy1 (congrArg Prod.fst h).symm,
          fun h => hey (congrArg Prod.snd h), by unfold Nr; dsimp only; omega, Or.inl rfl, Or.inl rfl⟩
    have hr := reach_two (lad_of hx hu hux.symm h1) (lad_of hu hy huy h2) hux huy
    by_cases hb : x.1 = 0 ∨ m₀ + 2 ≤ x.1
    · by_cases hb' : x.1 = 0 ∧ y.1 = 1
      · refine ⟨_, 1, by omega, hr, ?_⟩
        rintro v (rfl | rfl | rfl) <;> omega
      · refine ⟨_, 0, by omega, hr, ?_⟩
        rintro v (rfl | rfl | rfl) <;> omega
    · refine ⟨_, y.1 + 1, by omega, hr, ?_⟩
      rintro v (rfl | rfl | rfl) <;> omega
  · by_cases hb : m₀ + 1 ≤ x.1
    · refine ⟨_, 0, by omega, reach_between hx hy (by omega) (fun l _ _ => hA l (by omega)) (by omega), ?_⟩
      rintro v ((rfl | hv) | hv)
      · omega
      · rw [Set.mem_singleton_iff] at hv; subst hv; omega
      · have := hv.1; omega
    · by_cases hb' : y.1 + m₀ ≤ n
      · refine ⟨_, y.1, by omega, reach_between hx hy (by omega) (fun l _ _ => hA l (by omega)) (by omega), ?_⟩
        rintro v ((rfl | hv) | hv)
        · omega
        · rw [Set.mem_singleton_iff] at hv; subst hv; omega
        · have := hv.2.1; omega
      · refine ⟨_, x.1, by omega, reach_around hx hy (by omega) hyb.1 hA (by omega), ?_⟩
        rintro v ((rfl | hv) | hv)
        · omega
        · rw [Set.mem_singleton_iff] at hv; subst hv; omega
        · have := hv.1; omega

/-- The contracted graph is not in the class. -/
theorem ring_not_mem (c : ℕ) : ¬ cls true (c + 1) (lad (8 * 3 ^ c) (ring (8 * 3 ^ c) (c + 2))) := by
  intro h
  have hp : 1 ≤ 3 ^ c := Nat.one_le_pow _ _ (by norm_num)
  have hnm := box_not_mem c (2 * 3 ^ c) le_rfl
  generalize hn : 8 * 3 ^ c = n at h
  have hA1 : ∀ v ∈ ring n (c + 2), v.1 ≤ n := by
    rintro v (hv | rfl)
    · exact hv.2.1
    · exact Nat.zero_le _
  have hA : ∀ l e, 1 ≤ l → l ≤ n → e < c + 2 → (l, e) ∈ ring n (c + 2) := fun l e h1 h2 h3 => Or.inl ⟨h1, h2, h3⟩
  have h0 : ((0, 0) : ℕ × ℕ) ∈ ring n (c + 2) := Or.inr rfl
  have hfin : (ring n (c + 2)).Finite := (box_finite _ _).union (Set.finite_singleton _)
  have hcon : IsConn (lad n (ring n (c + 2))) := by
    refine (lad_conn (D := ∅) (d := n + 1) (by omega) hA1 fun i hi _ => ⟨0, ?_, id⟩).mono Graph.deleteVerts_le fun v hv => mem_deleteVerts.2 ⟨hv, id⟩
    by_cases h : i = 0
    · exact h ▸ h0
    · exact hA i 0 (by omega) hi (by omega)
  have hE : E(lad n (ring n (c + 2))).Nonempty :=
    ⟨_, (lad_of h0 (hA 1 0 le_rfl (by omega) (by omega)) (by simp) (Or.inr (Or.inl rfl))).edge_mem⟩
  have hone : ∀ (u : ℕ × ℕ) (i : ℕ), ∃ e < 2, (i, e) ≠ u := fun u i => by
    by_cases h : u.2 = 0
    · exact ⟨1, by omega, fun h' => by have := congrArg Prod.snd h'; dsimp only at this; omega⟩
    · exact ⟨0, by omega, fun h' => h (congrArg Prod.snd h').symm⟩
  have h3 : ∀ a b, IsConn ((lad n (ring n (c + 2))).deleteVerts {a, b}) := by
    intro a b
    by_cases ha : a = (0, 0)
    · refine lad_conn (d := 0) (by omega) hA1 fun i hi hi0 => ?_
      obtain ⟨e, he, heb⟩ := hone b i
      refine ⟨e, hA i e (by omega) hi (by omega), ?_⟩
      rintro (h | h)
      · exact hi0 (congrArg Prod.fst (h.trans ha))
      · exact heb h
    by_cases hb : b = (0, 0)
    · refine lad_conn (d := 0) (by omega) hA1 fun i hi hi0 => ?_
      obtain ⟨e, he, hea⟩ := hone a i
      refine ⟨e, hA i e (by omega) hi (by omega), ?_⟩
      rintro (h | h)
      · exact hea h
      · exact hi0 (congrArg Prod.fst (h.trans hb))
    refine lad_conn (d := a.1) (by omega) hA1 fun i hi hia => ?_
    by_cases hi0 : i = 0
    · refine ⟨0, hi0 ▸ h0, ?_⟩
      rintro (h | h)
      · exact ha (h.symm.trans (by rw [hi0]))
      · exact hb (Eq.trans (Set.mem_singleton_iff.1 h).symm (by rw [hi0]))
    · obtain ⟨e, he, heb⟩ := hone b i
      refine ⟨e, hA i e (by omega) hi (by omega), ?_⟩
      rintro (h | h)
      · exact hia (congrArg Prod.fst h)
      · exact heb h
  rcases three_conn (lad_finite hfin) (lad_simple _ _) hcon hE h3 h with h | ⟨x, hx, y, hy, hxy, h⟩
  · exact hnm (cls_mnr_one h ((box_minor (n := n) (lo := 0) (A := ring n (c + 2)) (D := ∅) (g := fun _ a => a) (fun _ _ _ h => h)
      (fun i a h1 h2 h3 => ⟨hA _ _ (by omega) (by omega) h3, id⟩) (by omega)).mono Graph.deleteVerts_le))
  · obtain ⟨S, lo, hlo, hr, hS⟩ : ∃ (S : Set (ℕ × ℕ)) (lo : ℕ), lo + 2 * 3 ^ c ≤ n ∧
        Reach (((lad n (ring n (c + 2))).deleteEdges {f | (lad n (ring n (c + 2))).IsLink f x y}).induce S) x y ∧
        ∀ v ∈ S, v.1 ≤ lo ∨ lo + 2 * 3 ^ c < v.1 := by
      rcases le_total x.1 y.1 with hle | hle
      · exact ring_escape (by omega) (by omega) (by omega) hx hy hxy hle
      · obtain ⟨S, lo, h1, h2, h3⟩ := ring_escape (w := c + 2) (m₀ := 2 * 3 ^ c) (by omega) (by omega) (by omega) hy hx hxy.symm hle
        exact ⟨S, lo, h1, by rw [links_comm]; exact h2.symm, h3⟩
    obtain ⟨P, hP, hcls⟩ := path_in_set hx h hr
    refine hnm (cls_mnr_one hcls (box_minor (lo := lo) (g := fun _ a => a) (fun _ _ _ h => h)
      (fun i a h1 h2 h3 => ⟨hA _ _ (by omega) (by omega) h3, fun hPm => ?_⟩) (by omega)))
    have := hS _ (hP hPm)
    dsimp only at this
    omega

/-- Replacement of the graph `G(n, w)`: the box between two single vertices that are joined by an edge. -/
def loopSet (n w : ℕ) : Set (ℕ × ℕ) := box n w ∪ {(0, 0), (n + 1, 0)}

/-- Replacement of Lemma 5.8(i). -/
theorem loop_mem {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) : cls false k (lad (n + 1) (loopSet n (k + 1))) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hA1 : ∀ v ∈ loopSet n (k + 1 + 1), v.1 ≤ n + 1 := by
    rintro v (hv | rfl | rfl)
    · exact hv.2.1.trans (Nat.le_succ n)
    · exact Nat.zero_le _
    · exact le_rfl
  have hA : ∀ l e, 1 ≤ l → l ≤ n → e < k + 1 + 1 → (l, e) ∈ loopSet n (k + 1 + 1) := fun l e h1 h2 h3 => Or.inl ⟨h1, h2, h3⟩
  have h0 : ((0, 0) : ℕ × ℕ) ∈ loopSet n (k + 1 + 1) := Or.inr (Or.inl rfl)
  have ht : ((n + 1, 0) : ℕ × ℕ) ∈ loopSet n (k + 1 + 1) := Or.inr (Or.inr rfl)
  have hall : ∀ i ≤ n + 1, (i, 0) ∈ loopSet n (k + 1 + 1) := fun i hi => by
    by_cases h : i = 0
    · exact h ▸ h0
    by_cases h' : i = n + 1
    · exact h' ▸ ht
    · exact hA i 0 (by omega) (by omega) (by omega)
  have hfin : (loopSet n (k + 1 + 1)).Finite := (box_finite _ _).union (Set.toFinite _)
  have hG := lad_finite (n := n + 1) hfin
  have hst : (lad (n + 1) (loopSet n (k + 1 + 1))).IsLink s((0, 0), (n + 1, 0)) (0, 0) (n + 1, 0) :=
    lad_of h0 ht (by simp) (by unfold Nr; dsimp only; omega)
  have hcon : IsConn (lad (n + 1) (loopSet n (k + 1 + 1))) :=
    (lad_conn (D := ∅) (d := n + 2) (by omega) hA1 fun i hi _ => ⟨0, hall i hi, id⟩).mono Graph.deleteVerts_le fun v hv => mem_deleteVerts.2 ⟨hv, id⟩
  have hns : IsNonseparable (lad (n + 1) (loopSet n (k + 1 + 1))) := by
    refine ⟨hcon, ⟨_, hst.edge_mem⟩, fun v hv => ?_⟩
    refine lad_conn (d := if v.1 = 0 ∨ v.1 = n + 1 then v.1 else n + 2) (by omega) hA1 fun i hi hid => ?_
    split_ifs at hid with hv'
    · exact ⟨0, hall i hi, fun h => hid (congrArg Prod.fst h)⟩
    · by_cases h1 : v = (i, 0)
      · subst h1
        dsimp only at hv'
        exact ⟨1, hA i 1 (by omega) (by omega) (by omega), fun h => by simpa using congrArg Prod.snd h⟩
      · exact ⟨0, hall i hi, fun h => h1 h.symm⟩
  -- a link that does not join the terminals joins equal or consecutive layers
  have hlay : ∀ e x y, (lad (n + 1) (loopSet n (k + 1 + 1))).IsLink e x y → ¬ (lad (n + 1) (loopSet n (k + 1 + 1))).IsLink e (0, 0) (n + 1, 0) →
      x.1 + 1 ≤ y.1 + 1 + 1 := by
    intro e x y hl hn'
    obtain ⟨⟨he, hxy, hN⟩, hx, hy⟩ := lad_link.1 hl
    by_contra hlt
    unfold Nr at hN
    have h1 : y.1 = 0 ∧ x.1 = n + 1 := by have := hA1 y hy; omega
    have hx' : x = (n + 1, 0) := by
      rcases hx with hx | hx | hx
      · have := hx.2.1; omega
      · have := congrArg Prod.fst hx; dsimp only at this; omega
      · exact hx
    have hy' : y = (0, 0) := by
      rcases hy with hy | hy | hy
      · have := hy.1; omega
      · exact hy
      · have := congrArg Prod.fst hy; dsimp only at this; omega
    exact hn' (hx' ▸ hy' ▸ hl.symm)
  refine one_edge_core (x := (0, 0)) (y := (n + 1, 0)) (F := {f | (lad (n + 1) (loopSet n (k + 1 + 1))).IsLink f (0, 0) (n + 1, 0)})
    hG hns h0 ht (by simp) (fun f hf => hf) ?_ fun p hp => ?_
  · -- without the edge the graph is connected through the layers
    have hlink : ∀ x y, x ∈ loopSet n (k + 1 + 1) → y ∈ loopSet n (k + 1 + 1) → (x.1 = y.1 ∨ y.1 = x.1 + 1) →
        Reach ((lad (n + 1) (loopSet n (k + 1 + 1))).deleteEdges {f | (lad (n + 1) (loopSet n (k + 1 + 1))).IsLink f (0, 0) (n + 1, 0)}) x y := by
      intro x y hx hy h
      by_cases hxy : x = y
      · exact hxy ▸ .refl hx
      · refine .of_link (e := s(x, y)) ?_
        rw [Graph.deleteEdges_isLink]
        refine ⟨lad_of hx hy hxy (by unfold Nr; omega), fun hl => ?_⟩
        have h1 := (lad_link.1 hl).1.1
        rcases Sym2.eq_iff.1 h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> dsimp only at h <;> omega
    refine isConn_of_center (0, 0) h0 fun v hv => ?_
    have h1 := Reach.chain (G := (lad (n + 1) (loopSet n (k + 1 + 1))).deleteEdges {f | (lad (n + 1) (loopSet n (k + 1 + 1))).IsLink f (0, 0) (n + 1, 0)})
      (f := fun l => (l, 0)) (Nat.zero_le v.1) h0 fun l _ h2 => hlink _ _ (hall l (by have := hA1 v hv; omega)) (hall (l + 1) (by have := hA1 v hv; omega)) (Or.inr rfl)
    exact (hlink v (v.1, 0) hv (hall _ (hA1 v hv)) (Or.inl rfl)).trans h1.symm
  · have hle := Graph.deleteEdges_le (G := lad (n + 1) (loopSet n (k + 1 + 1))) (F := {f | (lad (n + 1) (loopSet n (k + 1 + 1))).IsLink f (0, 0) (n + 1, 0)})
    have hs : ((0, 0) : ℕ × ℕ) ∈ walkSupport (0, 0) p := start_mem_walkSupport
    have hdec := dec_layers (L := fun v : ℕ × ℕ => v.1 + 1) (hG.mono hle) fun e x y hl => by
      rw [Graph.deleteEdges_isLink] at hl
      exact hlay e x y hl.1 hl.2
    refine classU_layered k (L := fun v => v.1 + 1) (hG.mono Graph.deleteVerts_le) (fun v _ => Nat.le_add_left 1 _) (fun e x y hl => ?_) fun j => ?_
    · obtain ⟨hl, h1, h2⟩ := deleteVerts_link.1 hl
      refine hlay e x y hl fun hl' => ?_
      rcases hl.eq_and_eq_or_eq_and_eq hl' with h | h
      · exact h1 (h.1 ▸ hs)
      · exact h2 (h.2 ▸ hs)
    · refine ncard_drop (A := {v ∈ loopSet n (k + 1 + 1) | v.1 + 1 = j}) (P := {v | v ∈ walkSupport (0, 0) p}) (hfin.subset fun v hv => hv.1) ?_ ?_ ?_ ?_
      · have hsub : {v ∈ loopSet n (k + 1 + 1) | v.1 + 1 = j} ⊆ (fun e => (j - 1, e)) '' (Set.Iio (k + 1 + 1)) := by
          rintro v ⟨hv, hj⟩
          refine ⟨v.2, ?_, Prod.ext (by dsimp only; omega) rfl⟩
          rcases hv with hv | rfl | rfl
          · exact hv.2.2
          · exact Nat.succ_pos _
          · exact Nat.succ_pos _
        refine (Set.ncard_le_ncard hsub ((Set.finite_Iio _).image _)).trans ((Set.ncard_image_le (Set.finite_Iio _)).trans ?_)
        rw [← Finset.coe_Iio, Set.ncard_coe_finset, Nat.card_Iio]
      · rintro ⟨v, hv, hj⟩
        have hvn := hA1 v hv
        by_cases h0' : v.1 = 0
        · exact ⟨(0, 0), hs, h0, show 0 + 1 = j by omega⟩
        · obtain ⟨u, hu, hu1, hu2⟩ := hdec.sep hp.1 (lo := 0) (j := v.1) (hi := n + 1 + 1) (Nat.zero_le _) (by omega)
            ⟨h0, Or.inr rfl⟩ ⟨ht, Or.inl rfl⟩
          have h1 := hu1.2
          have h2 := hu2.2
          exact ⟨u, hu, hu1.1, show u.1 + 1 = j by omega⟩
      · exact fun v hv => ⟨(mem_deleteVerts.1 hv.1).1, hv.2⟩
      · exact fun v hv => (mem_deleteVerts.1 hv.1).2

/-! ### Contraction as a minor -/

theorem mem_contract {x y v : α} : v ∈ V(contractEdge G x y) ↔ ∃ u ∈ V(G), (u ≠ y ∧ u = v) ∨ (u = y ∧ x = v) := by
  classical
  have h : v ∈ V(contractEdge G x y) ↔ ∃ u ∈ V(G), Function.update id y x u = v := Iff.rfl
  rw [h]
  refine exists_congr fun u => and_congr_right fun _ => ?_
  by_cases hu : u = y
  · subst hu; simp
  · rw [Function.update_of_ne hu]; simp [hu]

theorem contract_link {x y a c : α} {f : β} : (contractEdge G x y).IsLink f a c ↔ a ≠ c ∧
    ∃ a' c', G.IsLink f a' c' ∧ ((a' ≠ y ∧ a' = a) ∨ (a' = y ∧ x = a)) ∧ ((c' ≠ y ∧ c' = c) ∨ (c' = y ∧ x = c)) := by
  classical
  have hu : ∀ u v, Function.update id y x u = v ↔ (u ≠ y ∧ u = v) ∨ (u = y ∧ x = v) := fun u v => by
    by_cases hu : u = y
    · subst hu; simp
    · rw [Function.update_of_ne hu]; simp [hu]
  rw [contractEdge, Graph.deleteEdges_isLink]
  constructor
  · rintro ⟨h, hn⟩
    refine ⟨fun hac => hn ⟨a, by subst hac; exact h⟩, ?_⟩
    obtain ⟨a', c', h1, h2, h3⟩ := h
    exact ⟨a', c', h1, (hu _ _).1 h2, (hu _ _).1 h3⟩
  · rintro ⟨hac, a', c', h1, h2, h3⟩
    have h : (G.map (Function.update id y x)).IsLink f a c := ⟨a', c', h1, (hu _ _).2 h2, (hu _ _).2 h3⟩
    refine ⟨h, ?_⟩
    rintro ⟨v, hv⟩
    have hv' : (G.map (Function.update id y x)).IsLink f v v := hv
    rcases h.eq_and_eq_or_eq_and_eq hv' with h | h
    · exact hac (h.1.trans h.2.symm)
    · exact hac (h.1.trans h.2.symm)

theorem contract_minor {x y : α} {e : β} (h : G.IsLink e x y) (hxy : x ≠ y) : IsMinor (contractEdge G x y) G := by
  have hE : ∀ f : E(contractEdge G x y), ∃ a c, (contractEdge G x y).IsLink f a c := fun f => Graph.exists_isLink_of_mem_edgeSet f.2
  refine ⟨⟨fun f v hl => (contract_link.1 (show (contractEdge G x y).IsLink f v v from hl)).1 rfl⟩,
    fun z => {u ∈ V(G) | (u ≠ y ∧ u = z) ∨ (u = y ∧ x = z)}, fun f => f, fun z hz => ⟨fun u hu => hu.1, ?_⟩, fun z _ w _ hzw => ?_,
    Subtype.val_injective, fun f z w hl => ?_⟩
  · by_cases hzx : z = x
    · subst hzx
      refine isConn_of_center z ⟨h.left_mem, Or.inl ⟨hxy, rfl⟩⟩ ?_
      rintro u ⟨hu, ⟨-, rfl⟩ | ⟨rfl, -⟩⟩
      · exact .refl ⟨h.left_mem, Or.inl ⟨hxy, rfl⟩⟩
      · exact .of_link (e := e) ⟨h.symm, ⟨h.right_mem, Or.inr ⟨rfl, rfl⟩⟩, ⟨h.left_mem, Or.inl ⟨hxy, rfl⟩⟩⟩
    · obtain ⟨u, hu, hu'⟩ := mem_contract.1 hz
      refine isConn_of_center u ⟨hu, hu'⟩ ?_
      rintro v ⟨hv, hv'⟩
      have : v = u := by
        rcases hu' with ⟨-, h1⟩ | ⟨-, h1⟩
        · rcases hv' with ⟨-, h2⟩ | ⟨-, h2⟩
          · exact h2.trans h1.symm
          · exact absurd h2.symm hzx
        · exact absurd h1.symm hzx
      exact this ▸ .refl ⟨hv, hv'⟩
  · refine Set.disjoint_left.2 ?_
    rintro u ⟨-, h1⟩ ⟨-, h2⟩
    rcases h1 with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;> rcases h2 with ⟨h2, h2'⟩ | ⟨h2, h2'⟩
    · exact hzw (h1'.symm.trans h2')
    · exact h1 h2
    · exact h2 h1
    · exact hzw (h1'.symm.trans h2')
  · obtain ⟨-, a, c, hl, ha, hc⟩ := contract_link.1 hl
    exact ⟨a, ⟨hl.left_mem, ha⟩, c, ⟨hl.right_mem, hc⟩, hl⟩

/-- After contraction of the edge between the two single vertices the graph contains a copy of the ring as a subgraph. -/
theorem ring_minor {n w : ℕ} (hn : 1 ≤ n) : Mnr 1 (lad n (ring n w)) (contractEdge (lad (n + 1) (loopSet n w)) (0, 0) (n + 1, 0)) := by
  have hin : ∀ v ∈ ring n w, v ∈ loopSet n w ∧ v ≠ (n + 1, 0) := by
    rintro v (hv | hv)
    · refine ⟨Or.inl hv, fun h => ?_⟩
      have := hv.2.1; have := congrArg Prod.fst h; dsimp only at this; omega
    · rw [Set.mem_singleton_iff] at hv; subst hv
      exact ⟨Or.inr (Or.inl rfl), by simp⟩
  have ht : ((n + 1, 0) : ℕ × ℕ) ∈ loopSet n w := Or.inr (Or.inr rfl)
  refine mnr_one (lad_simple _ _) (ψ := id) (fun v hv => mem_contract.2 ⟨v, (hin v hv).1, Or.inl ⟨(hin v hv).2, rfl⟩⟩) (fun _ _ _ _ h => h) ?_
  -- an edge from the last layer to the single vertex comes from the vertex that was contracted
  have hlast : ∀ a c : ℕ × ℕ, a ∈ ring n w → c ∈ ring n w → a.1 = 0 → c.1 = n →
      ∃ f, (contractEdge (lad (n + 1) (loopSet n w)) (0, 0) (n + 1, 0)).IsLink f a c := by
    intro a c ha hc ha0 hcn
    have ha' : a = (0, 0) := by
      rcases ha with ha | ha
      · have := ha.1; omega
      · exact ha
    subst ha'
    refine ⟨s((n + 1, 0), c), contract_link.2 ⟨fun h => ?_, (n + 1, 0), c, lad_of ht (hin c hc).1 (hin c hc).2.symm ?_, Or.inr ⟨rfl, rfl⟩,
      Or.inl ⟨(hin c hc).2, rfl⟩⟩⟩
    · have := congrArg Prod.fst h; dsimp only at this; omega
    · unfold Nr; dsimp only; omega
  intro e a c hl
  obtain ⟨⟨-, hac, hN⟩, ha, hc⟩ := lad_link.1 hl
  by_cases h1 : a.1 = 0 ∧ c.1 = n
  · exact hlast a c ha hc h1.1 h1.2
  by_cases h2 : c.1 = 0 ∧ a.1 = n
  · obtain ⟨f, hf⟩ := hlast c a hc ha h2.1 h2.2
    exact ⟨f, hf.symm⟩
  · refine ⟨s(a, c), contract_link.2 ⟨hac, a, c, lad_of (hin a ha).1 (hin c hc).1 hac ?_, Or.inl ⟨(hin a ha).2, rfl⟩, Or.inl ⟨(hin c hc).2, rfl⟩⟩⟩
    unfold Nr at hN ⊢; omega

/-- Part (II)(a), second sentence. For every `k ≥ 1` there are a graph in `𝒰_k` and an edge whose contraction gives a graph
outside `𝒰_k`, and the same holds for `𝒱_k`. So neither class is minor-closed. -/
theorem classes_not_contraction_closed
    (k : ℕ) (hk : 1 ≤ k) :
    (∃ (α β : Type) (G : Graph α β) (e : β) (x y : α), G.IsLink e x y ∧ classU k G ∧ ¬ classU k (contractEdge G x y)) ∧
    (∃ (α β : Type) (G : Graph α β) (e : β) (x y : α), G.IsLink e x y ∧ classV k G ∧ ¬ classV k (contractEdge G x y)) ∧
    ¬ IsMinorClosed (classU k) ∧ ¬ IsMinorClosed (classV k) := by
  obtain ⟨c, rfl⟩ : ∃ c, k = c + 1 := ⟨k - 1, by omega⟩
  have hp : 1 ≤ 3 ^ c := Nat.one_le_pow _ _ (by norm_num)
  have hU : cls false (c + 1) (lad (8 * 3 ^ c + 1) (loopSet (8 * 3 ^ c) (c + 2))) := loop_mem (by omega) hk
  have hV : cls true (c + 1) (lad (8 * 3 ^ c + 1) (loopSet (8 * 3 ^ c) (c + 2))) := cls_kind hU
  have hnV : ¬ cls true (c + 1) (contractEdge (lad (8 * 3 ^ c + 1) (loopSet (8 * 3 ^ c) (c + 2))) (0, 0) (8 * 3 ^ c + 1, 0)) := fun h =>
    ring_not_mem c (cls_mnr_one h (ring_minor (by omega)))
  have hnU : ¬ cls false (c + 1) (contractEdge (lad (8 * 3 ^ c + 1) (loopSet (8 * 3 ^ c) (c + 2))) (0, 0) (8 * 3 ^ c + 1, 0)) := fun h =>
    hnV (cls_kind h)
  have hl : (lad (8 * 3 ^ c + 1) (loopSet (8 * 3 ^ c) (c + 2))).IsLink s((0, 0), (8 * 3 ^ c + 1, 0)) (0, 0) (8 * 3 ^ c + 1, 0) :=
    lad_of (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (by simp) (by unfold Nr; dsimp only; omega)
  have hm := contract_minor hl (by simp)
  exact ⟨⟨_, _, _, _, _, _, hl, hU, hnU⟩, ⟨_, _, _, _, _, _, hl, hV, hnV⟩, fun h => hnU (h _ _ hU hm), fun h => hnV (h _ _ hV hm)⟩

end SpanningTreesIsometricSubgraphsNetwork
