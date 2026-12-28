/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import SpanningTreesIsometricSubgraphsNetwork.Ladders

/-!
# Simultaneous rounds of path deletion

A simultaneous round chooses in every block of a graph a simple path or nothing and deletes the vertices of all chosen paths from the
graph. Proposition 6.4 (iv) of the written proof says that `r` such rounds leave a `K_4` in the decorated ladder `Z_h` if `3 r ≤ h`
(`rounds_contain_K4`). The example before this proposition compares these rounds with the classes `𝒫_r`: the ladder `Z_3` with a new
vertex of degree one at each of its vertices is not in `𝒫_1` (`leafLadder_not_mem`), but one simultaneous round deletes all of its
vertices (`leafLadder_round`). No compared theorem depends on this file.
-/

@[expose] public section

open scoped Graph

noncomputable section

namespace SpanningTreesIsometricSubgraphsNetwork

variable {α β : Type} {G B B' K : Graph α β}

/-- `G'` is left by one simultaneous round on `G`: `D B` is empty or the vertex set of a simple path of the block `B`, and the vertices
in the sets `D B` of all blocks are deleted from `G`. -/
def IsRound (G G' : Graph α β) : Prop :=
  ∃ D : Graph α β → Set α, (∀ B, IsBlock B G → D B = ∅ ∨ ∃ x p y, IsPath B x p y ∧ D B = {v | v ∈ walkSupport x p}) ∧
    G' = G.deleteVerts {v | ∃ B, IsBlock B G ∧ v ∈ D B}

/-- `G'` is obtained from `G` by `r` simultaneous rounds. Each round uses the blocks of the graph left by the round before. -/
def IsRounds : ℕ → Graph α β → Graph α β → Prop
  | 0, G, G' => G' = G
  | r + 1, G, G' => ∃ G₁, IsRound G G₁ ∧ IsRounds r G₁ G'

/-- Different blocks have no common edge. -/
theorem block_eq_of_link (hG : IsFiniteLoopless G) (hB : IsBlock B G) (hB' : IsBlock B' G) {e : β} {x y : α} (h : B.IsLink e x y)
    (h' : B'.IsLink e x y) : B = B' := by
  induction hn : V(G).ncard using Nat.strong_induction_on generalizing G with
  | _ n ih =>
    by_cases hS : IsNonseparable G
    · rw [hB.eq_self hS, hB'.eq_self hS]
    · obtain ⟨G₁, G₂, c, hs, -⟩ := exists_split hG ⟨e, (hB.le.isLink_mono h).edge_mem⟩ hS
      have hside : ∀ {C H : Graph α β}, IsBlock C G → H ≤ G → C ≤ H → IsBlock C H := fun hC hH hCH =>
        ⟨⟨hCH, hC.nonsep⟩, fun L hL hle => hC.le_of_ge ⟨hL.1.trans hH, hL.2⟩ hle⟩
      have hne : x ≠ y := by
        rintro rfl; exact hG.2.2.not_isLoopAt e x (hB.le.isLink_mono h)
      rcases hs.side hG hB.nonsep hB.le with h1 | h1 <;> rcases hs.side hG hB'.nonsep hB'.le with h2 | h2
      · exact ih _ (hn ▸ hs.lt₁) (hG.mono hs.le₁) (hside hB hs.le₁ h1) (hside hB' hs.le₁ h2) rfl
      · exact absurd ((hs.inter x (h1.isLink_mono h).left_mem (h2.isLink_mono h').left_mem).trans
          (hs.inter y (h1.isLink_mono h).right_mem (h2.isLink_mono h').right_mem).symm) hne
      · exact absurd ((hs.inter x (h2.isLink_mono h').left_mem (h1.isLink_mono h).left_mem).trans
          (hs.inter y (h2.isLink_mono h').right_mem (h1.isLink_mono h).right_mem).symm) hne
      · exact ih _ (hn ▸ hs.lt₂) (hG.mono hs.le₂) (hside hB hs.le₂ h1) (hside hB' hs.le₂ h2) rfl

variable {h : ℕ}

/-- A neighbour of a vertex over a proper descendant of `u` lies over `u`. -/
theorem link_over {u c : List Bool} (huc : u <:+ c) (hc : u.length < c.length) {e : Sym2 LV} {v w : LV}
    (hl : (decoratedLadder h).IsLink e v w) (hv : v ∈ over h c) : w ∈ over h u := by
  obtain ⟨-, -, h1, -, hw⟩ := ladder_link.1 hl
  have h2 : u <:+ v.1 := huc.trans hv.1
  have h3 := hv.1.length_le
  refine ⟨?_, hw⟩
  rcases h1 with h1 | ⟨-, -, b, h1⟩ | ⟨-, -, b, h1⟩
  · exact h1 ▸ h2
  · rw [h1]; exact h2.trans (List.suffix_cons b v.1)
  · rw [h1] at h2 h3
    rcases suffix_cons_iff.1 h2 with h4 | h4
    · rw [h4] at hc; omega
    · exact h4

/-- The induction in the proof of Proposition 6.4 (iv). -/
theorem rounds_over : ∀ (r : ℕ) {G G' : Graph LV (Sym2 LV)} {u : List Bool}, G ≤ decoratedLadder h → u.length + 3 * r ≤ h →
    (decoratedLadder h).induce (over h u) ≤ G → IsRounds r G G' →
      ∃ c : List Bool, c.length ≤ h ∧ (decoratedLadder h).induce (over h c) ≤ G'
  | 0, G, G', u, _, hu, hle, hr => ⟨u, by omega, by rw [show G' = G from hr]; exact hle⟩
  | r + 1, G, G', u, hGZ, hu, hle, hr => by
    obtain ⟨G₁, ⟨D, hD, rfl⟩, hr⟩ := hr
    have hG : IsFiniteLoopless G := (ladder_finite h).mono hGZ
    obtain ⟨B, hB, hle'⟩ := exists_block hG (over_nonsep (by omega)) hle
    obtain ⟨c, hc, huc, hcD⟩ : ∃ c : List Bool, c.length = u.length + 3 ∧ u <:+ c ∧ ∀ v ∈ D B, ¬ c <:+ v.1 := by
      rcases hD B hB with h1 | ⟨x, p, y, hp, h1⟩
      · exact ⟨true :: true :: true :: u, by simp, List.suffix_append [true, true, true] u, fun v hv => by rw [h1] at hv; exact hv.elim⟩
      · obtain ⟨c, hc, huc, hcp⟩ := path_misses (u := u) (h := h) ⟨hp.1.mono (hB.le.trans hGZ), hp.2⟩
        exact ⟨c, hc, huc, fun v hv => hcp v (by rw [h1] at hv; exact hv)⟩
    have hsub : over h c ⊆ over h u := fun v hv => ⟨huc.trans hv.1, hv.2⟩
    have hno : ∀ v ∈ over h c, ¬ ∃ C, IsBlock C G ∧ v ∈ D C := by
      rintro v hv ⟨C, hC, hvC⟩
      have hvV : v ∈ V(C) := by
        rcases hD C hC with h1 | ⟨x, p, y, hp, h1⟩
        · rw [h1] at hvC; exact hvC.elim
        · rw [h1] at hvC; exact hp.1.support_mem hvC
      obtain ⟨e, w, hl⟩ := hC.nonsep.exists_link hvV
      have hlZ := (hC.le.trans hGZ).isLink_mono hl
      have hlB : B.IsLink e v w := hle'.isLink_mono ⟨hlZ, hsub hv, link_over huc (by omega) hlZ hv⟩
      obtain rfl := block_eq_of_link hG hB hC hlB hl
      exact hcD v hvC hv.1
    refine rounds_over r (u := c) (Graph.deleteVerts_le.trans hGZ) (by omega) ⟨fun v hv => ?_, fun e a b hl => ?_⟩ hr
    · exact mem_deleteVerts.2 ⟨hle.vertexSet_mono (hsub hv), hno v hv⟩
    · exact deleteVerts_link.2 ⟨hle.isLink_mono ((induce_mono hsub).isLink_mono hl), hno a hl.2.1, hno b hl.2.2⟩

/-- Proposition 6.4 (iv). -/
theorem rounds_contain_K4 {r : ℕ} {G' : Graph LV (Sym2 LV)} (hr : 3 * r ≤ h) (hG : IsRounds r (decoratedLadder h) G') :
    Mnr 1 (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))) G' := by
  obtain ⟨c, hc, hle⟩ := rounds_over r (u := []) le_rfl (by simpa using hr) (induce_le_of fun v hv => hv.2) hG
  refine Mnr.mono ?_ hle
  refine mnr_one (G := (decoratedLadder h).induce (over h c)) (ofSimpleGraph_simple _) (ψ := fun i => (c, i))
    (fun i _ => ⟨List.suffix_rfl, hc⟩) (fun i _ j _ hij => (Prod.mk.inj hij).2) fun e a b hl => ?_
  have hab : a ≠ b := by rintro rfl; exact (ofSimpleGraph_simple _).toLoopless.not_isLoopAt e a hl
  exact ⟨_, ladder_level hc (fun h => hab (Prod.mk.inj h).2) rfl, ⟨List.suffix_rfl, hc⟩, ⟨List.suffix_rfl, hc⟩⟩

/-! ### The ladder with leaves -/

/-- A nonseparable subgraph that contains a vertex `v` whose only neighbour is `a` has no other vertices than these two. -/
theorem nonsep_leaf (hK : IsNonseparable K) (hle : K ≤ G) {v a : α} (hv : v ∈ V(K)) (hva : v ≠ a)
    (h1 : ∀ e z, G.IsLink e v z → z = a) : ∀ z ∈ V(K), z = v ∨ z = a := by
  intro z hz
  by_contra hcon
  push Not at hcon
  obtain ⟨e, w, hl⟩ := hK.exists_link hv
  obtain rfl := h1 e w (hle.isLink_mono hl)
  obtain ⟨f, w', hl'⟩ := exists_link_of_conn (hK.2.2 w hl.right_mem) (mem_deleteVerts.2 ⟨hv, hva⟩) (mem_deleteVerts.2 ⟨hz, hcon.2⟩) hcon.1.symm
  obtain ⟨h2, -, h3⟩ := deleteVerts_link.1 hl'
  exact h3 (h1 f w' (hle.isLink_mono h2))

/-- The new vertex at the vertex `x` of `Z_3`. Its first component has at least four letters, so it is no vertex of `Z_3`. -/
def leaf (x : LV) : LV := (true :: true :: true :: true :: x.1, x.2)

/-- The ladder `Z_3` with a new vertex of degree one joined to each of its vertices. -/
def leafLadder : Graph LV (Sym2 LV) :=
  (Graph.ofSimpleGraph (SimpleGraph.fromRel fun x y => (x.1.length ≤ 3 ∧ y.1.length ≤ 3 ∧ infiniteLadder.Adj x y) ∨
    (x.1.length ≤ 3 ∧ y = leaf x))).induce {v | v.1.length ≤ 3 ∨ ∃ x : LV, x.1.length ≤ 3 ∧ v = leaf x}

theorem leaf_long (x : LV) : ¬ (leaf x).1.length ≤ 3 := by simp [leaf]

theorem leaf_injective {x y : LV} (h : leaf x = leaf y) : x = y := by
  simp only [leaf, Prod.mk.injEq, List.cons.injEq, true_and] at h
  exact Prod.ext h.1 h.2

theorem leafLadder_link {e : Sym2 LV} {x y : LV} : leafLadder.IsLink e x y ↔ (decoratedLadder 3).IsLink e x y ∨
    (e = s(x, y) ∧ ((x.1.length ≤ 3 ∧ y = leaf x) ∨ (y.1.length ≤ 3 ∧ x = leaf y))) := by
  have h0 : leafLadder.IsLink e x y ↔ (e = s(x, y) ∧ x ≠ y ∧ (((x.1.length ≤ 3 ∧ y.1.length ≤ 3 ∧ infiniteLadder.Adj x y) ∨ (x.1.length ≤ 3 ∧ y = leaf x)) ∨
      ((y.1.length ≤ 3 ∧ x.1.length ≤ 3 ∧ infiniteLadder.Adj y x) ∨ (y.1.length ≤ 3 ∧ x = leaf y)))) ∧
      (x.1.length ≤ 3 ∨ ∃ z : LV, z.1.length ≤ 3 ∧ x = leaf z) ∧ (y.1.length ≤ 3 ∨ ∃ z : LV, z.1.length ≤ 3 ∧ y = leaf z) := by
    rw [leafLadder, induce_link]
    refine and_congr_left fun _ => ?_
    constructor
    · rintro ⟨h1, h2⟩
      subst h1
      exact ⟨rfl, (SimpleGraph.fromRel_adj _ _ _).1 ((SimpleGraph.mem_edgeSet _).1 h2)⟩
    · rintro ⟨rfl, h2⟩
      refine ⟨rfl, (SimpleGraph.mem_edgeSet _).2 ?_⟩
      rw [SimpleGraph.fromRel_adj]; exact h2
  rw [h0, ladder_link]
  constructor
  · rintro ⟨⟨h1, h2, (⟨h3, h4, h5⟩ | h3) | (⟨h3, h4, h5⟩ | h3)⟩, -⟩
    · exact Or.inl ⟨h1, h2, (ladder_adj.1 h5).2, h3, h4⟩
    · exact Or.inr ⟨h1, Or.inl h3⟩
    · exact Or.inl ⟨h1, h2, (ladder_adj.1 h5.symm).2, h4, h3⟩
    · exact Or.inr ⟨h1, Or.inr h3⟩
  · rintro (⟨h1, h2, h3, h4, h5⟩ | ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩)
    · exact ⟨⟨h1, h2, Or.inl (Or.inl ⟨h4, h5, ladder_adj.2 ⟨h2, h3⟩⟩)⟩, Or.inl h4, Or.inl h5⟩
    · exact ⟨⟨h1, fun h => leaf_long x (h3 ▸ h ▸ h2), Or.inl (Or.inr ⟨h2, h3⟩)⟩, Or.inl h2, Or.inr ⟨x, h2, h3⟩⟩
    · exact ⟨⟨h1, fun h => leaf_long y (h3 ▸ h ▸ h2), Or.inr (Or.inr ⟨h2, h3⟩)⟩, Or.inr ⟨y, h2, h3⟩, Or.inl h2⟩

theorem leafLadder_mem {v : LV} : v ∈ V(leafLadder) ↔ v.1.length ≤ 3 ∨ ∃ x : LV, x.1.length ≤ 3 ∧ v = leaf x := Iff.rfl

theorem ladder_le_leafLadder : decoratedLadder 3 ≤ leafLadder :=
  ⟨fun _ hv => Or.inl hv, fun _ _ _ hl => leafLadder_link.2 (Or.inl hl)⟩

/-- A new vertex has degree one. -/
theorem leaf_link {e : Sym2 LV} {x z : LV} (hl : leafLadder.IsLink e (leaf x) z) : z = x := by
  rcases leafLadder_link.1 hl with h1 | ⟨-, ⟨h1, -⟩ | ⟨-, h1⟩⟩
  · exact absurd (ladder_link.1 h1).2.2.2.1 (leaf_long x)
  · exact absurd h1 (leaf_long x)
  · exact (leaf_injective h1).symm

theorem leaf_ne (x : LV) : leaf x ≠ x := fun h => by
  have := congrArg (fun v : LV => v.1.length) h
  simp only [leaf, List.length_cons] at this
  omega

theorem leafLadder_edge {x : LV} (hx : x.1.length ≤ 3) : leafLadder.IsLink s(x, leaf x) x (leaf x) :=
  leafLadder_link.2 (Or.inr ⟨rfl, Or.inl ⟨hx, rfl⟩⟩)

theorem leafLadder_finite : IsFiniteLoopless leafLadder := by
  have hV : V(leafLadder).Finite := by
    refine ((ladder_finite 3).1.union ((ladder_finite 3).1.image leaf)).subset ?_
    rintro v (hv | ⟨x, hx, rfl⟩)
    · exact Or.inl hv
    · exact Or.inr ⟨x, hx, rfl⟩
  refine ⟨hV, (((hV.prod hV).image fun a => s(a.1, a.2)).subset fun e he => ?_), ⟨fun e x hl => ?_⟩⟩
  · obtain ⟨x, y, hl⟩ := Graph.exists_isLink_of_mem_edgeSet he
    refine ⟨(x, y), ⟨hl.left_mem, hl.right_mem⟩, ?_⟩
    rcases leafLadder_link.1 hl with h1 | h1
    · exact (ladder_link.1 h1).1.symm
    · exact h1.1.symm
  · rcases leafLadder_link.1 hl with h1 | ⟨-, ⟨-, h1⟩ | ⟨-, h1⟩⟩
    · exact (ladder_link.1 h1).2.1 rfl
    · exact leaf_ne x h1.symm
    · exact leaf_ne x h1.symm

theorem ladder_nonsep (h : ℕ) : IsNonseparable (decoratedLadder h) := by
  have hall : (decoratedLadder h).induce (over h []) = decoratedLadder h := by
    refine Graph.ext ?_ fun e x y => ⟨fun h => h.1, fun hl => ⟨hl, ⟨List.nil_suffix, hl.left_mem⟩, ⟨List.nil_suffix, hl.right_mem⟩⟩⟩
    ext v; exact ⟨fun h => h.2, fun h => ⟨List.nil_suffix, h⟩⟩
  exact hall ▸ over_nonsep (Nat.zero_le _)

theorem ladder_isBlock : IsBlock (decoratedLadder 3) leafLadder := by
  refine ⟨⟨ladder_le_leafLadder, ladder_nonsep 3⟩, fun K hK hle => ?_⟩
  have hV : ∀ v ∈ V(K), v.1.length ≤ 3 := by
    intro v hv
    rcases hK.1.vertexSet_mono hv with h1 | ⟨x, hx, rfl⟩
    · exact h1
    · have h2 := nonsep_leaf hK.2 hK.1 hv (leaf_ne x) fun e z hl => leaf_link hl
      have h3 : ∀ i : Fin 4, (([], i) : LV) = x := fun i => by
        have h4 : (([], i) : LV) ∈ V(decoratedLadder 3) := Nat.zero_le 3
        exact (h2 _ (hle.vertexSet_mono h4)).resolve_left fun h5 => leaf_long x (h5 ▸ Nat.zero_le 3)
      have := (h3 0).trans (h3 1).symm
      simp at this
  refine ⟨fun v hv => hV v hv, fun e x y hl => ?_⟩
  rcases leafLadder_link.1 (hK.1.isLink_mono hl) with h1 | ⟨-, ⟨-, h1⟩ | ⟨-, h1⟩⟩
  · exact h1
  · exact absurd (h1 ▸ hV y hl.right_mem) (leaf_long x)
  · exact absurd (h1 ▸ hV x hl.left_mem) (leaf_long y)

/-- The example before Proposition 6.4: this graph is not in `𝒫_1`. -/
theorem leafLadder_not_mem : ¬ pathDeletionClass 1 leafLadder := fun h => by
  refine (decorated_ladders 3).2.2.2 1 (by norm_num) ⟨ladder_finite 3, fun B hB => ?_⟩
  rw [hB.eq_self (ladder_nonsep 3)]
  exact h.2 _ ladder_isBlock

theorem leaf_isBlock {x : LV} (hx : x.1.length ≤ 3) : IsBlock (leafLadder.induce {v | v ∈ walkSupport x [(s(x, leaf x), leaf x)]}) leafLadder := by
  have hl := leafLadder_edge hx
  have hp : IsPath leafLadder x [(s(x, leaf x), leaf x)] (leaf x) := ⟨isWalk_single hl, by simp [walkSupport, (leaf_ne x).symm]⟩
  refine ⟨⟨induce_le_of fun v hv => hp.1.support_mem hv, nonsep_of_cycle leafLadder_finite hp hl⟩, fun K hK hle => ?_⟩
  have h1 : ∀ v ∈ V(K), v ∈ walkSupport x [(s(x, leaf x), leaf x)] := fun v hv => by
    have h2 := nonsep_leaf hK.2 hK.1 (hle.vertexSet_mono (show leaf x ∈ walkSupport x [(s(x, leaf x), leaf x)] by simp [walkSupport]))
      (leaf_ne x) (fun e z hl => leaf_link hl) v hv
    simp only [walkSupport, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
    exact h2.symm
  exact ⟨fun v hv => h1 v hv, fun e a b hl => ⟨hK.1.isLink_mono hl, h1 a hl.left_mem, h1 b hl.right_mem⟩⟩

/-- The example before Proposition 6.4: the round that chooses the path of each new edge deletes all vertices. -/
theorem leafLadder_round : ∃ G', IsRound leafLadder G' ∧ V(G') = ∅ := by
  classical
  let P : LV → List (Sym2 LV × LV) := fun x => [(s(x, leaf x), leaf x)]
  let D : Graph LV (Sym2 LV) → Set LV := fun B => {v | ∃ x : LV, x.1.length ≤ 3 ∧ B = leafLadder.induce {v | v ∈ walkSupport x (P x)} ∧ v ∈ walkSupport x (P x)}
  refine ⟨_, ⟨D, fun B hB => ?_, rfl⟩, ?_⟩
  · by_cases hx : ∃ x : LV, x.1.length ≤ 3 ∧ B = leafLadder.induce {v | v ∈ walkSupport x (P x)}
    · obtain ⟨x, hx, rfl⟩ := hx
      have hp : IsPath leafLadder x (P x) (leaf x) := ⟨isWalk_single (leafLadder_edge hx), by simp [P, walkSupport, (leaf_ne x).symm]⟩
      refine Or.inr ⟨x, P x, leaf x, ⟨hp.1.induce fun v hv => hv, hp.2⟩, Set.ext fun v => ⟨?_, fun hv => ⟨x, hx, rfl, hv⟩⟩⟩
      rintro ⟨y, -, h1, h2⟩
      have h3 := congrArg (fun H : Graph LV (Sym2 LV) => V(H)) h1
      exact (Set.ext_iff.1 h3 v).2 h2
    · exact Or.inl (Set.eq_empty_of_forall_notMem fun v ⟨x, h1, h2, _⟩ => hx ⟨x, h1, h2⟩)
  · refine Set.eq_empty_of_forall_notMem fun v hv => ?_
    obtain ⟨h1, h2⟩ := mem_deleteVerts.1 hv
    rcases h1 with h1 | ⟨x, hx, rfl⟩
    · exact h2 ⟨_, leaf_isBlock h1, v, h1, rfl, start_mem_walkSupport⟩
    · exact h2 ⟨_, leaf_isBlock hx, x, hx, rfl, by simp [P, walkSupport]⟩

end SpanningTreesIsometricSubgraphsNetwork
