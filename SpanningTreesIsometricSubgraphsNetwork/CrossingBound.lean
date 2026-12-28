/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import SpanningTreesIsometricSubgraphsNetwork.Noncrossing
public import SpanningTreesIsometricSubgraphsNetwork.ClassStretch
public import SpanningTreesIsometricSubgraphsNetwork.ExampleRecovery

/-!
# The upper bound through the matching number

This file replaces Lemmas 9.2 and 9.3 and the logarithmic bound of Proposition 9.4 of the written proof. A maximal matching of the
crossing graph is removed from the protected set. The diamond `D_(m+8)` contains `4^m` disjoint copies of `D_6`, and in the graph
`H^s` each of these copies has to meet one of the few vertices that belong to the removed intervals. So if
`D_(m+8)` is a minor of `H^s` and every matching of the crossing graph has at most `ν` edges, then `4^m ≤ 2 ν`
(`height_matching`).
-/

@[expose] public section

open scoped Graph

noncomputable section

namespace SpanningTreesIsometricSubgraphsNetwork

/-! ### Copies of a small diamond in a large one -/

/-- The copy of a diamond with the address `w` inside a larger diamond. -/
def emb (w : List (Bool × Bool)) : DiamondVertex → DiamondVertex
  | .source => diamondStart w
  | .sink => diamondStop w
  | .mid v b => .mid (v ++ w) b

theorem start_append (w : List (Bool × Bool)) : ∀ v, diamondStart (v ++ w) = emb w (diamondStart v)
  | [] => rfl
  | (_, false) :: v => start_append w v
  | (_, true) :: _ => rfl

theorem stop_append (w : List (Bool × Bool)) : ∀ v, diamondStop (v ++ w) = emb w (diamondStop v)
  | [] => rfl
  | (_, false) :: _ => rfl
  | (_, true) :: v => stop_append w v

/-- The address of the copy that is used below the address `w`. Its two terminals are middle vertices. -/
def copyAt (w : List (Bool × Bool)) : List (Bool × Bool) := (false, true) :: (false, false) :: w

/-- The outermost `m` letters of the address of a middle vertex. -/
def outer (m : ℕ) : DiamondVertex → List (Bool × Bool)
  | .source => []
  | .sink => []
  | .mid w _ => w.drop (w.length - m)

theorem outer_emb {m : ℕ} {w : List (Bool × Bool)} (hw : w.length = m) (z : DiamondVertex) : outer m (emb (copyAt w) z) = w := by
  subst hw
  cases z with
  | source => simp [emb, copyAt, diamondStart, outer]
  | sink => simp [emb, copyAt, diamondStop, outer]
  | mid v b =>
    have h1 : v ++ copyAt w = (v ++ [(false, true), (false, false)]) ++ w := by simp [copyAt]
    simp only [emb, outer, h1]
    rw [List.length_append, Nat.add_sub_cancel, List.drop_left]

theorem emb_injective (w : List (Bool × Bool)) : Function.Injective (emb (copyAt w)) := by
  have h1 : emb (copyAt w) .source = .mid ((false, false) :: w) false := rfl
  have h2 : emb (copyAt w) .sink = .mid w false := rfl
  have h3 : ∀ v b, emb (copyAt w) (.mid v b) = .mid (v ++ copyAt w) b := fun _ _ => rfl
  have hl : ∀ v : List (Bool × Bool), (v ++ copyAt w).length = v.length + w.length + 2 := fun v => by simp [copyAt]; omega
  have key : ∀ {u v : List (Bool × Bool)} {b c}, DiamondVertex.mid u b = .mid v c → u.length = v.length := fun h => by
    rw [(DiamondVertex.mid.inj h).1]
  intro a b hab
  cases a <;> cases b <;> simp only [h1, h2, h3] at hab
  · rfl
  · have := key hab; simp at this
  · have := key hab; rw [hl] at this; simp at this; omega
  · have := key hab; simp at this
  · rfl
  · have := key hab; rw [hl] at this; omega
  · have := key hab; rw [hl] at this; simp at this; omega
  · have := key hab; rw [hl] at this; omega
  · obtain ⟨h4, h5⟩ := DiamondVertex.mid.inj hab
    rw [List.append_cancel_right h4, h5]

theorem emb_mem {n m : ℕ} {w : List (Bool × Bool)} (hw : w.length = m) {z : DiamondVertex} (hz : z ∈ V(diamond n)) :
    emb (copyAt w) z ∈ V(diamond (n + 2 + m)) := by
  rw [mem_diamond] at hz ⊢
  refine Or.inr (Or.inr ?_)
  rcases hz with rfl | rfl | ⟨v, b, hv, rfl⟩
  · exact ⟨(false, false) :: w, false, by simp; omega, rfl⟩
  · exact ⟨w, false, by omega, rfl⟩
  · exact ⟨v ++ copyAt w, b, by simp [copyAt]; omega, rfl⟩

variable {α β : Type} {G : Graph α β}

/-- If a set of vertices meets every small diamond of `G`, it has an element in each of the disjoint copies. -/
theorem copies_meet {n m : ℕ} (h : Mnr 2 (diamond (n + 2 + m)) G) {Y : Set α} (hY : Y.Finite)
    (hno : ¬ Mnr 2 (diamond n) (G.induce (V(G) \ Y))) : 4 ^ m ≤ Y.ncard := by
  classical
  obtain ⟨-, S, φ, hS, -⟩ := h
  have hmeet : ∀ w : List (Bool × Bool), w.length = m → ∃ z ∈ V(diamond n), ∃ y ∈ Y, y ∈ S (emb (copyAt w) z) := by
    intro w hw
    by_contra hcon
    push Not at hcon
    refine hno (mnr_of_sets (S := fun z => S (emb (copyAt w) z)) (diamond_simple n) (fun z hz x hx => ⟨hS.sub _ (emb_mem hw hz) hx, fun hxY => hcon z hz x hxY hx⟩)
      (fun z hz => ?_) (fun z hz z' hz' hne => hS.disj _ (emb_mem hw hz) _ (emb_mem hw hz') fun h => hne (emb_injective w h)) fun e a b hl => ?_)
    · refine (hS.conn _ (emb_mem hw hz)).mono ⟨subset_rfl, fun e x y hl => ⟨⟨hl.1, ?_, ?_⟩, hl.2⟩⟩ subset_rfl
      · exact ⟨hl.1.left_mem, fun hxY => hcon z hz x hxY hl.2.1⟩
      · exact ⟨hl.1.right_mem, fun hxY => hcon z hz y hxY hl.2.2⟩
    · obtain ⟨v, hv, he⟩ := diamond_address hl.edge_mem
      have hl2 : (diamond (n + 2 + m)).IsLink s(diamondStart (v ++ copyAt w), diamondStop (v ++ copyAt w)) (diamondStart (v ++ copyAt w)) (diamondStop (v ++ copyAt w)) :=
        diamond_link (by simp [copyAt]; omega)
      rw [start_append, stop_append] at hl2
      have hl3 := diamond_link hv
      have hab : (diamond (n + 2 + m)).IsLink s(emb (copyAt w) (diamondStart v), emb (copyAt w) (diamondStop v)) (emb (copyAt w) a) (emb (copyAt w) b) := by
        rw [← he] at hl3
        rcases hl.eq_and_eq_or_eq_and_eq hl3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hl2
        · exact hl2.symm
      obtain ⟨x, hx, y, hy, hxy⟩ := hS.link ⟨_, hab.edge_mem⟩ _ _ hab
      exact ⟨x, hx, y, hy, _, hxy, ⟨hxy.left_mem, fun hxY => hcon a hl.left_mem x hxY hx⟩, hxy.right_mem, fun hyY => hcon b hl.right_mem y hyY hy⟩
  have hw : ∀ f : Fin m → Bool × Bool, (List.ofFn f).length = m := fun f => List.length_ofFn
  choose z hz y hy hyS using fun f : Fin m → Bool × Bool => hmeet (List.ofFn f) (hw f)
  have hinj : Function.Injective fun f => (⟨y f, hy f⟩ : Y) := by
    intro f g hfg
    have h1 : y f = y g := congrArg Subtype.val hfg
    have h2 : emb (copyAt (List.ofFn f)) (z f) = emb (copyAt (List.ofFn g)) (z g) :=
      hS.uniq (emb_mem (hw f) (hz f)) (emb_mem (hw g) (hz g)) (hyS f) (h1 ▸ hyS g)
    have h3 := congrArg (outer m) h2
    rw [outer_emb (hw f), outer_emb (hw g)] at h3
    exact List.ofFn_injective h3
  have := hY.to_subtype
  have h4 := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at h4
  exact h4

/-! ### Removing a matching -/

variable {I : RecoveryInstance}

open Classical in
/-- The instance without the protection of the intervals in the matching. -/
def unguard (I : RecoveryInstance) (M : I.crossingGraph.Subgraph) : RecoveryInstance :=
  { I with
    guarded := I.guarded.filter fun e => ∀ v ∈ M.verts, v.1 ≠ e
    guarded_subset := (Finset.filter_subset _ _).trans I.guarded_subset
    forest := I.forest.anti (intervalGraph_mono (Finset.filter_subset _ _))
    full := Finset.mem_filter.2 ⟨I.full, fun v _ => v.2.2⟩ }

theorem mem_unguard {M : I.crossingGraph.Subgraph} {e : Fin (I.n + 1) × Fin (I.n + 1)} :
    e ∈ (unguard I M).guarded ↔ e ∈ I.guarded ∧ ∀ v ∈ M.verts, v.1 ≠ e := by classical exact Finset.mem_filter

theorem unguard_noncrossing {M : I.crossingGraph.Subgraph} (hM : ∀ u v, I.crossingGraph.Adj u v → u ∈ M.verts ∨ v ∈ M.verts) :
    Noncrossing (unguard I M) := by
  rintro (e : Fin (I.n + 1) × Fin (I.n + 1)) he (f : Fin (I.n + 1) × Fin (I.n + 1)) hf ⟨h1, h2, h3⟩
  obtain ⟨he, he'⟩ := mem_unguard.1 he
  obtain ⟨hf, hf'⟩ := mem_unguard.1 hf
  have h1' : e.1 < f.1 := h1
  have h2' : f.1 < e.2 := h2
  have h3' : e.2 < f.2 := h3
  have he0 : e ≠ (0, Fin.last I.n) := fun h => by rw [h] at h3'; exact absurd h3' (not_lt.2 (Fin.le_last _))
  have hf0 : f ≠ (0, Fin.last I.n) := fun h => by rw [h] at h1'; exact absurd h1' (not_lt.2 (Fin.zero_le _))
  have h4 : I.crossingGraph.Adj ⟨e, he, he0⟩ ⟨f, hf, hf0⟩ := by
    rw [RecoveryInstance.crossingGraph, SimpleGraph.fromRel_adj]
    exact ⟨fun h => h1'.ne (congrArg (fun a => a.1.1) h), Or.inl ⟨h1', h2', h3'⟩⟩
  rcases hM _ _ h4 with h5 | h5
  · exact he' _ h5 rfl
  · exact hf' _ h5 rfl

/-- The vertices of `H^s` that belong to intervals of the matching. -/
def marked (M : I.crossingGraph.Subgraph) : Set V(I.atomicGraph) := (fun v => cv I v.1.1) '' M.verts

/-- The components of the smaller protected set, by positions. -/
def cv' (M : I.crossingGraph.Subgraph) (j : Fin (I.n + 1)) : V((unguard I M).atomicGraph) := cv (unguard I M) j

theorem cv_of_cv' {M : I.crossingGraph.Subgraph} {i j : Fin (I.n + 1)} (h : cv' M i = cv' M j) : cv I i = cv I j := by
  have h1 : (intervalGraph (unguard I M).guarded).Reachable i j := SimpleGraph.ConnectedComponent.eq.1 (congrArg Subtype.val h)
  exact Subtype.ext (SimpleGraph.ConnectedComponent.eq.2 (h1.mono (intervalGraph_mono fun e he => (mem_unguard.1 he).1)))

theorem cv'_of_cv {M : I.crossingGraph.Subgraph} {i j : Fin (I.n + 1)} (h : cv I i = cv I j) (hi : cv I i ∉ marked M) : cv' M i = cv' M j := by
  obtain ⟨p⟩ : (intervalGraph I.guarded).Reachable i j := SimpleGraph.ConnectedComponent.eq.1 (congrArg Subtype.val h)
  induction p with
  | nil => rfl
  | @cons u v w hadj p ih =>
    have huv : cv I u = cv I v := Subtype.ext (SimpleGraph.ConnectedComponent.eq.2 hadj.reachable)
    refine Eq.trans ?_ (ih (huv.symm.trans h) (huv ▸ hi))
    have key : ∀ e ∈ I.guarded, cv I e.1 = cv I u → e ∈ (unguard I M).guarded := fun e he heu =>
      mem_unguard.2 ⟨he, fun a ha hae => hi ⟨a, ha, by dsimp only; rw [hae, heu]⟩⟩
    refine Subtype.ext (SimpleGraph.ConnectedComponent.eq.2 (SimpleGraph.Adj.reachable (intervalGraph_adj.2 ⟨hadj.ne, ?_⟩)))
    exact (intervalGraph_adj.1 hadj).2.imp (fun h => key _ h rfl) fun h => key _ h huv.symm

theorem unmarked_minor (M : I.crossingGraph.Subgraph) : Mnr 2 ((hs I).induce (V(hs I) \ marked M)) (hs (unguard I M)) := by
  choose j hj using cv_surj (I := I)
  have hsimple : ((hs I).induce (V(hs I) \ marked M)).Simple :=
    { not_isLoopAt := fun e x h => (simplification_simple _).not_isLoopAt e x h.1
      eq_of_isLink := fun _ _ _ _ h h' => (simplification_simple _).eq_of_isLink h.1 h'.1 }
  refine mnr_of_sets (S := fun v => {cv' M (j v)}) hsimple (fun _ _ => Set.subset_univ _) (fun _ _ => conn_singleton)
    (fun v _ w _ hne => Set.disjoint_singleton.2 fun h => hne ?_) fun e a b hl => ?_
  · rw [← hj v, ← hj w]; exact cv_of_cv' h
  · obtain ⟨hl, ha, hb⟩ := hl
    obtain ⟨-, hne, r, hr⟩ := hs_link hl
    have key : ∀ (v : V(I.atomicGraph)) (i : Fin (I.n + 1)), v ∉ marked M → v = cv I i → cv' M (j v) = cv' M i := fun v i hv h =>
      cv'_of_cv (by rw [hj, h]) (by rw [hj]; exact hv)
    have h1 : cv' M r.castSucc ≠ cv' M r.succ := fun h => by
      have h2 := cv_of_cv' h
      rcases hr with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact hne (by rw [h3, h4, h2])
      · exact hne (by rw [h3, h4, h2])
    have h2 : (hs (unguard I M)).IsLink s(cv' M r.castSucc, cv' M r.succ) (cv' M r.castSucc) (cv' M r.succ) := link_hs (I := unguard I M) (r := r) h1
    refine ⟨_, rfl, _, rfl, s(cv' M r.castSucc, cv' M r.succ), ?_⟩
    · rcases hr with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · rw [key a _ ha.2 h3, key b _ hb.2 h4]; exact h2
      · rw [key a _ ha.2 h3, key b _ hb.2 h4]; exact h2.symm

/-- Proposition 9.4, replaced: a bound for the diamond height of `H^s` by the matching number. -/
theorem height_matching {ν m : ℕ} (hν : ∀ M : I.crossingGraph.Subgraph, M.IsMatching → M.edgeSet.ncard ≤ ν) (h : Mnr 2 (diamond (m + 8)) (hs I)) :
    4 ^ m ≤ 2 * ν := by
  have : Finite {e : Fin (I.n + 1) × Fin (I.n + 1) // e ∈ I.guarded ∧ e ≠ (0, Fin.last I.n)} := Subtype.finite
  obtain ⟨M, hM, hmax, hcard⟩ := exists_maximal_matching I.crossingGraph
  have h1 : ¬ Mnr 2 (diamond 6) ((hs I).induce (V(hs I) \ marked M)) := fun h1 =>
    noncrossing_diamond (unguard_noncrossing hmax) (h1.trans (unmarked_minor M))
  have h2 := copies_meet (n := 6) (m := m) (by rwa [show 6 + 2 + m = m + 8 by omega]) ((Set.toFinite _).image _) h1
  exact h2.trans ((Set.ncard_image_le (Set.toFinite _)).trans (hcard.trans (Nat.mul_le_mul_left 2 (hν M hM))))

/-- The price of an instance through the class and the diamond height of `H^s`. -/
theorem price_height {k : ℕ} (hV : classV k (hs I)) : ∃ h : ℕ, diamondHeight (hs I) = h ∧ (∀ d : ℕ, 1 ≤ d → (Mnr 2 (diamond d) (hs I) ↔ d ≤ h)) ∧
    I.price ≤ ((1 + 122 * 171 ^ k * (1 + h) : ℝ) : EReal) := by
  have hf := hs_finite I
  obtain ⟨h, h1, h2⟩ := exists_height hf
  obtain ⟨tl, hd, ho⟩ := exists_orientation (hs I)
  have h3 := str_cls h k true (hs I) (fun _ => 1) hV (hs_conn I) (fun _ _ => one_pos) fun _ hm => by
    have := (h2 (h + 1) (Nat.succ_pos _)).1 hm; omega
  have h4 : Proj (grad tl hd) (fun _ => 1) (171 ^ k * base true h) := proj_of_str hf ho h3
  have hb : base true h = 61 * (1 + h) := by simp [base]
  rw [hb] at h4
  have h5 : (0 : ℝ) ≤ 171 ^ k * (61 * (1 + h)) := by positivity
  refine ⟨h, h1, h2, (price_le h5 ((proj_simple ho h5).2 h4)).trans (EReal.coe_le_coe_iff.2 (le_of_eq (by ring)))⟩

end SpanningTreesIsometricSubgraphsNetwork
