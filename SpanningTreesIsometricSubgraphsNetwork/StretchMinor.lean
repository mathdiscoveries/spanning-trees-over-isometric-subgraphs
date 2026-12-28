/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import SpanningTreesIsometricSubgraphsNetwork.StretchFacts
public import SpanningTreesIsometricSubgraphsNetwork.ClassStretch

/-!
# The least stretch does not increase under minors

Let `Z` be a connected minor, with at least one edge, of the finite connected loopless graph `G`. The branch sets can be chosen so that they cover all vertices of `G`
(`exists_spanning_model`). For given lengths on `Z` the edges of `G` inside a branch set get a tiny length `δ` and the edges
that represent nothing a huge length `L`. With a probability close to `1` a random spanning tree of `G` with bounded stretch
avoids the huge edges and is connected inside every branch set, and then its contraction is a spanning tree of `Z`. This
gives `τ*(Z) ≤ τ*(G)` (`stretch_minor_monotone`) and the bounds for minors of graphs in the classes
(`minor_stretch_bounds`).
-/

@[expose] public section

open scoped Graph

noncomputable section

namespace SpanningTreesIsometricSubgraphsNetwork

variable {α β α' β' : Type} {G : Graph α β} {Z : Graph α' β'} {S : α' → Set α} {φ : E(Z) → β}

/-- The branch sets of a model in a connected graph can be enlarged until they cover the graph. -/
theorem exists_spanning_model (hG : V(G).Finite) (hc : IsConn G) (hZ : V(Z).Nonempty) :
    ∀ (n : ℕ) (S : α' → Set α), IsModel Z G S φ → {v ∈ V(G) | ∀ z ∈ V(Z), v ∉ S z}.ncard ≤ n →
      ∃ S' : α' → Set α, IsModel Z G S' φ ∧ ∀ v ∈ V(G), ∃ z ∈ V(Z), v ∈ S' z := by
  classical
  intro n
  induction n with
  | zero =>
    intro S hS hn
    refine ⟨S, hS, fun v hv => ?_⟩
    by_contra hcon
    push Not at hcon
    have := (Set.ncard_pos (hG.subset fun v hv => hv.1)).2 (⟨v, hv, hcon⟩ : {v ∈ V(G) | ∀ z ∈ V(Z), v ∉ S z}.Nonempty)
    omega
  | succ n ih =>
    intro S hS hn
    by_cases hall : ∀ v ∈ V(G), ∃ z ∈ V(Z), v ∈ S z
    · exact ⟨S, hS, hall⟩
    push Not at hall
    obtain ⟨v, hv, hvS⟩ := hall
    obtain ⟨z₀, hz₀⟩ := hZ
    obtain ⟨u, hu⟩ := hS.nonempty hz₀
    obtain ⟨e, a, b, hl, ⟨z, hz, ha⟩, hb⟩ := hc.exists_exit (W := {v | ∃ z ∈ V(Z), v ∈ S z}) (hS.sub z₀ hz₀ hu) ⟨z₀, hz₀, hu⟩ hv
      fun ⟨z, hz, h⟩ => hvS z hz h
    have hb' : ∀ z ∈ V(Z), b ∉ S z := fun z hz h => hb ⟨z, hz, h⟩
    let S' : α' → Set α := fun w => if w = z then S z ∪ {b} else S w
    have hsub : ∀ w, S w ⊆ S' w := fun w x hx => by
      by_cases h : w = z
      · subst h; simp only [S', ite_true]; exact Or.inl hx
      · simp only [S', h, ite_false]; exact hx
    have hS' : ∀ w x, x ∈ S' w → x ∈ S w ∨ (w = z ∧ x = b) := fun w x hx => by
      by_cases h : w = z
      · subst h; simp only [S', ite_true] at hx; exact hx.imp id fun h => ⟨rfl, h⟩
      · simp only [S', h, ite_false] at hx; exact Or.inl hx
    refine ih S' ⟨fun w hw x hx => ?_, fun w hw => ?_, fun w hw w' hw' hne => ?_, hS.inj, fun f w w' hf => ?_⟩ ?_
    · rcases hS' w x hx with h | ⟨-, rfl⟩
      exacts [hS.sub w hw h, hl.right_mem]
    · by_cases h : w = z
      · subst h; simp only [S', ite_true]
        exact conn_union_link (hS.conn w hw) conn_singleton hl ha rfl
      · simp only [S', h, ite_false]; exact hS.conn w hw
    · refine Set.disjoint_left.2 fun x hx hx' => ?_
      rcases hS' w x hx with h | ⟨h1, rfl⟩ <;> rcases hS' w' x hx' with h' | ⟨h1', h2⟩
      · exact Set.disjoint_left.1 (hS.disj w hw w' hw' hne) h h'
      · exact hb' w hw (h2 ▸ h)
      · exact hb' w' hw' h'
      · exact hne (h1.trans h1'.symm)
    · obtain ⟨x, hx, y, hy, h⟩ := hS.link f w w' hf
      exact ⟨x, hsub _ hx, y, hsub _ hy, h⟩
    · have hlt : {v ∈ V(G) | ∀ z ∈ V(Z), v ∉ S' z}.ncard < {v ∈ V(G) | ∀ z ∈ V(Z), v ∉ S z}.ncard := by
        refine Set.ncard_lt_ncard ⟨fun x hx => ⟨hx.1, fun w hw h => hx.2 w hw (hsub w h)⟩, fun h => ?_⟩
          (hG.subset fun v hv => hv.1)
        refine (h (show b ∈ {v ∈ V(G) | ∀ z ∈ V(Z), v ∉ S z} from ⟨hl.right_mem, hb'⟩)).2 z hz ?_
        simp only [S', ite_true]; exact Or.inr rfl
      omega

/-- An edge of `G` with both ends in one branch set. -/
def Inner (Z : Graph α' β') (G : Graph α β) (S : α' → Set α) (f : β) : Prop := ∃ z ∈ V(Z), ∃ x ∈ S z, ∃ y ∈ S z, G.IsLink f x y

theorem IsModel.uniq (h : IsModel Z G S φ) {z z' : α'} (hz : z ∈ V(Z)) (hz' : z' ∈ V(Z)) {x : α} (hx : x ∈ S z) (hx' : x ∈ S z') :
    z = z' := by
  by_contra hn; exact Set.disjoint_left.1 (h.disj z hz z' hz' hn) hx hx'

theorem IsModel.not_inner (h : IsModel Z G S φ) (hZ : Z.Loopless) (e : E(Z)) : ¬ Inner Z G S (φ e) := by
  rintro ⟨z, hz, x, hx, y, hy, hl⟩
  obtain ⟨a, b, hab⟩ := Graph.exists_isLink_of_mem_edgeSet e.2
  obtain ⟨u, hu, v, hv, hl'⟩ := h.link e a b hab
  have h1 : z = a ∧ z = b := by
    rcases hl.eq_and_eq_or_eq_and_eq hl' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h.uniq hz hab.left_mem hx hu, h.uniq hz hab.right_mem hy hv⟩
    · exact ⟨h.uniq hz hab.left_mem hy hu, h.uniq hz hab.right_mem hx hv⟩
  exact hab.ne (h1.1.symm.trans h1.2)

/-- A walk of `G` whose edges are inner or represent edges of `F'` projects to a walk of `Z` that is not longer. -/
theorem IsModel.project (h : IsModel Z G S φ) (hcov : ∀ v ∈ V(G), ∃ z ∈ V(Z), v ∈ S z) {ℓ : β' → ℝ} {ℓ' : β → ℝ} {F' : Set β'}
    {K : Graph α β} (hK : K ≤ G) (hF : ∀ f ∈ E(K), Inner Z G S f ∨ ∃ e : E(Z), φ e = f ∧ (e : β') ∈ F')
    (hpos : ∀ f ∈ E(K), 0 ≤ ℓ' f) (hℓ : ∀ e : E(Z), ℓ' (φ e) = ℓ e) {x y : α} {p : List (β × α)} (hp : IsWalk K x p y) :
    ∀ {z w : α'}, z ∈ V(Z) → w ∈ V(Z) → x ∈ S z → y ∈ S w →
      ∃ q, IsWalk (Z.restrict F') z q w ∧ walkLength ℓ q ≤ walkLength ℓ' p := by
  induction p generalizing x with
  | nil =>
    intro z w hz hw hx hy
    obtain ⟨-, rfl⟩ := hp
    obtain rfl := h.uniq hz hw hx hy
    exact ⟨[], ⟨hz, rfl⟩, le_rfl⟩
  | cons a p ih =>
    intro z w hz hw hx hy
    obtain ⟨u, hu, hau⟩ := hcov a.2 (hp.1.mono hK).right_mem
    obtain ⟨q, hq, hq'⟩ := ih hp.2 hu hw hau hy
    rw [walkLength_cons]
    rcases hF a.1 hp.1.edge_mem with ⟨v, hv, b, hb, c, hc, hl⟩ | ⟨e, he, heF⟩
    · have huz : z = u := by
        rcases hl.eq_and_eq_or_eq_and_eq (hp.1.mono hK) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (h.uniq hz hv hx hb).trans (h.uniq hv hu hc hau)
        · exact (h.uniq hz hv hx hc).trans (h.uniq hv hu hb hau)
      subst huz
      exact ⟨q, hq, by linarith [hpos a.1 hp.1.edge_mem]⟩
    · obtain ⟨b, c, hbc⟩ := Graph.exists_isLink_of_mem_edgeSet e.2
      obtain ⟨b', hb', c', hc', hl⟩ := h.link e b c hbc
      have hzu : Z.IsLink e z u := by
        rcases (he ▸ hl).eq_and_eq_or_eq_and_eq (hp.1.mono hK) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [h.uniq hz hbc.left_mem hx hb', h.uniq hu hbc.right_mem hau hc']; exact hbc
        · rw [h.uniq hz hbc.right_mem hx hc', h.uniq hu hbc.left_mem hau hb']; exact hbc.symm
      refine ⟨((e : β'), u) :: q, ⟨⟨heF, hzu⟩, hq⟩, ?_⟩
      rw [walkLength_cons, ← he, hℓ e]
      linarith

/-- A spanning tree of `G` without useless edges that is connected inside the branch sets contracts to a spanning tree. -/
theorem IsModel.contract (hG : IsFiniteLoopless G) (hZ : IsFiniteLoopless Z) (hZc : IsConn Z) (h : IsModel Z G S φ)
    (hcov : ∀ v ∈ V(G), ∃ z ∈ V(Z), v ∈ S z) {F : Set β} (hF : IsSpanningTree (G.restrict F) G)
    (h1 : ∀ f ∈ F, f ∈ E(G) → Inner Z G S f ∨ ∃ e, φ e = f) (h2 : ∀ z ∈ V(Z), IsConn ((G.restrict F).induce (S z))) :
    IsSpanningTree (Z.restrict {e | ∃ he : e ∈ E(Z), φ ⟨e, he⟩ ∈ F}) Z := by
  have hK : G.restrict F ≤ G := Graph.restrict_le
  have hF' : ∀ f ∈ E(G.restrict F), Inner Z G S f ∨ ∃ e : E(Z), φ e = f ∧ (e : β') ∈ {e | ∃ he : e ∈ E(Z), φ ⟨e, he⟩ ∈ F} := by
    intro f hf
    obtain ⟨a, b, hl⟩ := Graph.exists_isLink_of_mem_edgeSet hf
    refine (h1 f hl.1 hl.2.edge_mem).imp id fun ⟨e, he⟩ => ⟨e, he, e.2, ?_⟩
    change φ e ∈ F
    rw [he]; exact hl.1
  refine tree_of_bridges hZ Graph.restrict_le rfl ⟨hZc.1, fun z hz w hw => ?_⟩ fun e z w hl hr => ?_
  · obtain ⟨x, hx⟩ := h.nonempty hz
    obtain ⟨y, hy⟩ := h.nonempty hw
    obtain ⟨p, hp⟩ := hF.2.2.1.reach (h.sub z hz hx) (h.sub w hw hy)
    obtain ⟨q, hq, -⟩ := h.project (ℓ := fun _ => 0) (ℓ' := fun _ => 0) hcov hK hF' (fun _ _ => le_rfl) (fun _ => rfl) hp hz hw hx hy
    exact ⟨q, hq⟩
  · obtain ⟨⟨he, heF⟩, hl⟩ := hl
    obtain ⟨x, hx, y, hy, hxy⟩ := h.link ⟨e, he⟩ z w hl
    refine hF.bridge hG (e := φ ⟨e, he⟩) (x := x) (y := y) ⟨heF, hxy⟩ ?_
    -- lift the connection in `Z` to the tree without the edge
    have hin : ∀ u ∈ V(Z), ∀ a ∈ S u, ∀ b ∈ S u, Reach ((G.restrict F).deleteEdges {φ ⟨e, he⟩}) a b := by
      intro u hu a ha b hb
      refine ((h2 u hu).reach ha hb).mono ⟨h.sub u hu, fun f c d hf => ?_⟩
      rw [Graph.deleteEdges_isLink]
      refine ⟨hf.1, fun hfe => ?_⟩
      rw [Set.mem_singleton_iff] at hfe
      subst hfe
      exact h.not_inner hZ.2.2 ⟨e, he⟩ ⟨u, hu, c, hf.2.1, d, hf.2.2, hf.1.2⟩
    have key := hr.closed (W := {u | u ∈ V(Z) ∧ ∀ b ∈ S u, Reach ((G.restrict F).deleteEdges {φ ⟨e, he⟩}) x b}) (fun f a b hf ha => by
      rw [Graph.deleteEdges_isLink] at hf
      obtain ⟨⟨⟨hfZ, hfF⟩, hf⟩, hfe⟩ := hf
      obtain ⟨c, hc, d, hd, hcd⟩ := h.link ⟨f, hfZ⟩ a b hf
      refine ⟨hf.right_mem, fun b' hb' => (ha.2 c hc).trans (Reach.trans (Reach.of_link (e := φ ⟨f, hfZ⟩) ?_) (hin b hf.right_mem d hd b' hb'))⟩
      rw [Graph.deleteEdges_isLink]
      exact ⟨⟨hfF, hcd⟩, fun h' => hfe (congrArg Subtype.val (h.inj h'))⟩) ⟨hl.left_mem, fun b hb => hin z hl.left_mem x hx b hb⟩
    exact key.2 y hy

/-- If a tree uses an edge outside a set `N` of edges that connects the graph, an edge of `N` has a long detour. -/
theorem detour_far {F : Set β} {ℓ : β → ℝ} (hG : IsFiniteLoopless G) (hF : IsSpanningTree (G.restrict F) G) (hℓ : ∀ e ∈ E(G), 0 < ℓ e)
    {N : Set β} (hN : IsConn (G.restrict N)) {g : β} (hg : g ∈ F) (hgG : g ∈ E(G)) :
    ∃ f ∈ N, ∃ u v, G.IsLink f u v ∧ ℓ g ≤ pathDist (G.restrict F) ℓ u v := by
  obtain ⟨a, b, hab⟩ := Graph.exists_isLink_of_mem_edgeSet hgG
  have hbr := hF.bridge hG (e := g) (x := a) (y := b) ⟨hg, hab⟩
  obtain ⟨f, u, v, hl, hu, hv⟩ := (hN.reach (x := a) (y := b) hab.left_mem hab.right_mem).exists_exit
    (W := {u | Reach ((G.restrict F).deleteEdges {g}) a u}) (Reach.refl hab.left_mem) hbr
  refine ⟨f, hl.1, u, v, hl.2, le_pathDist (hF.2.2.1.reach hl.2.left_mem hl.2.right_mem) fun p hp => ?_⟩
  have hmem : ∃ a ∈ p, a.1 = g := by
    by_contra hn
    push Not at hn
    exact hv (Reach.trans hu ⟨p, hp.deleteEdges fun a ha h => hn a ha h⟩)
  obtain ⟨a, ha, rfl⟩ := hmem
  refine List.single_le_sum (l := p.map fun a => ℓ a.1) ?_ _ (List.mem_map_of_mem ha)
  intro r hr
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hr
  exact (hℓ _ (Graph.restrict_le.edgeSet_mono (hp.edge_mem hc))).le

/-- If a tree is not connected inside a branch set, an edge inside this set has a detour through an edge outside it. -/
theorem detour_near {F : Set β} {ℓ : β → ℝ} (hF : IsSpanningTree (G.restrict F) G) (hℓ : ∀ e ∈ E(G), 0 < ℓ e) {A : Set α} {m : ℝ}
    (hA : IsConn (G.induce A)) (hAG : A ⊆ V(G)) (hm : ∀ e x y, G.IsLink e x y → x ∈ A → y ∉ A → m ≤ ℓ e)
    (hn : ¬ IsConn ((G.restrict F).induce A)) :
    ∃ f u v, G.IsLink f u v ∧ u ∈ A ∧ v ∈ A ∧ m ≤ pathDist (G.restrict F) ℓ u v := by
  have : ∃ a ∈ A, ∃ b ∈ A, ¬ Reach ((G.restrict F).induce A) a b := by
    by_contra hcon
    push Not at hcon
    exact hn ⟨hA.1, fun x hx y hy => hcon x hx y hy⟩
  obtain ⟨a, ha, b, hb, hab⟩ := this
  obtain ⟨f, u, v, hl, hu, hv⟩ := (hA.reach (x := a) (y := b) ha hb).exists_exit (W := {u | Reach ((G.restrict F).induce A) a u})
    (Reach.refl ha) hab
  refine ⟨f, u, v, hl.1, hl.2.1, hl.2.2, le_pathDist (hF.2.2.1.reach (hAG hl.2.1) (hAG hl.2.2)) fun p hp => ?_⟩
  -- the walk leaves the set
  have key : ∀ (p : List (β × α)) (x : α), x ∈ A → IsWalk (G.restrict F) x p v → ¬ Reach ((G.restrict F).induce A) x v → m ≤ walkLength ℓ p := by
    intro p
    induction p with
    | nil =>
      intro x hx hp hr
      obtain ⟨-, rfl⟩ := hp
      exact absurd (Reach.refl hx) hr
    | cons c p ih =>
      intro x hx hp hr
      rw [walkLength_cons]
      have h1 := walkLength_nonneg (p := p) (ℓ := ℓ) fun b hb => (hℓ _ (Graph.restrict_le.edgeSet_mono (hp.2.edge_mem hb))).le
      have h2 := hℓ c.1 (Graph.restrict_le.edgeSet_mono hp.1.edge_mem)
      by_cases hc : c.2 ∈ A
      · have := ih c.2 hc hp.2 fun h => hr (Reach.trans (Reach.of_link (e := c.1) ⟨hp.1, hx, hc⟩) h)
        linarith
      · have := hm c.1 x c.2 hp.1.2 hx hc
        linarith
  exact key p u hl.2.1 hp fun h => hv (Reach.trans hu h)

/-- The main estimate: a bound for all lengths on `G` is almost a bound for `Z`. -/
theorem str_minor (hG : IsFiniteLoopless G) (hZ : IsFiniteLoopless Z) (hZc : IsConn Z) (h : IsModel Z G S φ)
    (hcov : ∀ v ∈ V(G), ∃ z ∈ V(Z), v ∈ S z) {τ : ℝ} (hτ : 0 ≤ τ) (hGs : ∀ ℓ : β → ℝ, (∀ e ∈ E(G), 0 < ℓ e) → Str G ℓ τ)
    {ℓ : β' → ℝ} (hℓ : ∀ e ∈ E(Z), 0 < ℓ e) {η : ℝ} (hη : 0 < η) : Str Z ℓ (τ + η) := by
  classical
  obtain ⟨C, hC1, κ, hκ, hκC⟩ : ∃ C : ℝ, 1 ≤ C ∧ Str Z ℓ C := ⟨_, one_le_pow₀ (by norm_num), exists_str _ Z le_rfl hZ hZc ℓ hℓ⟩
  have hC0 : 0 < C := by linarith
  -- a lower bound for the lengths on `Z`
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, 0 < m ∧ ∀ e ∈ E(Z), m ≤ ℓ e := by
    by_cases hE : E(Z).Nonempty
    · obtain ⟨e, he, hmin⟩ := Set.exists_min_image E(Z) ℓ hZ.2.1 hE
      exact ⟨ℓ e, hℓ e he, hmin⟩
    · exact ⟨1, one_pos, fun e he => absurd ⟨e, he⟩ hE⟩
  have : Fintype E(G) := hG.2.1.fintype
  have : Fintype E(Z) := hZ.2.1.fintype
  let n : ℝ := Fintype.card E(G)
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  let Λ : ℝ := ∑ e : E(Z), ℓ e
  have hΛ0 : 0 ≤ Λ := Finset.sum_nonneg fun e _ => (hℓ e e.2).le
  have hΛ : ∀ e : E(Z), ℓ e ≤ Λ := fun e => Finset.single_le_sum (f := fun e : E(Z) => ℓ e) (fun e _ => (hℓ e e.2).le) (Finset.mem_univ e)
  let ε : ℝ := η / C
  have hε : 0 < ε := div_pos hη hC0
  -- the lengths `δ` and `L`
  let δ : ℝ := min 1 (ε * m / (2 * (n + 1) * (τ + 1)))
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  let L : ℝ := max m (2 * (n + 1) * (τ + 1) * (Λ + 1) / ε)
  have hL0 : 0 < L := lt_max_of_lt_left hm0
  let ℓ' : β → ℝ := fun f => if he : ∃ e, φ e = f then ℓ he.choose else if Inner Z G S f then δ else L
  have hφ : ∀ e : E(Z), ℓ' (φ e) = ℓ e := fun e => by
    have he : ∃ e', φ e' = φ e := ⟨e, rfl⟩
    simp only [ℓ', he, dite_true]
    rw [h.inj he.choose_spec]
  have hinner : ∀ f, Inner Z G S f → ℓ' f = δ := fun f hf => by
    have he : ¬ ∃ e, φ e = f := fun ⟨e, he⟩ => h.not_inner hZ.2.2 e (he ▸ hf)
    simp only [ℓ', he, dite_false, hf, ite_true]
  have hrest : ∀ f, ¬ Inner Z G S f → (¬ ∃ e, φ e = f) → ℓ' f = L := fun f hf he => by
    simp only [ℓ', he, dite_false, hf, ite_false]
  have hℓ' : ∀ f ∈ E(G), 0 < ℓ' f := fun f _ => by
    by_cases he : ∃ e, φ e = f
    · obtain ⟨e, rfl⟩ := he; rw [hφ]; exact hℓ e e.2
    · by_cases hf : Inner Z G S f
      · rw [hinner f hf]; exact hδ0
      · rw [hrest f hf he]; exact hL0
  obtain ⟨μ, hμ, hμτ⟩ := hGs ℓ' hℓ'
  choose a b hab using fun e : E(G) => Graph.exists_isLink_of_mem_edgeSet e.2
  -- the edges that connect `G`
  let N : Set β := {f | Inner Z G S f ∨ ∃ e, φ e = f}
  have hN : IsConn (G.restrict N) := by
    have hm : IsModel Z (G.restrict N) S φ := by
      refine ⟨h.sub, fun z hz => ?_, h.disj, h.inj, fun e z w hl => ?_⟩
      · refine (h.conn z hz).mono ⟨subset_rfl, fun f x y hf => ?_⟩ subset_rfl
        exact ⟨⟨Or.inl ⟨z, hz, x, hf.2.1, y, hf.2.2, hf.1⟩, hf.1⟩, hf.2⟩
      · obtain ⟨x, hx, y, hy, hxy⟩ := h.link e z w hl
        exact ⟨x, hx, y, hy, Or.inr ⟨e, rfl⟩, hxy⟩
    obtain ⟨z, hz⟩ := hZc.1
    refine ⟨(h.nonempty hz).mono (h.sub z hz), fun x hx y hy => ?_⟩
    obtain ⟨z, hz, hxz⟩ := hcov x hx
    obtain ⟨w, hw, hyw⟩ := hcov y hy
    refine Reach.mono (hm.reach (hZc.reach hz hw) hxz hyw) (induce_le_of ?_)
    exact Set.iUnion₂_subset fun z hz => h.sub z hz
  let good : Set β → Prop := fun F => (∀ f ∈ F, f ∈ E(G) → Inner Z G S f ∨ ∃ e, φ e = f) ∧ ∀ z ∈ V(Z), IsConn ((G.restrict F).induce (S z))
  -- a cost that is at least `1` on the bad trees and small on average
  let X : Set β → ℝ := fun F => ∑ e : E(G), ((if (e : β) ∈ N then L⁻¹ else 0) + (if Inner Z G S e then m⁻¹ else 0)) *
    pathDist (G.restrict F) ℓ' (a e) (b e)
  have hX0 : ∀ F, IsSpanningTree (G.restrict F) G → ∀ e : E(G), 0 ≤ ((if (e : β) ∈ N then L⁻¹ else 0) + (if Inner Z G S e then m⁻¹ else 0)) *
      pathDist (G.restrict F) ℓ' (a e) (b e) := by
    intro F hF e
    refine mul_nonneg (add_nonneg ?_ ?_) (pathDist_nonneg fun f hf => hℓ' f (hF.1.edgeSet_mono hf))
    · split_ifs; exacts [(inv_pos.2 hL0).le, le_rfl]
    · split_ifs; exacts [(inv_pos.2 hm0).le, le_rfl]
  have hpd : ∀ F : Set β, ∀ {f u v} (hf : G.IsLink f u v), pathDist (G.restrict F) ℓ' u v =
      pathDist (G.restrict F) ℓ' (a ⟨f, hf.edge_mem⟩) (b ⟨f, hf.edge_mem⟩) := by
    exact fun F f u v hf => pathDist_congr_link hf (hab ⟨f, hf.edge_mem⟩)
  have hbad : ∀ F, IsSpanningTree (G.restrict F) G → ¬ good F → 1 ≤ X F := by
    intro F hF hbad
    have hsingle : ∀ e : E(G), _ ≤ X F := fun e => Finset.single_le_sum (fun e _ => hX0 F hF e) (Finset.mem_univ e)
    by_cases h1 : ∀ f ∈ F, f ∈ E(G) → Inner Z G S f ∨ ∃ e, φ e = f
    · have h2 : ¬ ∀ z ∈ V(Z), IsConn ((G.restrict F).induce (S z)) := fun h2 => hbad ⟨h1, h2⟩
      push Not at h2
      obtain ⟨z, hz, h2⟩ := h2
      obtain ⟨f, u, v, hl, hu, hv, hd⟩ := detour_near (m := m) hF hℓ' (h.conn z hz) (h.sub z hz) (fun e x y he hx hy => by
        by_cases hin : Inner Z G S e
        · exfalso
          obtain ⟨w, hw, c, hc, d, hd, hcd⟩ := hin
          rcases hcd.eq_and_eq_or_eq_and_eq he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hy (h.uniq hw hz hc hx ▸ hd)
          · exact hy (h.uniq hw hz hd hx ▸ hc)
        · by_cases he' : ∃ e', φ e' = e
          · obtain ⟨e', rfl⟩ := he'; rw [hφ]; exact hm e' e'.2
          · rw [hrest e hin he']; exact le_max_left _ _) h2
      have hin : Inner Z G S f := ⟨z, hz, u, hu, v, hv, hl⟩
      refine le_trans ?_ (hsingle ⟨f, hl.edge_mem⟩)
      rw [hpd F hl] at hd
      have hN' : f ∈ N := Or.inl hin
      simp only [hin, hN', ite_true]
      have h3 : m⁻¹ * m = 1 := inv_mul_cancel₀ hm0.ne'
      have h4 := mul_le_mul_of_nonneg_left hd (inv_pos.2 hm0).le
      have h5 := mul_nonneg (inv_pos.2 hL0).le (hm0.le.trans hd)
      linarith
    · push Not at h1
      obtain ⟨g, hgF, hgG, h2, h3⟩ := h1
      obtain ⟨f, hfN, u, v, hl, hd⟩ := detour_far hG hF hℓ' hN hgF hgG
      rw [hrest g h2 (not_exists.2 h3), hpd F hl] at hd
      refine le_trans ?_ (hsingle ⟨f, hl.edge_mem⟩)
      have h4 : L⁻¹ * L = 1 := inv_mul_cancel₀ hL0.ne'
      have h5 := mul_le_mul_of_nonneg_left hd (inv_pos.2 hL0).le
      have h6 : 0 ≤ (if Inner Z G S f then m⁻¹ else 0) * pathDist (G.restrict F) ℓ' (a ⟨f, hl.edge_mem⟩) (b ⟨f, hl.edge_mem⟩) :=
        mul_nonneg (by split_ifs; exacts [(inv_pos.2 hm0).le, le_rfl]) (hL0.le.trans hd)
      simp only [hfN, ite_true]
      linarith
  have hEX : μ.E X ≤ ε := by
    rw [Law.E_sum]
    have hterm : ∀ e : E(G), (μ.E fun F => ((if (e : β) ∈ N then L⁻¹ else 0) + (if Inner Z G S e then m⁻¹ else 0)) *
        pathDist (G.restrict F) ℓ' (a e) (b e)) ≤ (τ + 1) * ((Λ + 1) / L + δ / m) := by
      intro e
      rw [Law.E_mul]
      have h1 := hμτ e _ _ (hab e)
      have h2 : 0 ≤ (if (e : β) ∈ N then L⁻¹ else 0) + (if Inner Z G S e then m⁻¹ else 0) := by
        refine add_nonneg ?_ ?_
        · split_ifs; exacts [(inv_pos.2 hL0).le, le_rfl]
        · split_ifs; exacts [(inv_pos.2 hm0).le, le_rfl]
      refine (mul_le_mul_of_nonneg_left h1 h2).trans ?_
      have hδ1 : δ ≤ 1 := min_le_left _ _
      have hq1 : 0 ≤ (Λ + 1) / L := by positivity
      have hq2 : 0 ≤ δ / m := by positivity
      by_cases hin : Inner Z G S e
      · have hN' : (e : β) ∈ N := Or.inl hin
        simp only [hin, hN', ite_true]
        rw [hinner e hin]
        have h3 : (L⁻¹ + m⁻¹) * (τ * δ) = τ * (δ / L + δ / m) := by ring
        have h4 : δ / L ≤ (Λ + 1) / L := div_le_div_of_nonneg_right (by linarith) hL0.le
        rw [h3]
        exact mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
      · by_cases he : ∃ e', φ e' = (e : β)
        · have hN' : (e : β) ∈ N := Or.inr he
          simp only [hin, hN', ite_true, ite_false, add_zero]
          obtain ⟨e', he'⟩ := he
          rw [← he', hφ]
          have h3 : L⁻¹ * (τ * ℓ e') = τ * (ℓ e' / L) := by ring
          have h4 : ℓ e' / L ≤ (Λ + 1) / L := div_le_div_of_nonneg_right (by linarith [hΛ e']) hL0.le
          rw [h3]
          exact mul_le_mul (by linarith) (by linarith) (div_nonneg (hℓ e' e'.2).le hL0.le) (by linarith)
        · have hN' : (e : β) ∉ N := fun h => h.elim hin he
          simp only [hin, hN', ite_false, add_zero, zero_mul]
          positivity
    refine (Finset.sum_le_sum fun e _ => hterm e).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change n * ((τ + 1) * ((Λ + 1) / L + δ / m)) ≤ ε
    have hpos : 0 < 2 * (n + 1) * (τ + 1) := by positivity
    have h1 : (Λ + 1) / L ≤ ε / (2 * (n + 1) * (τ + 1)) := by
      rw [div_le_div_iff₀ hL0 hpos]
      have := le_max_right m (2 * (n + 1) * (τ + 1) * (Λ + 1) / ε)
      rw [div_le_iff₀ hε] at this
      linarith
    have h2 : δ / m ≤ ε / (2 * (n + 1) * (τ + 1)) := by
      rw [div_le_iff₀ hm0]
      refine (min_le_right _ _).trans (le_of_eq ?_)
      ring
    have h3 : (n + 1) * ((τ + 1) * (ε / (2 * (n + 1) * (τ + 1)) + ε / (2 * (n + 1) * (τ + 1)))) = ε := by field_simp; ring
    have h4 : 0 ≤ (τ + 1) * ((Λ + 1) / L + δ / m) := by positivity
    calc n * ((τ + 1) * ((Λ + 1) / L + δ / m)) ≤ (n + 1) * ((τ + 1) * ((Λ + 1) / L + δ / m)) := by linarith
      _ ≤ (n + 1) * ((τ + 1) * (ε / (2 * (n + 1) * (τ + 1)) + ε / (2 * (n + 1) * (τ + 1)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by linarith)) (by linarith)
      _ = ε := h3
  let ψ : Set β → Set β' := fun F => {e | ∃ he : e ∈ E(Z), φ ⟨e, he⟩ ∈ F}
  refine ⟨μ.bind fun F => if good F then Law.pure (ψ F) else κ, hμ.bind fun F hF => ?_, fun e z w hl => ?_⟩
  · split_ifs with hg
    · exact Law.all_pure (h.contract hG hZ hZc hcov hF hg.1 hg.2)
    · exact hκ
  · obtain ⟨x, hx, y, hy, hxy⟩ := h.link ⟨e, hl.edge_mem⟩ z w hl
    have hℓe := hℓ e hl.edge_mem
    rw [Law.E_bind]
    have h1 := hμτ _ x y hxy
    rw [hφ] at h1
    calc (μ.E fun F => (if good F then Law.pure (ψ F) else κ).E fun F' => pathDist (Z.restrict F') ℓ z w)
        ≤ μ.E fun F => pathDist (G.restrict F) ℓ' x y + X F * (C * ℓ e) := by
          refine Law.E_mono hμ fun F hF => ?_
          have hXF : 0 ≤ X F := Finset.sum_nonneg fun e _ => hX0 F hF e
          have hCe : 0 ≤ C * ℓ e := by positivity
          have hd0 : 0 ≤ pathDist (G.restrict F) ℓ' x y := pathDist_nonneg fun f hf => hℓ' f (hF.1.edgeSet_mono hf)
          split_ifs with hg
          · rw [Law.E_pure]
            refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg hXF hCe))
            refine le_pathDist (hF.2.2.1.reach hxy.left_mem hxy.right_mem) fun p hp => ?_
            obtain ⟨q, hq, hq'⟩ := h.project (ℓ := ℓ) (ℓ' := ℓ') (F' := ψ F) hcov Graph.restrict_le (fun f hf => by
              obtain ⟨c, d, hcd⟩ := Graph.exists_isLink_of_mem_edgeSet hf
              refine (hg.1 f hcd.1 hcd.2.edge_mem).imp id fun ⟨e', he'⟩ => ⟨e', he', e'.2, ?_⟩
              change φ e' ∈ F
              rw [he']; exact hcd.1) (fun f hf => (hℓ' f (hF.1.edgeSet_mono hf)).le) hφ hp hl.left_mem hl.right_mem hx hy
            exact (pathDist_le (fun f hf => hℓ f (Graph.restrict_le.edgeSet_mono hf)) hq).trans hq'
          · have h2 := hκC e z w hl
            have h3 := mul_le_mul_of_nonneg_right (hbad F hF hg) hCe
            linarith
      _ = (μ.E fun F => pathDist (G.restrict F) ℓ' x y) + μ.E X * (C * ℓ e) := by rw [Law.E_add, Law.E_mul_right]
      _ ≤ τ * ℓ e + ε * (C * ℓ e) := add_le_add h1 (mul_le_mul_of_nonneg_right hEX (by positivity))
      _ = (τ + η) * ℓ e := by
        have : ε * C = η := div_mul_cancel₀ _ hC0.ne'
        rw [← mul_assoc, this]; ring

/-- Part (II)(c), first sentence. If the connected graph `Z` with at least one edge is a minor of the connected graph `G`, then
`τ*(Z) ≤ τ*(G)`. -/
theorem stretch_minor_monotone
    {α β α' β' : Type} (G : Graph α β) (Z : Graph α' β') (hG : IsFiniteLoopless G) (hGc : IsConn G) (hZc : IsConn Z)
    (he : E(Z).Nonempty) (hZ : IsMinor Z G) :
    treeStretchSup Z ≤ treeStretchSup G := by
  have _ := he
  have hm := isMinor_iff.1 hZ
  have hZf := hm.finite hG
  obtain ⟨-, S, φ, hS, -⟩ := hm
  obtain ⟨S', hS', hcov⟩ := exists_spanning_model hG.1 hGc hZc.1 _ S hS le_rfl
  obtain ⟨τ, hτ1, hτ, hle⟩ := exists_treeStretchSup hG hGc
  rw [hτ]
  refine iSup₂_le fun ℓ hℓ => EReal.coe_le_coe_iff.2 (le_of_forall_pos_le_add fun η hη => ?_)
  have key : Str Z ℓ (τ + η / 2 + η / 2) := str_minor hG hZf hZc hS' hcov (by linarith)
    (fun ℓ' hℓ' => str_of_treeStretch_lt hG hGc hℓ' (by linarith [hle ℓ' hℓ'])) hℓ (half_pos hη)
  have := treeStretch_le_of_str hZf hℓ (by linarith) key
  linarith

/-- A connected minor of a graph is a minor of a connected subgraph. The proof takes the subgraph induced by the vertices that are
reachable from a branch set. -/
theorem Mnr.component (hZc : IsConn Z) (hm : Mnr 2 Z G) : ∃ K, K ≤ G ∧ IsConn K ∧ Mnr 2 Z K := by
  obtain ⟨hL, S, φ, hS, hw⟩ := hm
  obtain ⟨z₀, hz₀⟩ := hZc.1
  obtain ⟨x₀, hx₀⟩ := hS.nonempty hz₀
  have hx₀G := hS.sub z₀ hz₀ hx₀
  have hW : {u | Reach G x₀ u} ⊆ V(G) := fun u hu => Reach.right_mem hu
  have hin : ∀ z ∈ V(Z), S z ⊆ {u | Reach G x₀ u} := fun z hz u hu =>
    (hS.reach (hZc.reach hz₀ hz) hx₀ hu).mono (induce_le_of (Set.iUnion₂_subset fun z hz => hS.sub z hz))
  refine ⟨G.induce {u | Reach G x₀ u}, induce_le_of hW, conn_reach le_rfl hx₀G, hL, S, φ,
    ⟨hin, fun z hz => ?_, hS.disj, hS.inj, fun e z w hl => ?_⟩, hw⟩
  · exact (hS.conn z hz).mono ⟨subset_rfl, fun f x y hf => ⟨⟨hf.1, hin z hz hf.2.1, hin z hz hf.2.2⟩, hf.2⟩⟩ subset_rfl
  · obtain ⟨x, hx, y, hy, h⟩ := hS.link e z w hl
    exact ⟨x, hx, y, hy, h, hin z hl.left_mem hx, hin w hl.right_mem hy⟩

theorem diamondHeight_nonneg : 0 ≤ diamondHeight G := le_iSup₂_of_le 0 (Or.inl rfl) (by simp)

theorem stretch_const (k : ℕ) {d d' : EReal} (h : d ≤ d') (hd : 0 ≤ d') :
    (24003 : EReal) ^ k * 16002 * (1 + d) ≤ (10 ^ 5) ^ (k + 1) * (1 + d') := by
  have e2 : (10 ^ 5 : EReal) = ((10 ^ 5 : ℝ) : EReal) := by rw [coe_pow']; rfl
  have h1 : (24003 : EReal) ^ k * 16002 = ((24003 ^ k * 16002 : ℝ) : EReal) := by rw [EReal.coe_mul, coe_pow']; rfl
  have h2 : (24003 ^ k * 16002 : ℝ) ≤ (10 ^ 5) ^ (k + 1) := by
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num) k) (by norm_num) (by norm_num) (by positivity)
  rw [h1, e2, ← coe_pow']
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl h) (EReal.coe_nonneg.2 (by positivity))).trans ?_
  exact mul_le_mul_of_nonneg_right (EReal.coe_le_coe_iff.2 h2) (add_nonneg zero_le_one hd)

/-- Part (II)(c), second sentence. Let `k ≥ 0` and let the connected graph `Z` with at least one edge be a minor of a graph `G`,
which need not be connected. If `G` is in `𝒰_k` then `τ*(Z) ≤ (10^5)^k`. If `G` is in `𝒱_k` then `τ*(Z)` is at most the
smaller of `(10^5)^(k+1) (1 + d(G))` and `(10^5)^(2k+1) (1 + d(Z))`. -/
theorem minor_stretch_bounds
    (k : ℕ) {α β α' β' : Type} (G : Graph α β) (Z : Graph α' β') (hZc : IsConn Z) (he : E(Z).Nonempty)
    (hZ : IsMinor Z G) :
    (classU k G → treeStretchSup Z ≤ (10 ^ 5) ^ k) ∧
    (classV k G → treeStretchSup Z ≤
      min ((10 ^ 5) ^ (k + 1) * (1 + diamondHeight G)) ((10 ^ 5) ^ (2 * k + 1) * (1 + diamondHeight Z))) := by
  have hm := isMinor_iff.1 hZ
  have hedge : ∀ K : Graph α β, Mnr 2 Z K → E(K).Nonempty := fun K hK => by
    obtain ⟨-, S, φ, hS, -⟩ := hK
    obtain ⟨e, he⟩ := he
    obtain ⟨z, w, hl⟩ := Graph.exists_isLink_of_mem_edgeSet he
    obtain ⟨x, -, y, -, h⟩ := hS.link ⟨e, he⟩ z w hl
    exact ⟨_, h.edge_mem⟩
  constructor
  · intro hG
    have hf := cls_fin (b := false) hG
    obtain ⟨K, hKG, hKc, hKm⟩ := Mnr.component hZc hm
    have h1 := (class_stretch_bounds k K hKc (hedge K hKm)).1 (cls_sub (b := false) hG hKG)
    exact (stretch_minor_monotone K Z (hf.mono hKG) hKc hZc he hKm.isMinor).trans (h1.1.trans h1.2)
  · intro hG
    have hf := cls_fin (b := true) hG
    obtain ⟨K, hKG, hKc, hKm⟩ := Mnr.component hZc hm
    have h1 := (class_stretch_bounds k K hKc (hedge K hKm)).2 (cls_sub (b := true) hG hKG)
    have hKG' : diamondHeight K ≤ diamondHeight G := diamondHeight_minor hf (@Mnr.of_le _ _ _ _ _ hf.2.2 hKG)
    refine le_min ?_ ?_
    · exact (stretch_minor_monotone K Z (hf.mono hKG) hKc hZc he hKm.isMinor).trans (h1.1.trans (stretch_const k hKG' diamondHeight_nonneg))
    · have h2 := (class_stretch_bounds (2 * k) Z hZc he).2 (((classes_subgraphs_and_minors k G).2 _ _ Z hZ).2 hG)
      exact h2.1.trans h2.2

end SpanningTreesIsometricSubgraphsNetwork
