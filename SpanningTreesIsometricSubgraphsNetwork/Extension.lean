/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import SpanningTreesIsometricSubgraphsNetwork.Trees
public import SpanningTreesIsometricSubgraphsNetwork.Wired

/-!
# Extension over an isometric subgraph

`X` is a connected isometric subgraph of the connected graph `G`. A random spanning tree of `X` and random spanning trees
of the components of `G - V(X)` are combined to a random spanning tree of `G`. The theorem `extend` is for a
finite loopless graph `G` with positive edge lengths, and it keeps the tree of `X` unchanged. If the random tree of `X` has
stretch at most `A ≥ 1` and the random tree of each component has stretch at most `M ≥ 1`, the random tree of `G` has stretch
at most `57 A M`.

For one component the pointers of `Wired.lean` are laid over its random tree. Different components are treated
independently, and only the component of an edge matters for the expected distance of its ends.
-/

@[expose] public section

open scoped Graph

noncomputable section

namespace SpanningTreesIsometricSubgraphsNetwork

variable {α β : Type} {G X K : Graph α β} {ℓ : β → ℝ}

theorem le_restrict {H : Graph α β} {F : Set β} (h : H ≤ G) (hF : E(H) ⊆ F) : H ≤ G.restrict F :=
  ⟨h.vertexSet_mono, fun _ _ _ hl => ⟨hF hl.edge_mem, hl.mono h⟩⟩

theorem restrict_le_restrict {F F' : Set β} (h : F ⊆ F') : G.restrict F ≤ G.restrict F' :=
  ⟨subset_rfl, fun _ _ _ hl => ⟨h hl.1, hl.2⟩⟩

theorem pos_restrict {F : Set β} (hℓ : ∀ e ∈ E(G), 0 < ℓ e) : ∀ e ∈ E(G.restrict F), 0 < ℓ e :=
  fun e he => hℓ e (Graph.restrict_le.edgeSet_mono he)

/-- Pointers `nx`, `nv` from the vertices of `Y` to vertices of `Y` or `Z`, with positive numbers `t` that satisfy the equations
for the length of the way along the pointers. If `Y` is finite and the edge lengths are positive, the pointers lead to `Z`
(`Leads.walk`). In the application `Z` is `V(X)`. -/
structure Leads (G : Graph α β) (ℓ : β → ℝ) (Y Z : Set α) (nx : α → β) (nv : α → α) (t : α → ℝ) : Prop where
  link : ∀ v ∈ Y, G.IsLink (nx v) v (nv v)
  mem : ∀ v ∈ Y, nv v ∈ Y ∨ nv v ∈ Z
  pos : ∀ v ∈ Y, 0 < t v
  inner : ∀ v ∈ Y, nv v ∈ Y → t v = ℓ (nx v) + t (nv v)
  outer : ∀ v ∈ Y, nv v ∈ Z → t v = ℓ (nx v)

/-- The way along the pointers. -/
theorem Leads.walk {Y Z : Set α} {nx : α → β} {nv : α → α} {t : α → ℝ} (h : Leads G ℓ Y Z nx nv t) (hY : Y.Finite)
    (hℓ : ∀ e ∈ E(G), 0 < ℓ e) {F : Set β} (hF : nx '' Y ⊆ F) (v : α) (hv : v ∈ Y) :
    ∃ x ∈ Z, ∃ p, IsWalk (G.restrict F) v p x ∧ walkLength ℓ p = t v := by
  induction hn : {u ∈ Y | t u < t v}.ncard using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    have h1 : (G.restrict F).IsLink (nx v) v (nv v) := ⟨hF ⟨v, hv, rfl⟩, h.link v hv⟩
    rcases h.mem v hv with h2 | h2
    · have h3 := h.inner v hv h2
      have h4 := hℓ _ (h.link v hv).edge_mem
      obtain ⟨x, hx, p, hp, hp'⟩ := ih _ (by
        rw [← hn]
        refine Set.ncard_lt_ncard ⟨fun u hu => ⟨hu.1, hu.2.trans (by linarith)⟩, fun hs => ?_⟩ (hY.subset fun u hu => hu.1)
        exact lt_irrefl _ (hs ⟨h2, by linarith⟩).2) (nv v) h2 rfl
      exact ⟨x, hx, (nx v, nv v) :: p, ⟨h1, hp⟩, by rw [walkLength_cons, hp', h3]⟩
    · exact ⟨nv v, h2, [(nx v, nv v)], isWalk_single h1, by rw [h.outer v hv h2]; simp [walkLength]⟩

section Core

variable (hG : IsFiniteLoopless G) (hℓ : ∀ e ∈ E(G), 0 < ℓ e) (hXG : X ≤ G)
  (hiso : ∀ x ∈ V(X), ∀ y ∈ V(X), pathDist X ℓ x y = pathDist G ℓ x y) (hXc : IsConn X)
  {μX : Law (Graph α β)} (hμX : μX.All fun T => IsSpanningTree T X) {A : ℝ} (hA0 : 0 ≤ A)
  (hA : ∀ e x y, X.IsLink e x y → μX.E (fun T => pathDist T ℓ x y) ≤ A * ℓ e)
include hG hℓ hXG hiso hXc hμX hA0 hA

set_option linter.unusedSectionVars false in
/-- The random tree of `X` stretches every distance by at most `A` in expectation. -/
theorem core_dist {x y : α} (hx : x ∈ V(X)) (hy : y ∈ V(X)) :
    μX.E (fun T => pathDist T ℓ x y) ≤ A * pathDist G ℓ x y := by
  rw [← hiso x hx y hy]
  have hpos : ∀ T, IsSpanningTree T X → ∀ e ∈ E(T), 0 < ℓ e := fun T hT e he =>
    hℓ e (hXG.edgeSet_mono (hT.1.edgeSet_mono he))
  refine le_mul_pathDist (G := X) (f := fun x y => μX.E fun T => pathDist T ℓ x y) hA0 ?_ ?_ hA (hXc.reach hx hy)
  · intro x hx
    exact Law.E_le_const hμX fun T hT => (pathDist_self (hpos T hT) (hT.2.1 ▸ hx)).le
  · intro x hx y hy z hz
    rw [← Law.E_add]
    refine Law.E_mono hμX fun T hT => ?_
    have h1 := hT.2.2.1
    exact pathDist_triangle (hpos T hT) (h1.reach (hT.2.1 ▸ hx) (hT.2.1 ▸ hy)) (h1.reach (hT.2.1 ▸ hy) (hT.2.1 ▸ hz))

/-- The expected distance of two vertices that have pointers, or lie in `X`, given the distances `a`, `b` to `X`. -/
theorem two_ways {N : Set β} {u v x y : α} {a b : ℝ} (hx : x ∈ V(X)) (hy : y ∈ V(X))
    (hu : ∃ p, IsWalk (G.restrict N) u p x ∧ walkLength ℓ p = a) (hv : ∃ p, IsWalk (G.restrict N) v p y ∧ walkLength ℓ p = b)
    {d : ℝ} (hd : ∃ p, IsWalk G u p v ∧ walkLength ℓ p = d) :
    μX.E (fun T => pathDist (G.restrict (E(T) ∪ N)) ℓ u v) ≤ a + b + A * (a + b + d) := by
  obtain ⟨p, hp, rfl⟩ := hu
  obtain ⟨q, hq, rfl⟩ := hv
  obtain ⟨r, hr, rfl⟩ := hd
  have h1 : pathDist G ℓ x y ≤ walkLength ℓ p + walkLength ℓ q + walkLength ℓ r := by
    obtain ⟨p', hp', h2, -⟩ := (hp.mono Graph.restrict_le).reverse
    have h3 := pathDist_le hℓ ((hp'.append hr).append (hq.mono Graph.restrict_le))
    rw [walkLength_append, walkLength_append, h2] at h3
    linarith
  have h2 := core_dist hG hℓ hXG hiso hXc hμX hA0 hA hx hy
  have h3 : μX.E (fun T => pathDist (G.restrict (E(T) ∪ N)) ℓ u v) ≤
      μX.E fun T => walkLength ℓ p + walkLength ℓ q + pathDist T ℓ x y := by
    refine Law.E_mono hμX fun T hT => ?_
    have hle : T ≤ G.restrict (E(T) ∪ N) := le_restrict (hT.1.trans hXG) Set.subset_union_left
    have hle' : G.restrict N ≤ G.restrict (E(T) ∪ N) := restrict_le_restrict Set.subset_union_right
    have hT' : Reach T x y := hT.2.2.1.reach (hT.2.1 ▸ hx) (hT.2.1 ▸ hy)
    have hp0 := pos_restrict (F := E(T) ∪ N) hℓ
    have hp1 := hp.mono hle'
    have hq1 := hq.mono hle'
    have h4 := pathDist_triangle hp0 ⟨_, hp1⟩ ((hT'.mono hle).trans (Reach.symm ⟨_, hq1⟩))
    have h5 := pathDist_triangle hp0 (hT'.mono hle) (Reach.symm ⟨_, hq1⟩)
    have h6 := pathDist_mono hp0 hle hT'
    have h7 := pathDist_le hp0 hp1
    have h8 := pathDist_le hp0 hq1
    rw [pathDist_comm] at h8
    linarith
  rw [Law.E_add, Law.E_const] at h3
  have := mul_le_mul_of_nonneg_left h1 hA0
  linarith

/-- The pointers of one component `K` of `G - V(X)`. -/
theorem component_law (hKG : K ≤ G) (hK : IsConn K) (hd : Disjoint V(K) V(X)) (hm : ∃ v ∈ V(K), ∃ g, ∃ x ∈ V(X), G.IsLink g v x)
    {M : ℝ} (hM : Str K ℓ M) :
    ∃ μ : Law (Pointers α β), μ.All (fun c => Leads G ℓ V(K) V(X) c.nx c.nv c.t) ∧
      (∀ e x y, K.IsLink e x y → μ.E (fun c => μX.E fun T => pathDist (G.restrict (E(T) ∪ c.nx '' V(K))) ℓ x y) ≤
        (28 * (1 + A) + A) * (M * ℓ e)) ∧
      (∀ e x y, G.IsLink e x y → x ∈ V(K) → y ∈ V(X) →
        μ.E (fun c => μX.E fun T => pathDist (G.restrict (E(T) ∪ c.nx '' V(K))) ℓ x y) ≤ (5 * (1 + A) + A) * ℓ e) := by
  classical
  obtain ⟨g₀, -⟩ : ∃ g : β, True := by obtain ⟨_, _, g, _⟩ := hm; exact ⟨g, trivial⟩
  have : Nonempty β := ⟨g₀⟩
  obtain ⟨ρ, hρ⟩ := hK.1
  have hKf := hG.mono hKG
  have hC : 0 ≤ 28 * (1 + A) + A := by linarith
  -- the graph made of a tree of `X` and the pointers is connected on `V(X) ∪ V(K)`
  have key : ∀ F, IsSpanningTree (K.restrict F) K → ∃ μ : Law (Pointers α β),
      μ.All (fun c => Leads G ℓ V(K) V(X) c.nx c.nv c.t) ∧
      (∀ x ∈ V(K), ∀ y ∈ V(K), μ.E (fun c => μX.E fun T => pathDist (G.restrict (E(T) ∪ c.nx '' V(K))) ℓ x y) ≤
        (28 * (1 + A) + A) * pathDist (K.restrict F) ℓ x y) ∧
      (∀ e x y, G.IsLink e x y → x ∈ V(K) → y ∈ V(X) →
        μ.E (fun c => μX.E fun T => pathDist (G.restrict (E(T) ∪ c.nx '' V(K))) ℓ x y) ≤ (5 * (1 + A) + A) * ℓ e) := by
    intro F hF
    have hSf := hKf.mono hF.1
    obtain ⟨dep, par, pe, hr⟩ := exists_rooting hF.2.2.1 (ρ := ρ) (hF.2.1 ▸ hρ)
    have hsurj := pointer_surj hSf hF.2.2.2 (hF.2.1 ▸ hρ) hr
    have hR : RootedIn G V(K) V(X) ρ dep par pe :=
      ⟨hKf.1, hρ, hd, fun v hv h => ((hr v hv h).1.mono hF.1).mono hKG, fun v hv h => (hr v hv h).1.right_mem,
        fun v hv h => (hr v hv h).2⟩
    obtain ⟨μ, h1, h2, h3⟩ := wired hR hG.2.1 hℓ hm
    have h1' : μ.All (fun c => Leads G ℓ V(K) V(X) c.nx c.nv c.t) :=
      fun ω => ⟨(h1 ω).link, (h1 ω).mem, (h1 ω).pos, (h1 ω).inner, (h1 ω).outer⟩
    have hreach : ∀ c : Pointers α β, Leads G ℓ V(K) V(X) c.nx c.nv c.t → ∀ T, IsSpanningTree T X → ∀ x ∈ V(K), ∀ y ∈ V(K),
        Reach (G.restrict (E(T) ∪ c.nx '' V(K))) x y := by
      intro c hc T hT x hx y hy
      obtain ⟨a, ha, p, hp, -⟩ := hc.walk hKf.1 hℓ (F := E(T) ∪ c.nx '' V(K)) Set.subset_union_right x hx
      obtain ⟨b, hb, q, hq, -⟩ := hc.walk hKf.1 hℓ (F := E(T) ∪ c.nx '' V(K)) Set.subset_union_right y hy
      have h4 : Reach T a b := hT.2.2.1.reach (hT.2.1 ▸ ha) (hT.2.1 ▸ hb)
      exact (Reach.trans ⟨p, hp⟩ (h4.mono (le_restrict (hT.1.trans hXG) Set.subset_union_left))).trans (Reach.symm ⟨q, hq⟩)
    have hedge : ∀ v ∈ V(K), v ≠ ρ → μ.E (fun c => μX.E fun T => pathDist (G.restrict (E(T) ∪ c.nx '' V(K))) ℓ (par v) v) ≤
        (28 * (1 + A) + A) * ℓ (pe v) := by
      intro v hv hvρ
      have hl := hR.link v hv hvρ
      have hl0 := hℓ _ hl.edge_mem
      have hpv := hR.par_mem v hv hvρ
      refine (Law.E_mono h1 (g := fun c => (1 + A) * c.k v + A * ℓ (pe v)) fun c hc => ?_).trans ?_
      · have hc' : Leads G ℓ V(K) V(X) c.nx c.nv c.t := ⟨hc.link, hc.mem, hc.pos, hc.inner, hc.outer⟩
        rcases hc.cost v hv hvρ with ⟨h4, u, hu, h5⟩ | h4
        · refine le_trans (Law.E_le_const μX.all_true (c := ℓ (pe v)) fun T _ => ?_) ?_
          · exact pathDist_link (pos_restrict hℓ) ⟨Or.inr ⟨u, hu, h5⟩, hl.symm⟩
          · rw [h4]; nlinarith
        · obtain ⟨a, ha, hp⟩ := hc'.walk hKf.1 hℓ subset_rfl (par v) hpv
          obtain ⟨b, hb, hq⟩ := hc'.walk hKf.1 hℓ subset_rfl v hv
          have h5 := two_ways hG hℓ hXG hiso hXc hμX hA0 hA ha hb hp hq (d := ℓ (pe v))
            ⟨_, isWalk_single hl.symm, by simp [walkLength]⟩
          rw [h4]; linarith
      · rw [Law.E_add, Law.E_mul, Law.E_const]
        have := mul_le_mul_of_nonneg_left (h2 v hv hvρ) (show 0 ≤ 1 + A by linarith)
        linarith
    refine ⟨μ, h1', fun x hx y hy => ?_, fun e x y hl hx hy => ?_⟩
    · refine le_mul_pathDist (G := K.restrict F)
        (f := fun x y => μ.E fun c => μX.E fun T => pathDist (G.restrict (E(T) ∪ c.nx '' V(K))) ℓ x y) hC ?_ ?_ ?_
        (hF.2.2.1.reach hx hy)
      · intro x hx
        exact Law.E_le_const μ.all_true fun c _ => Law.E_le_const μX.all_true fun T _ =>
          (pathDist_self (pos_restrict hℓ) (hKG.vertexSet_mono hx)).le
      · intro x hx y hy z hz
        rw [← Law.E_add]
        refine Law.E_mono h1' fun c hc => ?_
        rw [← Law.E_add]
        refine Law.E_mono hμX fun T hT => ?_
        exact pathDist_triangle (pos_restrict hℓ) (hreach c hc T hT x hx y hy) (hreach c hc T hT y hy z hz)
      · intro e x y hl
        obtain ⟨v, hv, hvρ, rfl⟩ := hsurj e hl.edge_mem
        rcases hl.eq_and_eq_or_eq_and_eq (hr v hv hvρ).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp_rw [pathDist_comm (x := x)]; exact hedge x hv hvρ
        · exact hedge y hv hvρ
    · refine (Law.E_mono h1' (g := fun c => (1 + A) * c.t x + A * ℓ e) fun c hc => ?_).trans ?_
      · obtain ⟨a, ha, hp⟩ := hc.walk hKf.1 hℓ subset_rfl x hx
        have h5 := two_ways hG hℓ hXG hiso hXc hμX hA0 hA (N := c.nx '' V(K)) ha hy hp
          ⟨[], isWalk_nil (hXG.vertexSet_mono hy), rfl⟩ (d := ℓ e) ⟨_, isWalk_single hl, by simp [walkLength]⟩
        simp only [walkLength, List.map_nil, List.sum_nil] at h5
        linarith
      · rw [Law.E_add, Law.E_mul, Law.E_const]
        have := mul_le_mul_of_nonneg_left (h3 x hx e y hy hl) (show 0 ≤ 1 + A by linarith)
        linarith
  obtain ⟨μS, hS1, hS2⟩ := hM
  have h5 : ∀ F, ∃ μ : Law (Pointers α β), IsSpanningTree (K.restrict F) K →
      μ.All (fun c => Leads G ℓ V(K) V(X) c.nx c.nv c.t) ∧
      (∀ x ∈ V(K), ∀ y ∈ V(K), μ.E (fun c => μX.E fun T => pathDist (G.restrict (E(T) ∪ c.nx '' V(K))) ℓ x y) ≤
        (28 * (1 + A) + A) * pathDist (K.restrict F) ℓ x y) ∧
      (∀ e x y, G.IsLink e x y → x ∈ V(K) → y ∈ V(X) →
        μ.E (fun c => μX.E fun T => pathDist (G.restrict (E(T) ∪ c.nx '' V(K))) ℓ x y) ≤ (5 * (1 + A) + A) * ℓ e) := by
    intro F
    by_cases hF : IsSpanningTree (K.restrict F) K
    · obtain ⟨μ, h⟩ := key F hF; exact ⟨μ, fun _ => h⟩
    · exact ⟨Law.pure ⟨fun _ => g₀, id, 0, 0⟩, fun h => absurd h hF⟩
  choose ν hν using h5
  refine ⟨μS.bind ν, hS1.bind fun F hF => (hν F hF).1, fun e x y hl => ?_, fun e x y hl hx hy => ?_⟩
  · rw [Law.E_bind]
    refine (Law.E_mono hS1 fun F hF => (hν F hF).2.1 x hl.left_mem y hl.right_mem).trans ?_
    rw [Law.E_mul]
    exact mul_le_mul_of_nonneg_left (hS2 e x y hl) hC
  · rw [Law.E_bind]
    exact Law.E_le_const hS1 fun F hF => (hν F hF).2.2 e x y hl hx hy

end Core

/-! ### All components together -/

theorem Law.exists_family {A : Type} [Nonempty A] {ι : Type} {s : Set ι} (hs : s.Finite) (μ : ι → Law A) :
    ∃ ν : Law (ι → A), (∀ i ∈ s, ∀ f : A → ℝ, ν.E (fun a => f (a i)) = (μ i).E f) ∧
      ∀ P : ι → A → Prop, (∀ i ∈ s, (μ i).All (P i)) → ν.All fun a => ∀ i ∈ s, P i (a i) := by
  classical
  have := hs.fintype
  refine ⟨(Law.pi fun i : s => μ i).map fun a i => if h : i ∈ s then a ⟨i, h⟩ else Classical.arbitrary A, ?_, ?_⟩
  · intro i hi f
    rw [Law.E_map]
    simp only [hi, dite_true]
    exact Law.E_pi (fun i : s => μ i) ⟨i, hi⟩ f
  · intro P hP
    refine (Law.all_pi (P := fun i : s => P i) fun i : s => hP i i.2).map fun a h i hi => ?_
    simp only [hi, dite_true]
    exact h ⟨i, hi⟩

/-- The component of the vertex `v` in `H`. -/
def compAt (H : Graph α β) (v : α) : Graph α β := H.induce {u | Reach H v u}

theorem compAt_vertexSet {H : Graph α β} {v : α} : V(compAt H v) = {u | Reach H v u} := rfl

theorem compAt_le {H : Graph α β} {v : α} : compAt H v ≤ H :=
  Graph.induce_le fun _ h => Reach.right_mem h

theorem reach_compAt {H : Graph α β} {v u : α} (h : Reach H v u) : Reach (compAt H v) v u :=
  h.induce_closed (fun _ _ _ hl ha => Reach.trans ha (.of_link hl)) (.refl h.left_mem)

theorem compAt_conn {H : Graph α β} {v : α} (hv : v ∈ V(H)) : IsConn (compAt H v) :=
  isConn_of_center v (.refl hv) fun _ hx => (reach_compAt hx).symm

theorem isComponent_compAt {H : Graph α β} {v : α} (hv : v ∈ V(H)) : IsComponent (compAt H v) H := by
  refine ⟨⟨compAt_le, compAt_conn hv⟩, fun K hK hle => ?_⟩
  have h1 : ∀ u ∈ V(K), Reach H v u := fun u hu => (hK.2.reach (hle.vertexSet_mono (.refl hv)) hu).mono hK.1
  exact ⟨h1, fun e x y hl => ⟨hl.mono hK.1, h1 x hl.left_mem, h1 y hl.right_mem⟩⟩

theorem compAt_eq {H : Graph α β} {v w : α} (h : Reach H v w) : compAt H v = compAt H w := by
  have : {u | Reach H v u} = {u | Reach H w u} := by
    ext u; exact ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩
  unfold compAt; rw [this]

/-- Extension over an isometric subgraph, for laws on finite probability spaces: the first component of the pair is the
given tree of `X`, the second one the tree of `G`. -/
theorem extend (hG : IsFiniteLoopless G) (hGc : IsConn G) (hℓ : ∀ e ∈ E(G), 0 < ℓ e) (hXG : X ≤ G)
    (hiso : ∀ x ∈ V(X), ∀ y ∈ V(X), pathDist X ℓ x y = pathDist G ℓ x y) (hXc : IsConn X)
    {μX : Law (Graph α β)} (hμX : μX.All fun T => IsSpanningTree T X) {A M : ℝ} (hA1 : 1 ≤ A) (hM1 : 1 ≤ M)
    (hA : ∀ e x y, X.IsLink e x y → μX.E (fun T => pathDist T ℓ x y) ≤ A * ℓ e)
    (hM : ∀ F, IsComponent F (G.deleteVerts V(X)) → Str F ℓ M) :
    ∃ μ : Law (Graph α β × Graph α β), (∀ f : Graph α β → ℝ, μ.E (fun a => f a.1) = μX.E f) ∧
      μ.All (fun a => IsSpanningTree a.1 X ∧ IsSpanningTree a.2 G ∧ E(X) ∩ E(a.2) = E(a.1)) ∧
      ∀ e x y, G.IsLink e x y → μ.E (fun a => pathDist a.2 ℓ x y) ≤ 57 * A * M * ℓ e := by
  classical
  have hA0 : 0 ≤ A := by linarith
  obtain ⟨x₀, hx₀⟩ := hXc.1
  set H := G.deleteVerts V(X) with hH
  have hHG : H ≤ G := Graph.deleteVerts_le
  have hHV : ∀ v, v ∈ V(H) ↔ v ∈ V(G) ∧ v ∉ V(X) := fun v => by rw [hH, Graph.vertexSet_deleteVerts]; rfl
  have hHl : ∀ e x y, G.IsLink e x y → x ∉ V(X) → y ∉ V(X) → H.IsLink e x y := fun e x y hl hx hy =>
    (Graph.deleteVerts_isLink _ _).2 ⟨hl, hx, hy⟩
  by_cases hne : Nonempty β
  swap
  · -- without edges `G` has one vertex
    refine ⟨μX.map fun T => (T, G), fun f => by rw [Law.E_map], hμX.map fun T hT => ?_, fun e => (hne ⟨e⟩).elim⟩
    have hE : ∀ S : Set β, S = ∅ := fun S => Set.eq_empty_of_forall_notMem fun e => (hne ⟨e⟩).elim
    refine ⟨hT, ⟨le_rfl, rfl, hGc, ?_⟩, by rw [hE E(T), hE (E(X) ∩ _)]⟩
    have h1 : V(G) = {x₀} := by
      refine Set.eq_singleton_iff_unique_mem.2 ⟨hXG.vertexSet_mono hx₀, fun y hy => ?_⟩
      obtain ⟨p, hp⟩ := hGc.2 y hy x₀ (hXG.vertexSet_mono hx₀)
      cases p with
      | nil => exact hp.2
      | cons a p => exact (hne ⟨a.1⟩).elim
    rw [h1, hE E(G)]; simp
  have hneP : Nonempty (Pointers α β) := ⟨⟨fun _ => hne.some, id, 0, 0⟩⟩
  -- the law of the pointers of the component of `v`
  have hcomp : ∀ v, ∃ μ : Law (Pointers α β), v ∈ V(H) →
      μ.All (fun c => Leads G ℓ V(compAt H v) V(X) c.nx c.nv c.t) ∧
      (∀ e x y, (compAt H v).IsLink e x y →
        μ.E (fun c => μX.E fun T => pathDist (G.restrict (E(T) ∪ c.nx '' V(compAt H v))) ℓ x y) ≤
          (28 * (1 + A) + A) * (M * ℓ e)) ∧
      (∀ e x y, G.IsLink e x y → x ∈ V(compAt H v) → y ∈ V(X) →
        μ.E (fun c => μX.E fun T => pathDist (G.restrict (E(T) ∪ c.nx '' V(compAt H v))) ℓ x y) ≤
          (5 * (1 + A) + A) * ℓ e) := by
    intro v
    by_cases hv : v ∈ V(H)
    · have hsub : ∀ u ∈ V(compAt H v), u ∉ V(X) := fun u hu => ((hHV u).1 (compAt_le.vertexSet_mono hu)).2
      obtain ⟨μ, h⟩ := component_law hG hℓ hXG hiso hXc hμX hA0 hA (compAt_le.trans hHG) (compAt_conn hv)
        (Set.disjoint_left.2 hsub) (by
          obtain ⟨e, a, b, hl, ha, hb⟩ := hGc.exists_exit (W := V(compAt H v)) (hHG.vertexSet_mono hv) (.refl hv)
            (hXG.vertexSet_mono hx₀) (fun h => hsub _ h hx₀)
          refine ⟨a, ha, e, b, ?_, hl⟩
          by_contra hbX
          exact hb (Reach.trans ha (.of_link (hHl e a b hl (hsub a ha) hbX)))) (hM _ (isComponent_compAt hv))
      exact ⟨μ, fun _ => h⟩
    · exact ⟨Law.pure hneP.some, fun h => absurd h hv⟩
  choose ν hν using hcomp
  -- one representative for each component
  have hneα : Nonempty α := ⟨x₀⟩
  let rep : α → α := fun v => Classical.epsilon fun u => Reach H v u
  have hrep : ∀ v ∈ V(H), Reach H v (rep v) := fun v hv => Classical.epsilon_spec (p := fun u => Reach H v u) ⟨v, .refl hv⟩
  have hrep' : ∀ v w, Reach H v w → rep v = rep w := by
    intro v w h
    have : (fun u => Reach H v u) = fun u => Reach H w u := by
      ext u; exact ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩
    simp only [rep, this]
  obtain ⟨π, hπ1, hπ2⟩ := Law.exists_family (hG.mono hHG).1 ν
  have hπ3 := hπ2 (fun v c => Leads G ℓ V(compAt H v) V(X) c.nx c.nv c.t) fun v hv => (hν v hv).1
  let nx : (α → Pointers α β) → α → β := fun a v => (a (rep v)).nx v
  have hnx : ∀ a, ∀ v ∈ V(H), nx a '' V(compAt H v) = (a (rep v)).nx '' V(compAt H (rep v)) := by
    intro a v hv
    rw [← compAt_eq (hrep v hv)]
    refine Set.image_congr fun u hu => ?_
    simp only [nx, hrep' v u hu]
  -- the tree
  have htree : ∀ a, (∀ v ∈ V(H), Leads G ℓ V(compAt H v) V(X) (a v).nx (a v).nv (a v).t) → ∀ T, IsSpanningTree T X →
      IsSpanningTree (G.restrict (E(T) ∪ nx a '' V(H))) G ∧ ∀ v ∈ V(H), nx a v ∉ E(X) := by
    intro a ha T hT
    have h1 : ∀ v ∈ V(H), Leads G ℓ V(compAt H v) V(X) (a (rep v)).nx (a (rep v)).nv (a (rep v)).t := fun v hv => by
      have := ha (rep v) (hrep v hv).right_mem
      rwa [← compAt_eq (hrep v hv)] at this
    refine ⟨isSpanningTree_of_pointers hG (hT.1.trans hXG) hT.2.2.1 hT.2.2.2 ?_ ?_ (nv := fun v => (a (rep v)).nv v)
      (t := fun v => (a (rep v)).t v) (fun v hv => (h1 v hv).link v (.refl hv)) ?_, ?_⟩
    · ext v; rw [hT.2.1, Set.mem_union, hHV]
      have := @hXG.vertexSet_mono v; tauto
    · rw [hT.2.1, Set.disjoint_right]; exact fun v hv => ((hHV v).1 hv).2
    · intro v hv hnv
      have h2 := h1 v hv
      have h3 : (a (rep v)).nv v ∈ V(compAt H v) := by
        rcases h2.mem v (.refl hv) with h | h
        · exact h
        · exact absurd h ((hHV _).1 hnv).2
      have h4 := h2.inner v (.refl hv) h3
      have h5 := hℓ _ (h2.link v (.refl hv)).edge_mem
      rw [← hrep' v _ h3]; linarith
    · intro v hv hX
      obtain ⟨x, y, hxy⟩ := Graph.exists_isLink_of_mem_edgeSet hX
      have hvX := ((hHV v).1 hv).2
      rcases ((h1 v hv).link v (.refl hv)).left_eq_or_eq (hxy.mono hXG) with h | h
      · exact hvX (h ▸ hxy.left_mem)
      · exact hvX (h ▸ hxy.right_mem)
  refine ⟨(μX.prod π).map fun b => (b.1, G.restrict (E(b.1) ∪ nx b.2 '' V(H))), fun f => ?_, ?_, ?_⟩
  · rw [Law.E_map, Law.E_prod]
    simp only [Law.E_const]
  · refine (hμX.prod hπ3).map fun b hb => ?_
    obtain ⟨h1, h2⟩ := htree b.2 hb.2 b.1 hb.1
    refine ⟨hb.1, h1, ?_⟩
    ext e
    rw [Graph.edgeSet_restrict]
    constructor
    · rintro ⟨h3, -, h4 | ⟨v, hv, rfl⟩⟩
      · exact h4
      · exact absurd h3 (h2 v hv)
    · exact fun h3 => ⟨hb.1.1.edgeSet_mono h3, (hb.1.1.trans hXG).edgeSet_mono h3, Or.inl h3⟩
  · intro e x y hl
    have hl0 := hℓ e hl.edge_mem
    have hAM : 1 ≤ A * M := by nlinarith
    rw [Law.E_map, Law.E_prod, Law.E_comm]
    -- edges with an end `x` outside `X`
    have hout : ∀ v ∈ V(H), ∀ x ∈ V(compAt H v), ∀ y ∈ V(compAt H v) ∪ V(X), ∀ C,
        (ν (rep v)).E (fun c => μX.E fun T => pathDist (G.restrict (E(T) ∪ c.nx '' V(compAt H (rep v)))) ℓ x y) ≤ C →
        (π.E fun a => μX.E fun T => pathDist (G.restrict (E(T) ∪ nx a '' V(H))) ℓ x y) ≤ C := by
      intro v hv x hx y hy C hC
      refine le_trans ?_ hC
      rw [← hπ1 _ (hrep v hv).right_mem (fun c => μX.E fun T => pathDist (G.restrict (E(T) ∪ c.nx '' V(compAt H (rep v)))) ℓ x y)]
      refine Law.E_mono hπ3 fun a ha => Law.E_mono hμX fun T hT => ?_
      have hsub : (a (rep v)).nx '' V(compAt H (rep v)) ⊆ nx a '' V(H) := by
        rw [← hnx a v hv]; exact Set.image_mono compAt_le.vertexSet_mono
      refine pathDist_mono (pos_restrict hℓ) (restrict_le_restrict (Set.union_subset_union_right _ hsub)) ?_
      have h1 := ha (rep v) (hrep v hv).right_mem
      have hfin : V(compAt H (rep v)).Finite := (hG.mono (compAt_le.trans hHG)).1
      have h2 : ∀ u ∈ V(compAt H v) ∪ V(X), ∃ z ∈ V(X), Reach (G.restrict (E(T) ∪ (a (rep v)).nx '' V(compAt H (rep v)))) u z := by
        rintro u (hu | hu)
        · obtain ⟨z, hz, p, hp, -⟩ := h1.walk hfin hℓ (F := E(T) ∪ (a (rep v)).nx '' V(compAt H (rep v)))
            Set.subset_union_right u (by rwa [← compAt_eq (hrep v hv)])
          exact ⟨z, hz, p, hp⟩
        · exact ⟨u, hu, .refl (hXG.vertexSet_mono hu)⟩
      obtain ⟨z, hz, h3⟩ := h2 x (Or.inl hx)
      obtain ⟨w, hw, h4⟩ := h2 y hy
      have h5 : Reach T z w := hT.2.2.1.reach (hT.2.1 ▸ hz) (hT.2.1 ▸ hw)
      exact (h3.trans (h5.mono (le_restrict (hT.1.trans hXG) Set.subset_union_left))).trans h4.symm
    have hcross : ∀ x y, G.IsLink e x y → x ∉ V(X) → y ∈ V(X) →
        (π.E fun a => μX.E fun T => pathDist (G.restrict (E(T) ∪ nx a '' V(H))) ℓ x y) ≤ 57 * A * M * ℓ e := by
      intro x y hl hx hy
      have hxH := (hHV x).2 ⟨hl.left_mem, hx⟩
      refine hout x hxH x (.refl hxH) y (Or.inr hy) _
        (((hν _ (hrep x hxH).right_mem).2.2 e x y hl (hrep x hxH).symm hy).trans ?_)
      have : 5 * (1 + A) + A ≤ 57 * A * M := by nlinarith
      exact mul_le_mul_of_nonneg_right this hl0.le
    by_cases hx : x ∈ V(X)
    · by_cases hy : y ∈ V(X)
      · refine Law.E_le_const π.all_true fun a _ => ?_
        refine (Law.E_mono hμX fun T hT => pathDist_mono (pos_restrict hℓ)
          (le_restrict (hT.1.trans hXG) Set.subset_union_left) (hT.2.2.1.reach (hT.2.1 ▸ hx) (hT.2.1 ▸ hy))).trans ?_
        refine (core_dist hG hℓ hXG hiso hXc hμX hA0 hA hx hy).trans ?_
        have h1 := mul_le_mul_of_nonneg_left (pathDist_link hℓ hl) hA0
        have h2 : A * ℓ e ≤ 57 * A * M * ℓ e := mul_le_mul_of_nonneg_right (by nlinarith) hl0.le
        linarith
      · simp_rw [pathDist_comm (x := x)]
        exact hcross y x hl.symm hy hx
    · by_cases hy : y ∈ V(X)
      · exact hcross x y hl hx hy
      · have hxH := (hHV x).2 ⟨hl.left_mem, hx⟩
        have hlH := hHl e x y hl hx hy
        have hr := hrep x hxH
        refine hout x hxH x (.refl hxH) y (Or.inl (.of_link hlH)) _
          (((hν _ hr.right_mem).2.1 e x y ⟨hlH, hr.symm, hr.symm.trans (.of_link hlH)⟩).trans ?_)
        have : (28 * (1 + A) + A) * M ≤ 57 * A * M := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        nlinarith

end SpanningTreesIsometricSubgraphsNetwork
