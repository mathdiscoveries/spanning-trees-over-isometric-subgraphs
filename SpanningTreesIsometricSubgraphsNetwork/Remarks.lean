/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import SpanningTreesIsometricSubgraphsNetwork.Prices
public import SpanningTreesIsometricSubgraphsNetwork.Ladders

/-!
# Side statements of the written proof

Statements of the written proof on which no compared theorem depends: the first instance of Lemma 8.6, the inclusion `𝒢_r ⊆ 𝒫_r` with its
consequence for the decorated ladders, Remark 9.8 on the excluded case, the remark after Proposition 3.3 that every terminal path is
the only shortest one for suitable positive lengths, the part of Lemma 9.5 (i) that says that no protected interval is an atom, the values of
`λ`, of `d` and of the routing ratio in the degenerate cases, the remark in Corollary 6.2 on real bounds for the pathwidth, and the remark before
Lemma 8.3 on linear estimators that are not exact.
-/

@[expose] public section

open scoped Graph

noncomputable section

namespace SpanningTreesIsometricSubgraphsNetwork

variable {α β : Type} {G : Graph α β}

/-! ### Shortest terminal paths -/

theorem path_unique {x y : α} : ∀ {p q : List (β × α)}, IsPath G x p y → IsPath G x q y → (∀ a ∈ q, a.1 ∈ p.map Prod.fst) → q = p
  | [], [], _, _, _ => rfl
  | [], a :: q, _, _, h => by simpa using h a List.mem_cons_self
  | a :: p, [], hp, hq, _ => by
    obtain rfl := hq.1.2
    have h1 := hp.2
    rw [walkSupport_cons] at h1
    exact absurd hp.tail.1.end_mem_walkSupport (List.nodup_cons.1 h1).1
  | a :: p, b :: q, hp, hq, h => by
    have h1 := hp.2
    have h2 := hq.2
    rw [walkSupport_cons] at h1 h2
    have hnot : ∀ {r : List (β × α)} {z}, IsWalk G z r y → x ∉ walkSupport z r → ∀ {e w}, G.IsLink e x w → e ∉ r.map Prod.fst := by
      intro r z hr hx e w he hmem
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hmem
      obtain ⟨p₁, p₂, rfl⟩ := List.append_of_mem hc
      have h3 : ∀ {u}, IsWalk G u (p₁ ++ c :: p₂) y → ∃ v ∈ walkSupport u (p₁ ++ c :: p₂), G.IsLink c.1 v c.2 := by
        clear hc hmem hx hr h h1 h2 hp hq
        induction p₁ with
        | nil => exact fun h => ⟨_, start_mem_walkSupport, h.1⟩
        | cons d p₁ ih =>
          intro u hu
          obtain ⟨v, hv, hl⟩ := ih hu.2
          exact ⟨v, by rw [List.cons_append, walkSupport_cons]; exact List.mem_cons_of_mem _ hv, hl⟩
      obtain ⟨v, hv, hl⟩ := h3 hr
      rcases he.eq_and_eq_or_eq_and_eq hl with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact hx hv
      · exact hx (mem_walkSupport.2 (Or.inr ⟨c, hc, rfl⟩))
    have e1 : b.1 = a.1 := by
      have h3 := h b List.mem_cons_self
      rw [List.map_cons, List.mem_cons] at h3
      exact h3.resolve_right (hnot hp.tail.1 (List.nodup_cons.1 h1).1 hq.1.1)
    have e2 : b.2 = a.2 := by
      have h3 := hq.1.1
      rw [e1] at h3
      exact h3.right_unique hp.1.1
    obtain rfl : b = a := Prod.ext e1 e2
    rw [path_unique hp.tail hq.tail fun c hc => ?_]
    have h3 := h c (List.mem_cons_of_mem _ hc)
    rw [List.map_cons, List.mem_cons] at h3
    exact h3.resolve_left fun h4 => hnot hq.tail.1 (List.nodup_cons.1 h2).1 hq.1.1 (h4 ▸ List.mem_map_of_mem hc)

/-- The remark after Proposition 3.3. -/
theorem exists_unique_shortest {x y : α} {p : List (β × α)} (hp : IsPath G x p y) :
    ∃ ℓ : β → ℝ, (∀ e, 0 < ℓ e) ∧ ∀ q, IsPath G x q y → q ≠ p → walkLength ℓ p < walkLength ℓ q := by
  classical
  let ℓ : β → ℝ := fun e => if e ∈ p.map Prod.fst then 1 else p.length + 1
  have h0 : ∀ e, 0 < ℓ e := fun e => by simp only [ℓ]; split_ifs <;> positivity
  have h1 : walkLength ℓ p = p.length := by
    rw [walkLength, List.map_congr_left (g := fun _ => (1 : ℝ)) fun a ha => ite_eq_left (List.mem_map_of_mem ha)]
    simp
  refine ⟨ℓ, h0, fun q hq hne => ?_⟩
  obtain ⟨a, ha, h2⟩ : ∃ a ∈ q, a.1 ∉ p.map Prod.fst := by
    by_contra h2
    push Not at h2
    exact hne (path_unique hp hq h2)
  have h3 : ℓ a.1 ≤ walkLength ℓ q :=
    List.single_le_sum (l := q.map fun a => ℓ a.1) (fun r hr => by obtain ⟨b, -, rfl⟩ := List.mem_map.1 hr; exact (h0 _).le) _
      (List.mem_map_of_mem (f := fun a => ℓ a.1) ha)
  have h4 : ℓ a.1 = p.length + 1 := ite_eq_right h2
  rw [h1]; linarith

/-! ### Apex classes and path deletion -/

/-- A single vertex is a path; this is the remark before Proposition 6.4. -/
theorem apex_subset_pathDeletion : ∀ (r : ℕ) {α β : Type} {G : Graph α β}, apexClass r G → pathDeletionClass r G
  | 0, _, _, _, h => h
  | r + 1, _, _, G, h => ⟨h.1, fun B hB => by
      obtain ⟨v, hv, h1⟩ := h.2 B hB
      refine Or.inr ⟨v, [], v, ⟨⟨hv, rfl⟩, by simp [walkSupport]⟩, ?_⟩
      simp only [walkSupport, List.map_nil, List.mem_singleton, Set.ofPred_eq_eq_singleton]
      exact apex_subset_pathDeletion r h1⟩

/-- The last sentence of Proposition 6.4 (iii), for the classes `𝒢_r`. -/
theorem ladder_not_apex {r h : ℕ} (hr : 3 * r ≤ h) : ¬ apexClass r (decoratedLadder h) := fun h1 =>
  (decorated_ladders h).2.2.2 r hr (apex_subset_pathDeletion r h1)

/-! ### The excluded case -/

/-- Remark 9.8. -/
theorem excluded_case {W : Type} [IsEmpty W] {J : SimpleGraph W} {CC : GraphClass} (hE : ∀ (α β : Type) (G : Graph α β), CC G → E(G) = ∅)
    (I : RecoveryInstance) : ¬ (CC (simplification I.atomicGraph) ∧ I.crossingGraph.IsContained J) := by
  rintro ⟨h1, ⟨f⟩⟩
  have h2 : ∀ e ∈ I.guarded, e = (0, Fin.last I.n) := fun e he => by
    by_contra h; exact isEmptyElim (f.toHom ⟨e, he, h⟩)
  have h3 : ∀ r : Fin I.n, cv I r.castSucc = cv I r.succ := fun r => by
    by_contra h
    have h4 := (link_hs h).edge_mem
    rw [hE _ _ _ h1] at h4; exact h4
  have hn := I.two_le
  have h5 : comp I ⟨0, by omega⟩ = comp I ⟨1, by omega⟩ := congrArg Subtype.val (h3 ⟨0, by omega⟩)
  obtain ⟨p⟩ := (SimpleGraph.ConnectedComponent.eq.1 h5).symm
  cases p with
  | cons ha _ =>
    rcases (intervalGraph_adj.1 ha).2 with h6 | h6
    · exact absurd (congrArg (fun e => (e.1 : ℕ)) (h2 _ h6)) (by simp)
    · have := congrArg (fun e => (e.2 : ℕ)) (h2 _ h6)
      simp at this; omega

/-- The last part of Remark 9.8: in this case the price is `0`, and the lower bound in (V) fails. -/
theorem excluded_price {W : Type} [IsEmpty W] {J : SimpleGraph W} {CC : GraphClass} (hE : ∀ (α β : Type) (G : Graph α β), CC G → E(G) = ∅) :
    crossingPrice CC J = 0 :=
  max_eq_left (iSup₂_le fun I hI => absurd hI (excluded_case hE I))

/-! ### The first instance of Lemma 8.6 -/

theorem covering_walk (hG : IsFiniteLoopless G) (hc : IsConn G) {c : α} (hcV : c ∈ V(G)) :
    ∃ p, IsWalk G c p c ∧ ∀ e ∈ E(G), e ∈ p.map Prod.fst := by
  classical
  have key : ∀ F : Finset β, (F : Set β) ⊆ E(G) → ∃ p, IsWalk G c p c ∧ ∀ e ∈ F, e ∈ p.map Prod.fst := by
    intro F
    induction F using Finset.induction_on with
    | empty => exact fun _ => ⟨[], ⟨hcV, rfl⟩, by simp⟩
    | insert e F _ ih =>
      intro hF
      rw [Finset.coe_insert, Set.insert_subset_iff] at hF
      obtain ⟨p, hp, h1⟩ := ih hF.2
      obtain ⟨x, y, hl⟩ := Graph.exists_isLink_of_mem_edgeSet hF.1
      obtain ⟨q, hq⟩ := hc.reach hcV hl.left_mem
      obtain ⟨q', hq', -⟩ := hq.reverse
      have h2 : IsWalk G x [(e, y), (e, x)] x := ⟨hl, hl.symm, hl.left_mem, rfl⟩
      refine ⟨p ++ (q ++ ([(e, y), (e, x)] ++ q')), hp.append (hq.append (h2.append hq')), fun f hf => ?_⟩
      rcases Finset.mem_insert.1 hf with rfl | hf
      · simp
      · rw [List.map_append]; exact List.mem_append_left _ (h1 f hf)
  obtain ⟨p, hp, h1⟩ := key hG.2.1.toFinset (by simp)
  exact ⟨p, hp, fun e he => h1 e (by simpa using he)⟩

theorem word_uprop_two {X : Type} {n : ℕ} {w : Fin (n + 1) → X} {hn : 2 ≤ n} {hw : w 0 = w (Fin.last n)} : UProp (wordInstance w hn hw) 2 := by
  classical
  refine uprop_of_potential mk_unit ?_
  change ∀ ξ : Fin (n + 1) × Fin (n + 1) → ℝ, (∀ e ∈ wordB w, |ξ e| ≤ 1) → ∃ φ : Fin (n + 1) → ℝ, (∀ e ∈ wordB w, φ e.2 - φ e.1 = ξ e) ∧ ∀ r : Fin n, |φ r.succ - φ r.castSucc| ≤ 2
  intro ξ hξ
  let φ : Fin (n + 1) → ℝ := fun j => if fst w j = j then 0 else ξ (fst w j, j)
  have hall : ∀ i, |φ i| ≤ 1 := fun i => by
    simp only [φ]
    split_ifs with h
    · simp
    · exact hξ _ ((mem_wordB w).2 ⟨lt_of_le_of_ne (fst_le w rfl) h, rfl⟩)
  refine ⟨φ, fun e he => ?_, fun r => (abs_sub _ _).trans (by linarith [hall r.succ, hall r.castSucc])⟩
  obtain ⟨h1, h2⟩ := (mem_wordB w).1 he
  have h3 : fst w e.1 = e.1 := by rw [h2]; exact fst_congr w (fst_letter w _)
  have h4 : fst w e.2 ≠ e.2 := by rw [← h2]; exact h1.ne
  simp only [φ]
  rw [ite_eq_left h3, ite_eq_right h4, ← h2, sub_zero]

/-- The first instance of Lemma 8.6. That `H^s` is the given graph is said by a subdivision in which every path has one edge. -/
theorem walk_instance_simple (hG : IsFiniteLoopless G) (hS : G.Simple) (hc : IsConn G) (he : E(G).Nonempty) :
    ∃ I : RecoveryInstance, I.IsUnitWidth ∧ I.IsAtomicOrGuarded ∧ UProp I 2 ∧ (∃ D : SubData (hs I) G, ∀ e, D.m e = 1) ∧
      ((projectionNorm G (fun _ => 1) / 4 : ℝ) : EReal) ≤ I.price := by
  classical
  obtain ⟨e₀, he₀⟩ := he
  obtain ⟨c, c', hcc⟩ := Graph.exists_isLink_of_mem_edgeSet he₀
  obtain ⟨p, hp, hall⟩ := covering_walk hG hc hcc.left_mem
  have hL := hG.2.2
  have hlen : 2 ≤ p.length := by
    have h1 := hall e₀ he₀
    match p, hp, h1 with
    | [], _, h => simp at h
    | [a], hp, _ => exact absurd rfl (hp.2.2 ▸ hp.1 : G.IsLink a.1 c c).ne
    | _ :: _ :: _, _, _ => simp
  let w : Fin (p.length + 1) → α := fun i => stop c p i
  have hw0 : w 0 = w (Fin.last _) := ((stop_zero c p).trans (stop_length c p hp).symm : stop c p 0 = stop c p p.length)
  let I := wordInstance w hlen hw0
  have hstep : ∀ r : Fin p.length, G.IsLink p[r].1 (w r.castSucc) (w r.succ) := fun r => stop_link hp r.2
  have hocc : ∀ {e x y}, G.IsLink e x y → ∃ r : Fin p.length, (x = w r.castSucc ∧ y = w r.succ) ∨ (x = w r.succ ∧ y = w r.castSucc) := by
    intro e x y hl
    obtain ⟨a, ha, h1⟩ := List.mem_map.1 (hall e hl.edge_mem)
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
    have h2 := hstep ⟨i, hi⟩
    change G.IsLink p[i].1 _ _ at h2
    rw [h1] at h2
    exact ⟨⟨i, hi⟩, hl.eq_and_eq_or_eq_and_eq h2⟩
  have hpos : ∀ z : V(G), ∃ i, w i = z := fun ⟨z, hz⟩ => by
    obtain ⟨e, z', hl⟩ : ∃ e z', G.IsLink e z z' := by
      by_cases h : z = c
      · exact ⟨e₀, c', h ▸ hcc⟩
      · obtain ⟨e, a, b, h1, h2, -⟩ := hc.exists_exit hz (Set.mem_singleton z) hcc.left_mem (fun h' => h (Set.mem_singleton_iff.1 h').symm)
        exact ⟨e, b, Set.mem_singleton_iff.1 h2 ▸ h1⟩
    obtain ⟨r, ⟨h, -⟩ | ⟨h, -⟩⟩ := hocc hl
    exacts [⟨_, h.symm⟩, ⟨_, h.symm⟩]
  choose q hq using hpos
  let K : V(G) → V(I.atomicGraph) := fun z => cv I (q z)
  have hK : ∀ (z : V(G)) i, w i = z → K z = cv I i := fun z i h => Subtype.ext (word_comp.2 ((hq z).trans h.symm))
  have hKinj : Function.Injective K := fun z z' h => by
    have := (word_comp (w := w) (hn := hlen) (hw := hw0)).1 (congrArg Subtype.val h)
    exact Subtype.ext ((hq z).symm.trans (this.trans (hq z')))
  have hlink : ∀ {e} {x y : V(G)}, G.IsLink e x y → (hs I).IsLink s(K x, K y) (K x) (K y) := fun {e x y} hl => by
    have hne : K x ≠ K y := fun h => hl.ne (congrArg Subtype.val (hKinj h))
    obtain ⟨r, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hocc hl
    · have e1 := hK x _ h1.symm
      have e2 := hK y _ h2.symm
      rw [e1, e2] at hne ⊢
      exact link_hs (I := I) (r := r) hne
    · have e1 := hK x _ h1.symm
      have e2 := hK y _ h2.symm
      rw [e1, e2] at hne ⊢
      rw [Sym2.eq_swap]
      exact (link_hs (I := I) (r := r) hne.symm).symm
  have hends : ∀ e : E(G), ∃ x y : V(G), G.IsLink e x y := fun e => by
    obtain ⟨a, b, h⟩ := Graph.exists_isLink_of_mem_edgeSet e.2
    exact ⟨⟨a, h.left_mem⟩, ⟨b, h.right_mem⟩, h⟩
  choose x y hl using hends
  have D : ∃ D : SubData (hs I) G, ∀ e, D.m e = 1 := by
    refine ⟨⟨K, fun _ => 1, x, y, fun e j => if j = 0 then K (x e) else K (y e), fun e _ => s(K (x e), K (y e)), hKinj, fun z => trivial, hl,
      fun _ => one_pos, fun e => rfl, fun e => rfl, fun e j => ?_, fun e j h1 h2 => by omega, fun e f i j h1 h2 => by omega, fun e f i j h => ?_, ?_, ?_⟩, fun _ => rfl⟩
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      exact hlink (hl e)
    · obtain rfl : e = f := by
        rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have h3 := hl f
          rw [← hKinj h1, ← hKinj h2] at h3
          exact Subtype.ext ((hl e).eq h3)
        · have h3 := (hl f).symm
          rw [← hKinj h1, ← hKinj h2] at h3
          exact Subtype.ext ((hl e).eq h3)
      rw [Subsingleton.elim i j]
    · intro u _
      obtain ⟨i, rfl⟩ := cv_surj u
      have h1 : w i ∈ V(G) := hp.support_mem (by
        have h2 : (i : ℕ) < (walkSupport c p).length := by rw [length_support]; exact i.2
        change stop c p i ∈ _
        rw [stop_eq _ _ h2]; exact List.getElem_mem _)
      exact Or.inl ⟨⟨w i, h1⟩, (hK ⟨w i, h1⟩ i rfl).symm⟩
    · intro a ha
      obtain ⟨u, v, huv⟩ := Graph.exists_isLink_of_mem_edgeSet ha
      obtain ⟨rfl, -, r, hr⟩ := hs_link huv
      have h1 := hstep r
      let e : E(G) := ⟨_, h1.edge_mem⟩
      refine ⟨e, 0, ?_⟩
      have h2 : s(u, v) = s(cv I r.castSucc, cv I r.succ) := by
        rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Sym2.eq_swap
      rw [h2]
      rcases (hl e).eq_and_eq_or_eq_and_eq h1 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · rw [hK _ _ h3.symm, hK _ _ h4.symm]; rfl
      · rw [hK _ _ h3.symm, hK _ _ h4.symm]; exact Sym2.eq_swap
  refine ⟨I, mk_unit, mk_atomic, word_uprop_two, D, ?_⟩
  obtain ⟨D, hD⟩ := D
  obtain ⟨tl, hd, ho⟩ := exists_orientation G
  obtain ⟨tl', hd', ho'⟩ := exists_orientation (hs I)
  have hE : E(G).Nonempty := ⟨e₀, he₀⟩
  have : Fintype E(G) := hG.2.1.fintype
  have h4 := price_ge (I := I) mk_unit mk_atomic mk_atoms word_uprop_two (m := projectionNorm G fun _ => 1) (fun c hP => ?_)
    (zero_le_one.trans (one_le_projectionNorm hL hE (fun _ _ => one_pos) ))
  · refine le_trans (EReal.coe_le_coe_iff.2 (le_of_eq ?_)) h4
    norm_num
  · have hc0 := hP.nonneg ⟨0, by have := I.two_le; omega⟩
    have h6 := D.proj_down ho ho' hc0 ((proj_simple ho' hc0).1 hP)
    refine (projectionNorm_le_iff hL hE (fun _ _ => one_pos) ho).2 ?_
    have h7 : eLen G (fun _ => (1 : ℝ)) = fun e => (D.m e : ℝ) := funext fun e => by simp [eLen, hD]
    rw [h7]; exact h6

/-! ### The nested words -/

/-- Lemma 9.5 (i): no protected interval is an atom. -/
theorem nested_no_atom {h : ℕ} (hh : 1 ≤ h) (e : Fin (6 ^ h + 1) × Fin (6 ^ h + 1)) (he : e ∈ (nested h hh).guarded) :
    (e.2 : ℕ) ≠ e.1 + 1 := by
  have h6 : 6 ≤ 6 ^ h := le_trans (by norm_num) (Nat.pow_le_pow_right (n := 6) (by norm_num) hh)
  rcases mem_nestedB.1 (show e ∈ nestedB h from he) with rfl | ⟨t, k, -, -, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · simp only [Fin.val_last, Fin.val_zero]; omega
  all_goals
    have : 1 ≤ 6 ^ t := Nat.one_le_pow _ _ (by norm_num)
    rw [h1, h2]; intro h3; simp only [Nat.mul_add] at h3; omega

/-! ### Conventions for graphs whose edges are all loops, and for graphs with one vertex -/

/-- The convention before Lemma 7.1: if every edge is a loop, then the zero map is the only projection onto the gradient space, and
`λ(G, ℓ) = 0`. This includes the graphs without edges. -/
theorem projection_loops (hl : ∀ e x y, G.IsLink e x y → x = y) {tl hd : E(G) → α} (ho : IsOrientation G tl hd) (ℓ : β → ℝ) :
    (∀ P, IsGradientProjection tl hd P ↔ P = 0) ∧ projectionNorm G ℓ = 0 := by
  have key : ∀ {tl hd : E(G) → α}, IsOrientation G tl hd → ∀ P, IsGradientProjection tl hd P ↔ P = 0 := by
    intro tl hd ho P
    have hW : gradientSpace tl hd = ⊥ := by
      rw [gradientSpace_eq, eq_bot_iff]
      rintro x ⟨p, hp⟩
      refine (Submodule.mem_bot ℝ).2 (funext fun e => ?_)
      rw [hp e, hl _ _ _ (ho e), sub_self]; rfl
    rw [IsGradientProjection, hW, LinearMap.range_eq_bot]
    exact ⟨fun h => h.2, fun h => ⟨by rw [h, LinearMap.comp_zero], h⟩⟩
  have hnorm : operatorNorm ℓ (0 : (E(G) → ℝ) →ₗ[ℝ] (E(G) → ℝ)) = 0 := by
    refine IsLeast.csInf_eq ⟨⟨le_rfl, fun x => ?_⟩, fun c hc => hc.1⟩
    simp [maxNorm]
  refine ⟨key ho, ?_⟩
  have hset : {r : ℝ | ∃ tl hd, IsOrientation G tl hd ∧ ∃ P, IsGradientProjection tl hd P ∧ r = operatorNorm ℓ P} = {0} := by
    ext r
    constructor
    · rintro ⟨tl, hd, ho, P, hP, rfl⟩
      rw [(key ho P).1 hP, hnorm]; rfl
    · rintro rfl
      exact ⟨tl, hd, ho, 0, (key ho 0).2 rfl, hnorm.symm⟩
  rw [projectionNorm, hset, csInf_singleton]

/-- The remark in the proof of Proposition 7.6: if every edge is a loop, then `d(G) = 0`. -/
theorem height_loops (hl : ∀ e x y, G.IsLink e x y → x = y) : diamondHeight G = 0 := by
  refine le_antisymm (iSup₂_le fun h hh => ?_) (le_iSup₂_of_le 0 (.inl rfl) (by simp))
  rcases hh with rfl | ⟨-, S, φ, -, -, -, h1⟩
  · simp
  · exfalso
    have h2 := diamond_link (h := h) (w := List.replicate h (false, false)) (by simp)
    obtain ⟨x, -, y, -, h3, h4⟩ := h1 ⟨_, h2.edge_mem⟩ _ _ h2
    rw [h3] at h4
    obtain ⟨h5, e, h6⟩ := (SimpleGraph.mem_edgeSet _).1 h4
    exact h5 (Subtype.ext (hl e _ _ h6))

/-- The last case in the proof of Lemma 7.2: for a graph with one vertex the zero map is the only routing, and its ratio is `0`. -/
theorem routing_one_vertex [Fintype V(G)] [Fintype E(G)] [Subsingleton V(G)] {tl hd : E(G) → α} (ℓ : β → ℝ)
    (Q : zeroSumDemands G →ₗ[ℝ] (E(G) → ℝ)) : (IsLinearRouting tl hd Q ↔ Q = 0) ∧ routingRatio ℓ tl hd Q = 0 := by
  have hb : ∀ b : zeroSumDemands G, b = 0 := fun b => Subtype.ext (funext fun v => by
    have h1 := mem_demands.1 b.2
    rwa [Fintype.sum_eq_single v fun w hw => absurd (Subsingleton.elim w v) hw] at h1)
  have hQ : Q = 0 := LinearMap.ext fun b => by rw [hb b, map_zero, map_zero]
  refine ⟨⟨fun _ => hQ, fun _ b => ?_⟩, ?_⟩
  · rw [hb b, map_zero, Matrix.mulVec_zero]; rfl
  · have : {r : ℝ | ∃ b : zeroSumDemands G, b ≠ 0 ∧ r = sumNorm ℓ (Q b) / routingCost ℓ tl hd b} = ∅ :=
      Set.eq_empty_of_forall_notMem fun r ⟨b, h, _⟩ => h (hb b)
    rw [routingRatio, this, Real.sSup_empty]

/-! ### Real bounds on the pathwidth -/

/-- The remark in Corollary 6.2 on real numbers `p`. -/
theorem pathwidth_real (hG : IsFiniteLoopless G) (hc : IsConn G) (he : E(G).Nonempty) {p : ℝ} (hp : 1 ≤ p) (hw : (pathwidth G : ℝ) ≤ p) :
    treeStretchSup G ≤ (((24003 : ℝ) ^ (p - 1) : ℝ) : EReal) := by
  have h1 : 1 ≤ ⌊p⌋₊ := Nat.le_floor (by exact_mod_cast hp)
  refine (((bounded_pathwidth G hG).2.2 _ h1 (Nat.le_floor hw)).2.2 hc he).1.trans ?_
  have h2 : (24003 : EReal) ^ (⌊p⌋₊ - 1) = (((24003 : ℝ) ^ (⌊p⌋₊ - 1) : ℝ) : EReal) := by rw [coe_pow']; rfl
  rw [h2, ← Real.rpow_natCast]
  refine EReal.coe_le_coe_iff.2 (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  rw [Nat.cast_sub h1, Nat.cast_one]
  linarith [Nat.floor_le (zero_le_one.trans hp)]

/-! ### Linear estimators that are not exact -/

/-- The remark before Lemma 8.3: the worst-case error of a linear estimator that is not exact on noiseless observations is infinite. -/
theorem worstError_not_exact (I : RecoveryInstance) (z : (I.reports → ℝ) →ₗ[ℝ] (Fin I.n → ℝ)) (h : ¬ ∀ q, z (I.observe q 0) = q) :
    I.worstError z = ⊤ := by
  push Not at h
  obtain ⟨q, hq⟩ := h
  obtain ⟨r, hr⟩ := Function.ne_iff.1 hq
  have hd : 0 < |z (I.observe q 0) r - q r| := abs_pos.2 (sub_ne_zero.2 hr)
  refine (EReal.eq_top_iff_forall_lt _).2 fun c => ?_
  obtain ⟨t, ht⟩ := exists_gt (|c| / |z (I.observe q 0) r - q r|)
  have ht0 : 0 ≤ t := (div_nonneg (abs_nonneg c) hd.le).trans ht.le
  have hobs : I.observe (t • q) 0 = t • I.observe q 0 := funext fun e => by
    simp [RecoveryInstance.observe, intervalSum, Finset.mul_sum]
  have h0 : I.IsNoise 0 := fun e => by simpa using (I.width_pos e e.2).le
  refine lt_of_lt_of_le ?_ (le_iSup_of_le (t • q) (le_iSup_of_le 0 (le_iSup_of_le h0 (le_iSup_of_le r le_rfl))))
  refine EReal.coe_lt_coe_iff.2 ?_
  rw [hobs, map_smul, Pi.smul_apply, Pi.smul_apply, ← smul_sub, smul_eq_mul, abs_mul, abs_of_nonneg ht0]
  exact (le_abs_self c).trans_lt ((div_lt_iff₀ hd).1 ht)

end SpanningTreesIsometricSubgraphsNetwork
