/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import SpanningTreesIsometricSubgraphsNetwork.AddressWords
public import SpanningTreesIsometricSubgraphsNetwork.ProjectionMinors

/-!
# The lower bound for diamonds

Lemma 7.4 and Proposition 7.6 of the written proof. For unit lengths every projection onto the gradient space of the diamond `D_h`
has norm at least `(h - 1) / 2` (`diamond_proj_lower`). Since a bound for all lengths passes to connected minors, `λ*(G)` is at least
`(1 + d(G)) / 4` for every finite connected loopless graph `G` with an edge, and random spanning trees give `λ*(G) ≤ τ*(G)`
(`diamond_projection_stretch`).
-/

@[expose] public section

open scoped Graph

noncomputable section

namespace SpanningTreesIsometricSubgraphsNetwork

/-- The edge of `D_h` with the address `w`. -/
theorem diamond_link {h : ℕ} {w : List (Bool × Bool)} (hw : w.length = h) :
    (diamond h).IsLink s(diamondStart w, diamondStop w) (diamondStart w) (diamondStop w) := hw ▸ isLink_diamond w

theorem diamond_address {h : ℕ} {e : Sym2 DiamondVertex} (he : e ∈ E(diamond h)) :
    ∃ w : List (Bool × Bool), w.length = h ∧ e = s(diamondStart w, diamondStop w) := by
  obtain ⟨x, y, hl⟩ := Graph.exists_isLink_of_mem_edgeSet he
  obtain ⟨⟨h1, h2⟩, -, -⟩ := hl
  subst h1
  rw [SimpleGraph.mem_edgeSet, SimpleGraph.fromRel_adj] at h2
  rcases h2.2 with ⟨w, hw, rfl, rfl⟩ | ⟨w, hw, rfl, rfl⟩
  · exact ⟨w, hw, rfl⟩
  · exact ⟨w, hw, Sym2.eq_swap⟩

theorem diamond_finite (h : ℕ) : IsFiniteLoopless (diamond h) := by
  refine ⟨?_, ?_, (diamond_simple h).toLoopless⟩
  · have h1 : ((fun a : List (Bool × Bool) × Bool => DiamondVertex.mid a.1 a.2) '' ({w | w.length < h} ×ˢ Set.univ)).Finite :=
      ((List.finite_length_lt _ h).prod Set.finite_univ).image _
    refine ((Set.toFinite {DiamondVertex.source, .sink}).union h1).subset fun v hv => ?_
    rcases mem_diamond.1 hv with rfl | rfl | ⟨w, b, hw, rfl⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr ⟨(w, b), ⟨hw, trivial⟩, rfl⟩
  · refine ((List.finite_length_eq _ h).image fun w : List (Bool × Bool) => s(diamondStart w, diamondStop w)).subset fun e he => ?_
    obtain ⟨w, hw, rfl⟩ := diamond_address he
    exact ⟨w, hw, rfl⟩

theorem diamond_reach {h : ℕ} : ∀ (n : ℕ) (w : List (Bool × Bool)), w.length + n = h → Reach (diamond h) (diamondStart w) (diamondStop w)
  | 0, w, hw => Reach.of_link (diamond_link hw)
  | n + 1, w, hw => (diamond_reach n ((true, false) :: w) (by rw [List.length_cons]; omega)).trans
      (diamond_reach n ((true, true) :: w) (by rw [List.length_cons]; omega))

theorem diamond_conn (h : ℕ) : IsConn (diamond h) := by
  have h0 : DiamondVertex.source ∈ V(diamond h) := mem_diamond.2 (Or.inl rfl)
  have h1 : ∀ w : List (Bool × Bool), w.length ≤ h → Reach (diamond h) .source (diamondStart w) := by
    intro w
    induction w with
    | nil => exact fun _ => Reach.refl h0
    | cons a w ih =>
      intro hw
      rw [List.length_cons] at hw
      obtain ⟨b, i⟩ := a
      cases i with
      | false => exact ih (by omega)
      | true => exact (ih (by omega)).trans (diamond_reach (h - w.length - 1) ((b, false) :: w) (by rw [List.length_cons]; omega))
  refine isConn_of_center _ h0 fun v hv => Reach.symm ?_
  rcases mem_diamond.1 hv with rfl | rfl | ⟨w, b, hw, rfl⟩
  · exact Reach.refl h0
  · exact diamond_reach h [] (by simp)
  · exact h1 ((b, true) :: w) hw

/-- The drops of a potential along parallel branches of a diamond are equal. -/
theorem diamond_bl (φ : DiamondVertex → ℝ) : ∀ (t : ℕ) (w : List (Bool × Bool)),
    ws (fun w => φ (diamondStop w) - φ (diamondStart w)) t w = 2 ^ t * (φ (diamondStop w) - φ (diamondStart w)) ∧
      Bl (fun w => φ (diamondStop w) - φ (diamondStart w)) t w
  | 0, w => ⟨by simp [ws], trivial⟩
  | t + 1, w => by
    have h : ∀ l, ws (fun w => φ (diamondStop w) - φ (diamondStart w)) t ((l, false) :: w) +
        ws (fun w => φ (diamondStop w) - φ (diamondStart w)) t ((l, true) :: w) = 2 ^ t * (φ (diamondStop w) - φ (diamondStart w)) := fun l => by
      rw [(diamond_bl φ t _).1, (diamond_bl φ t _).1]
      simp only [diamondStart, diamondStop]; ring
    refine ⟨?_, fun a => (diamond_bl φ t _).2, fun l l' => (h l).trans (h l').symm⟩
    rw [ws_succ]
    simp only [h]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, pow_succ]
    push_cast; ring

/-- A function on the edges of a diamond with equal drops along parallel branches is a gradient. -/
theorem diamond_potential (x : List (Bool × Bool) → ℝ) (H : ℕ) (hx : Bl x H []) :
    ∃ φ : DiamondVertex → ℝ, ∀ w : List (Bool × Bool), w.length = H → x w = φ (diamondStop w) - φ (diamondStart w) := by
  let av : List (Bool × Bool) → ℝ := fun w => ws x (H - w.length) w / 2 ^ (H - w.length)
  let pt : List (Bool × Bool) → ℝ := fun w => w.rec 0 fun a w r => if a.2 then r + av ((a.1, false) :: w) else r
  have hpt : ∀ a w, pt (a :: w) = if a.2 then pt w + av ((a.1, false) :: w) else pt w := fun _ _ => rfl
  let φ : DiamondVertex → ℝ := fun v => match v with
    | .source => 0
    | .sink => av []
    | .mid w b => pt w + av ((b, false) :: w)
  have h1 : ∀ w, φ (diamondStart w) = pt w := by
    intro w
    induction w with
    | nil => rfl
    | cons a w ih =>
      obtain ⟨b, i⟩ := a
      cases i with
      | false => exact ih
      | true => rfl
  have hav : ∀ (w : List (Bool × Bool)) (b : Bool), w.length < H → av w = av ((b, false) :: w) + av ((b, true) :: w) := by
    intro w b hw
    obtain ⟨n, hn⟩ : ∃ n, H = w.length + (n + 1) := ⟨H - w.length - 1, by omega⟩
    have h2 := hx.at w (n + 1) hn.symm
    have e1 : H - w.length = n + 1 := by omega
    have e2 : ∀ a : Bool × Bool, H - (a :: w).length = n := fun a => by rw [List.length_cons]; omega
    simp only [av, e1, e2]
    rw [ws_succ, Fintype.sum_bool, h2.2 true b, h2.2 false b, pow_succ]
    field_simp; ring
  have h2 : ∀ w : List (Bool × Bool), w.length ≤ H → φ (diamondStop w) = pt w + av w := by
    intro w
    induction w with
    | nil => intro _; simp only [φ, pt, diamondStop, zero_add]
    | cons a w ih =>
      intro hw
      rw [List.length_cons] at hw
      obtain ⟨b, i⟩ := a
      cases i with
      | false => rfl
      | true =>
        have h3 : φ (diamondStop ((b, true) :: w)) = φ (diamondStop w) := rfl
        rw [h3, ih (by omega), hpt, hav w b (by omega)]
        simp only [ite_true]; ring
  refine ⟨φ, fun w hw => ?_⟩
  rw [h1, h2 w hw.le, add_sub_cancel_left]
  simp [av, hw, ws]

/-- Lemma 7.4. -/
theorem diamond_proj_lower {h : ℕ} (hh : 1 ≤ h) {tl hd : E(diamond h) → DiamondVertex} (ho : IsOrientation (diamond h) tl hd) {c : ℝ} (hc : 0 ≤ c)
    (hP : Proj (grad tl hd) (fun _ => 1) c) : ((h : ℝ) - 1) / 2 ≤ c := by
  obtain ⟨t, rfl⟩ : ∃ t, h = t + 1 := ⟨h - 1, by omega⟩
  let wo : Bool × Pr Bool t → List (Bool × Bool) := fun a => wd t a.2 a.1
  have hwo : ∀ a, (wo a).length = t + 1 := fun a => wd_length t _ _
  have h1 : Proj (grad (fun a => diamondStart (wo a)) fun a => diamondStop (wo a)) (fun _ => 1) c := by
    refine hP.of_functionals hc (fun a => ?_) fun e => ?_
    · have hl := diamond_link (hwo a)
      rcases (ho ⟨_, hl.edge_mem⟩).eq_and_eq_or_eq_and_eq hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨LinearMap.proj ⟨_, hl.edge_mem⟩, fun p => ?_, fun x hx => hx _⟩
        rw [LinearMap.proj_apply, h1, h2]
      · refine ⟨-LinearMap.proj ⟨_, hl.edge_mem⟩, fun p => ?_, fun x hx => ?_⟩
        · rw [LinearMap.neg_apply, LinearMap.proj_apply, h1, h2]; ring
        · rw [LinearMap.neg_apply, abs_neg]; exact hx _
    · obtain ⟨w, hw, hew⟩ := diamond_address e.2
      obtain ⟨p, l, rfl⟩ := wd_surj t w hw
      have hl := diamond_link hw
      rw [← hew] at hl
      rcases (ho e).eq_and_eq_or_eq_and_eq hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨LinearMap.proj (l, p), fun p => ?_, fun x hx => hx _⟩
        rw [LinearMap.proj_apply, h1, h2]
      · refine ⟨-LinearMap.proj (l, p), fun p => ?_, fun x hx => ?_⟩
        · rw [LinearMap.neg_apply, LinearMap.proj_apply, h1, h2]; ring
        · rw [LinearMap.neg_apply, abs_neg]; exact hx _
  have h2 := proj_lower (t := t) (by simp) ?_ ?_ h1
  · simp only [Fintype.card_bool] at h2
    push_cast at h2 ⊢
    linarith
  · rintro x ⟨φ, hφ⟩ l
    have h3 := (good_iff (fun w => φ (diamondStop w) - φ (diamondStart w)) t l []).2 fun k => (diamond_bl φ t _).2
    simp only [List.append_nil] at h3
    simp only [hφ]
    exact h3
  · intro l y hy hy0
    obtain ⟨x, hx1, hx2, hx, -⟩ := exists_bl t l y hy hy0
    obtain ⟨φ, hφ⟩ := diamond_potential x _ hx
    refine ⟨φ, fun a => ?_⟩
    rw [← hφ _ (hwo a)]
    obtain ⟨l', p⟩ := a
    by_cases hl : l' = l
    · subst hl; simp only [ite_true]; exact (hx1 p).symm
    · simp only [hl, ite_false]; exact (hx2 p l' hl).symm

variable {α β : Type} {G : Graph α β}

/-- A bound for all lengths bounds the diamonds in the graph, which may have loops. -/
theorem diamond_bound (hV : V(G).Finite) (hE : E(G).Finite) (hGc : IsConn G) {h : ℕ} (hh : 1 ≤ h) (hm : IsMinor (diamond h) G)
    {tl hd : E(G) → α} (ho : IsOrientation G tl hd) {c : ℝ} (hc : 0 ≤ c) (hP : ∀ ℓ : E(G) → ℝ, (∀ e, 0 < ℓ e) → Proj (grad tl hd) ℓ c) :
    ((h : ℝ) - 1) / 2 ≤ c := by
  obtain ⟨tl', hd', ho'⟩ := exists_orientation (diamond h)
  exact diamond_proj_lower hh ho' hc (proj_minor hV hE hGc (diamond_finite h) (diamond_conn h) hm ho hc hP ho' fun _ => one_pos)

/-- Part (IV), first chain of inequalities. For every connected graph `G` with at least one edge,
`(1 + d(G)) / 4 ≤ λ*(G) ≤ τ*(G)`. -/
theorem diamond_projection_stretch
    {α β : Type} (G : Graph α β) (hG : IsFiniteLoopless G) (hc : IsConn G) (he : E(G).Nonempty) :
    (1 + diamondHeight G) / 4 ≤ projectionNormSup G ∧ projectionNormSup G ≤ treeStretchSup G := by
  refine ⟨?_, projectionNormSup_le_treeStretchSup hG hc he⟩
  have : Fintype E(G) := hG.2.1.fintype
  obtain ⟨d, hd, hd'⟩ := exists_height hG
  obtain ⟨r, hr1, hr, hle, -⟩ := exists_projectionNormSup hG hc he
  have key : (1 + (d : ℝ)) / 4 ≤ r := by
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · push_cast; linarith
    · obtain ⟨tl, hd1, ho⟩ := exists_orientation G
      have h1 : ((d : ℝ) - 1) / 2 ≤ r := by
        refine diamond_bound hG.1 hG.2.1 hc hd0 (isMinor_iff.2 ((hd' d hd0).2 le_rfl)) ho (by linarith) fun ℓ₁ hℓ₁ => ?_
        classical
        let ℓ₂ : β → ℝ := fun e => if h : e ∈ E(G) then ℓ₁ ⟨e, h⟩ else 1
        have h2 : ∀ e ∈ E(G), 0 < ℓ₂ e := fun e h => by simp only [ℓ₂, h, dite_true]; exact hℓ₁ _
        have h3 : eLen G ℓ₂ = ℓ₁ := funext fun e => by simp [eLen, ℓ₂]
        exact h3 ▸ (projectionNorm_le_iff hG.2.2 he h2 ho).1 (hle ℓ₂ h2)
      linarith
  rw [hr, hd]
  have e1 : (1 + ((d : ℕ) : EReal)) / 4 = (((1 + (d : ℝ)) / 4 : ℝ) : EReal) := by
    rw [EReal.coe_div, EReal.coe_add]; rfl
  rw [e1]
  exact EReal.coe_le_coe_iff.2 key

end SpanningTreesIsometricSubgraphsNetwork
