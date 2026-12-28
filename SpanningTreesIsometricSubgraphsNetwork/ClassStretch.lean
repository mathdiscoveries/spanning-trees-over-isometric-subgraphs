/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import SpanningTreesIsometricSubgraphsNetwork.DiamondHeight
public import SpanningTreesIsometricSubgraphsNetwork.Substitution
public import SpanningTreesIsometricSubgraphsNetwork.MinorLevel

/-!
# Stretch in the classes `𝒰_k` and `𝒱_k`

All lengths are positive. A finite nonseparable graph in `𝒰_0` consists of two vertices and parallel edges, and it has a random
spanning tree of stretch `1`. A finite loopless nonseparable graph without `K_4` minor and without `D_(h+1)` minor has one of stretch
at most `61 (1 + h)` (`str_zero`). Every substitution costs a factor `171`, which gives `str_cls` for connected graphs by induction
over the level, and the compared theorem `class_stretch_bounds`.
-/

@[expose] public section

open scoped Graph

noncomputable section

namespace SpanningTreesIsometricSubgraphsNetwork

variable {α β γ : Type} {G : Graph α β} {Q : Graph α γ} {R : γ → Graph α β} {s t : γ → α} {ℓ : β → ℝ}

/-- The core of an expansion is a minor of the expansion: every network is contracted to one of its edges. -/
theorem IsExpansion.core_minor (h : IsExpansion G Q R s t) (hQ : Q.Loopless) : Mnr 2 Q G := by
  classical
  -- in every network an edge that enters the second terminal from the part around the first terminal
  have h1 : ∀ e : E(Q), ∃ f a, (R e).IsLink f a (t e) ∧ Reach ((R e).deleteVerts {t e}) (s e) a := by
    intro e
    obtain ⟨-, hc, hs, ht, hne⟩ := h.network e e.2
    have hs' : s e ∈ V((R e).deleteVerts {t e}) := mem_deleteVerts.2 ⟨hs, hne⟩
    obtain ⟨f, a, b, hl, ha, hb⟩ := (hc.reach hs ht).exists_exit (W := {u | Reach ((R e).deleteVerts {t e}) (s e) u}) (Reach.refl hs')
      fun h' => (mem_deleteVerts.1 (Reach.right_mem h')).2 rfl
    have hbt : b = t e := by
      by_contra hn
      exact hb (Reach.trans ha (Reach.of_link (deleteVerts_link.2 ⟨hl, (mem_deleteVerts.1 (Reach.right_mem ha)).2, hn⟩)))
    exact ⟨f, a, hbt ▸ hl, ha⟩
  choose φ a hφ ha using h1
  let S : α → Set α := fun q => {q} ∪ ⋃ e ∈ {e | e ∈ E(Q) ∧ s e = q}, {u | Reach ((R e).deleteVerts {t e}) (s e) u}
  have hS : ∀ {q x}, x ∈ S q → x = q ∨ ∃ e ∈ E(Q), s e = q ∧ Reach ((R e).deleteVerts {t e}) (s e) x := by
    rintro q x (hx | hx)
    · exact Or.inl hx
    · simp only [Set.mem_iUnion] at hx
      obtain ⟨e, ⟨he, hq⟩, hx⟩ := hx
      exact Or.inr ⟨e, he, hq, hx⟩
  have hSm : ∀ {e x}, e ∈ E(Q) → Reach ((R e).deleteVerts {t e}) (s e) x → x ∈ S (s e) := fun {e x} he hx =>
    Or.inr (Set.mem_biUnion (show e ∈ {e' | e' ∈ E(Q) ∧ s e' = s e} from ⟨he, rfl⟩) hx)
  have hint : ∀ {e x}, e ∈ E(Q) → Reach ((R e).deleteVerts {t e}) (s e) x → x ≠ s e → x ∈ V(R e) \ {s e, t e} := fun {e x} he hx hne => by
    have := mem_deleteVerts.1 hx.right_mem
    exact ⟨this.1, by rintro (h' | h'); exacts [hne h', this.2 h']⟩
  refine ⟨hQ, S, φ, ⟨?_, ?_, ?_, ?_, ?_⟩, fun h => by omega⟩
  · intro q hq x hx
    rcases hS hx with rfl | ⟨e, he, -, hx⟩
    · rw [h.vertexSet_eq]; exact Or.inl hq
    · exact (h.net_le he).vertexSet_mono (mem_deleteVerts.1 hx.right_mem).1
  · intro q hq
    refine isConn_of_center q (Or.inl rfl) fun x hx => ?_
    rcases hS hx with rfl | ⟨e, he, rfl, hx'⟩
    · exact Reach.refl (Or.inl rfl)
    · have hle : (R e).deleteVerts {t e} ≤ G := Graph.deleteVerts_le.trans (h.net_le he)
      have h2 := (conn_reach hle hx'.left_mem).reach (x := x) (y := s e) hx' (Reach.refl hx'.left_mem)
      exact h2.mono (induce_mono fun u hu => hSm he hu)
  · intro q hq q' hq' hne
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    rcases hS hx with rfl | ⟨e, he, rfl, h2⟩ <;> rcases hS hx' with h3 | ⟨e', he', rfl, h3⟩
    · exact hne h3
    · by_cases hx1 : x = s e'
      · exact hne hx1
      · exact Set.disjoint_left.1 (h.interior_core e' he') (hint he' h3 hx1) hq
    · subst h3
      by_cases hx1 : x = s e
      · exact hne hx1.symm
      · exact Set.disjoint_left.1 (h.interior_core e he) (hint he h2 hx1) hq'
    · by_cases hx1 : x = s e
      · by_cases hx2 : x = s e'
        · exact hne (hx1.symm.trans hx2)
        · exact Set.disjoint_left.1 (h.interior_core e' he') (hint he' h3 hx2) (hx1 ▸ h.start_mem he)
      · by_cases hx2 : x = s e'
        · exact Set.disjoint_left.1 (h.interior_core e he) (hint he h2 hx1) (hx2 ▸ h.start_mem he')
        · by_cases hee : e = e'
          · subst hee; exact hne rfl
          · exact Set.disjoint_left.1 (h.interiors e he e' he' hee) (hint he h2 hx1) (hint he' h3 hx2)
  · intro e f hef
    by_contra hne
    have h2 := h.edges e e.2 f f.2 fun h' => hne (Subtype.ext h')
    exact Set.disjoint_left.1 h2 (hφ e).edge_mem (hef ▸ (hφ f).edge_mem)
  · intro e z z' hl
    have h2 : G.IsLink (φ e) (a e) (t e) := (hφ e).mono (h.net_le e.2)
    rcases hl.eq_and_eq_or_eq_and_eq (h.ends e e.2) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨a e, hSm e.2 (ha e), _, Or.inl rfl, h2⟩
    · exact ⟨_, Or.inl rfl, a e, hSm e.2 (ha e), h2.symm⟩

/-- The constant at level zero. -/
def base (b : Bool) (h : ℕ) : ℝ := if b then 61 * (1 + h) else 1

theorem one_le_base (b : Bool) (h : ℕ) : 1 ≤ base b h := by
  unfold base; split_ifs
  · have : (0 : ℝ) ≤ h := Nat.cast_nonneg h
    linarith
  · exact le_rfl

/-- A shortest edge of a bundle of parallel edges. -/
theorem str_bundle (hG : IsFiniteLoopless G) (hℓ : ∀ e ∈ E(G), 0 < ℓ e) {x y : α} (hV : V(G) = {x, y}) (hE : E(G).Nonempty) :
    Str G ℓ 1 := by
  obtain ⟨e, he, hmin⟩ := Set.exists_min_image E(G) ℓ hG.2.1 hE
  have hends : ∀ f a b, G.IsLink f a b → (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
    intro f a b hl
    have h1 : a ∈ ({x, y} : Set α) := hV ▸ hl.left_mem
    have h2 : b ∈ ({x, y} : Set α) := hV ▸ hl.right_mem
    have h3 := hG.ne hl
    rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
    · exact absurd rfl h3
    · exact Or.inl ⟨rfl, h2⟩
    · exact Or.inr ⟨h1, rfl⟩
    · exact absurd ((Set.mem_singleton_iff.1 h1).trans (Set.mem_singleton_iff.1 h2).symm) h3
  have hl : G.IsLink e x y := by
    obtain ⟨a, b, hl⟩ := Graph.exists_isLink_of_mem_edgeSet he
    rcases hends e a b hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hl
    · exact hl.symm
  have hl' : (G.restrict {e}).IsLink e x y := ⟨rfl, hl⟩
  refine ⟨Law.pure {e}, Law.all_pure ?_, fun f a b hf => ?_⟩
  · rw [isSpanningTree_restrict_iff, Set.inter_eq_right.2 (Set.singleton_subset_iff.2 he), Set.ncard_singleton, hV,
      Set.ncard_pair (hG.ne hl)]
    refine ⟨isConn_of_center x hl.left_mem fun v hv => ?_, rfl⟩
    have hv' : v ∈ ({x, y} : Set α) := hV ▸ hv
    rcases hv' with rfl | hv'
    · exact Reach.refl hl.left_mem
    · rw [Set.mem_singleton_iff] at hv'; subst hv'; exact (Reach.of_link hl').symm
  · rw [Law.E_pure, one_mul]
    refine le_trans ?_ (hmin f hf.edge_mem)
    have hpos : ∀ g ∈ E(G.restrict {e}), 0 < ℓ g := fun g hg => hℓ g (Graph.restrict_le.edgeSet_mono hg)
    rcases hends f a b hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact pathDist_link hpos hl'
    · exact pathDist_link hpos hl'.symm

/-- A nonseparable graph whose simplification is a forest has two vertices. -/
theorem two_vertices (h : classU 0 G) (hns : IsNonseparable G) : ∃ x y, V(G) = {x, y} := by
  rw [classU] at h
  obtain ⟨hG, hac⟩ := h
  rw [acyclic_iff hG] at hac
  obtain ⟨e, he⟩ := hns.2.1
  obtain ⟨x, y, hl⟩ := Graph.exists_isLink_of_mem_edgeSet he
  refine ⟨x, y, Set.Subset.antisymm (fun v hv => ?_) (Set.insert_subset hl.left_mem (Set.singleton_subset_iff.2 hl.right_mem))⟩
  by_contra hn
  have hvx : v ≠ x := fun h => hn (Or.inl h)
  have hvy : v ≠ y := fun h => hn (Or.inr h)
  have hxy := hG.ne hl
  have key : ∀ c, (c = x ∨ c = y) → (G.deleteVerts {c}) ≤ G.deleteEdges {f | G.IsLink f x y} := by
    intro c hc
    refine ⟨fun u hu => (mem_deleteVerts.1 hu).1, fun f a b hf => ?_⟩
    rw [deleteVerts_link] at hf
    rw [Graph.deleteEdges_isLink]
    refine ⟨hf.1, fun h => ?_⟩
    rcases hf.1.eq_and_eq_or_eq_and_eq h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hc with rfl | rfl
    · exact hf.2.1 rfl
    · exact hf.2.2 rfl
    · exact hf.2.2 rfl
    · exact hf.2.1 rfl
  have h1 := (hns.2.2 y hl.right_mem).reach (x := x) (y := v) (mem_deleteVerts.2 ⟨hl.left_mem, hxy⟩) (mem_deleteVerts.2 ⟨hv, hvy⟩)
  have h2 := (hns.2.2 x hl.left_mem).reach (x := v) (y := y) (mem_deleteVerts.2 ⟨hv, hvx⟩) (mem_deleteVerts.2 ⟨hl.right_mem, hxy.symm⟩)
  exact hac e x y hl ((h1.mono (key y (Or.inr rfl))).trans (h2.mono (key x (Or.inl rfl))))

/-- Level zero: bundles of parallel edges, and networks of expressions. -/
theorem str_zero {b : Bool} {h : ℕ} (hG : cls b 0 G) (hns : IsNonseparable G) (hℓ : ∀ e ∈ E(G), 0 < ℓ e)
    (hd : b = true → ¬ Mnr 2 (diamond (h + 1)) G) : Str G ℓ (base b h) := by
  have hf := cls_fin hG
  cases b with
  | false =>
    obtain ⟨x, y, hV⟩ := two_vertices hG hns
    exact str_bundle hf hℓ hV hns.2.1
  | true =>
    have hK : ¬ Mnr 2 (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))) G := by
      have h1 : classV 0 G := hG
      rw [classV] at h1
      exact fun h => h1.2 (isMinor_iff.2 h)
    obtain ⟨e, he⟩ := hns.2.1
    obtain ⟨x, y, hl⟩ := Graph.exists_isLink_of_mem_edgeSet he
    obtain ⟨X, hX⟩ := exists_expr hf hns hK hl
    have hi : X.idx ≤ 2 * h + 1 := by
      by_contra hn
      exact hd rfl (hX.diamond (n := h + 1) (by omega))
    refine (hX.str hf hℓ hi).mono hℓ ?_
    change _ ≤ 61 * (1 + (h : ℝ))
    push_cast
    linarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)]

/-- Random spanning trees in the classes, for both kinds at once. -/
theorem str_cls (h : ℕ) : ∀ (k : ℕ) (b : Bool) {β : Type} (G : Graph α β) (ℓ : β → ℝ), cls b k G → IsConn G → (∀ e ∈ E(G), 0 < ℓ e) →
    (b = true → ¬ Mnr 2 (diamond (h + 1)) G) → Str G ℓ (171 ^ k * base b h) := by
  have hpow : ∀ n : ℕ, (1 : ℝ) ≤ 171 ^ n := fun n => one_le_pow₀ (by norm_num)
  have hb1 : ∀ (n : ℕ) (b : Bool), 1 ≤ 171 ^ n * base b h := fun n b => one_le_mul_of_one_le_of_one_le (hpow n) (one_le_base b h)
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro b β G ℓ hG hc hℓ hd
    have hf := cls_fin hG
    have hl := hf.2.2
    refine str_of_blocks (hb1 k b) hf hc hℓ fun B hB => ?_
    have hBf := hf.mono hB.le
    have hBℓ : ∀ e ∈ E(B), 0 < ℓ e := fun e he => hℓ e (hB.le.edgeSet_mono he)
    have hBd : b = true → ¬ Mnr 2 (diamond (h + 1)) B := fun hb hm => hd hb (hm.mono hB.le)
    cases k with
    | zero =>
      rw [pow_zero, one_mul]
      exact str_zero (cls_sub hG hB.le) hB.nonsep hBℓ hBd
    | succ k =>
      rcases (cls_succ.1 hG).2 B hB with h1 | ⟨i, j, b₁, b₂, hij, hr, γ, Q, R, s, t, hQf, hQc, hQ, hE, hR⟩
      · refine (ih k (Nat.lt_succ_self k) b B ℓ h1 hB.nonsep.conn hBℓ hBd).mono hBℓ ?_
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)) (by linarith [one_le_base b h])
      · have hbb : base b₁ h * base b₂ h = base b h := by
          obtain ⟨h2, h3⟩ := hr
          cases b₁ <;> cases b₂ <;> simp at h2 h3 <;> subst h2 <;> simp [base]
        have hb₁ : b₁ = true → b = true := fun h' => by rw [← hr.1, h']; rfl
        have hb₂ : b₂ = true → b = true := fun h' => by rw [← hr.1, h', Bool.or_true]
        have key := Str.substitute (A := 171 ^ i * base b₁ h) (M := 171 ^ j * base b₂ h) hBf hQf hQc hE hBℓ (hb1 i b₁) (hb1 j b₂)
          (fun l hlp => ih i (by omega) b₁ Q l hQ hQc hlp fun h' hm => hBd (hb₁ h') (hm.trans (hE.core_minor hQf.2.2)))
          (fun e he q hq F hF => by
            have hle : F ≤ B := (hF.1.1.trans Graph.deleteVerts_le).trans (hE.net_le he)
            exact ih j (by omega) b₂ F ℓ (cls_sub (hR e he q hq) hF.1.1) hF.1.2 (fun g hg => hBℓ g (hle.edgeSet_mono hg))
              fun h' hm => hBd (hb₂ h') (hm.mono hle))
        refine key.mono hBℓ ?_
        calc 171 * (171 ^ i * base b₁ h) * (171 ^ j * base b₂ h) = 171 ^ (i + j + 1) * (base b₁ h * base b₂ h) := by ring
          _ ≤ 171 ^ (k + 1) * base b h := by
            rw [hbb]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hij) (by linarith [one_le_base b h])

theorem coe_pow' (r : ℝ) (n : ℕ) : ((r ^ n : ℝ) : EReal) = (r : EReal) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, EReal.coe_mul, ih]

/-- Part (II)(b). For every `k ≥ 0` and every connected graph `G` with at least one edge: if `G` is in `𝒰_k` then
`τ*(G) ≤ 24003^k ≤ (10^5)^k`, and if `G` is in `𝒱_k` then
`τ*(G) ≤ 24003^k · 16002 (1 + d(G)) ≤ (10^5)^(k+1) (1 + d(G))`. -/
theorem class_stretch_bounds
    (k : ℕ) {α β : Type} (G : Graph α β) (hc : IsConn G) (he : E(G).Nonempty) :
    (classU k G → treeStretchSup G ≤ 24003 ^ k ∧ (24003 : EReal) ^ k ≤ (10 ^ 5) ^ k) ∧
    (classV k G → treeStretchSup G ≤ 24003 ^ k * 16002 * (1 + diamondHeight G) ∧
      24003 ^ k * 16002 * (1 + diamondHeight G) ≤ (10 ^ 5) ^ (k + 1) * (1 + diamondHeight G)) := by
  have _ := he
  have e1 : (24003 : EReal) = ((24003 : ℝ) : EReal) := rfl
  have e2 : (10 ^ 5 : EReal) = ((10 ^ 5 : ℝ) : EReal) := by rw [coe_pow']; rfl
  have e3 : (16002 : EReal) = ((16002 : ℝ) : EReal) := rfl
  constructor
  · intro hG
    rw [e1, e2, ← coe_pow', ← coe_pow']
    refine ⟨treeStretchSup_le (cls_fin (b := false) hG) (one_le_pow₀ (by norm_num)) fun ℓ hℓ => ?_,
      EReal.coe_le_coe_iff.2 (pow_le_pow_left₀ (by norm_num) (by norm_num) k)⟩
    refine (str_cls 0 k false G ℓ hG hc hℓ (fun h => by cases h)).mono hℓ ?_
    change 171 ^ k * 1 ≤ _
    rw [mul_one]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
  · intro hG
    have hf := cls_fin (b := true) hG
    obtain ⟨d, hd, hd'⟩ := exists_height hf
    have e4 : (1 : EReal) + ((d : ℕ) : EReal) = ((1 + d : ℝ) : EReal) := by push_cast; rfl
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    rw [hd, e1, e2, e3, e4, ← coe_pow', ← coe_pow', ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_mul]
    have hp : (171 : ℝ) ^ k ≤ 24003 ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
    have hp1 : (1 : ℝ) ≤ 171 ^ k := one_le_pow₀ (by norm_num)
    have hq : (24003 : ℝ) ^ k ≤ (10 ^ 5) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
    constructor
    · refine treeStretchSup_le hf ?_ fun ℓ hℓ => ?_
      · nlinarith
      · refine (str_cls d k true G ℓ hG hc hℓ fun _ hm => ?_).mono hℓ ?_
        · have := (hd' (d + 1) (by omega)).1 hm; omega
        · change 171 ^ k * (61 * (1 + (d : ℝ))) ≤ _
          rw [mul_assoc]
          exact mul_le_mul hp (by nlinarith) (by positivity) (by positivity)
    · refine EReal.coe_le_coe_iff.2 (mul_le_mul_of_nonneg_right ?_ (by positivity))
      rw [pow_succ]
      exact mul_le_mul hq (by norm_num) (by norm_num) (by positivity)

end SpanningTreesIsometricSubgraphsNetwork
