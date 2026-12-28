/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import SpanningTreesIsometricSubgraphsNetwork.SeriesParallel

/-!
# Series-parallel networks have no `K_4` minor

Proof of Lemma 4.12: the network of a series-parallel expression, together with one more edge between its terminals, has no
`K_4` minor. The additional edge need not be an element of the type of edges, so `K_4` minors are described here by four
branch sets in a symmetric adjacency relation (`HasK4`). If the relation is the union of two relations that live on two sets
with at most two common elements `u` and `v`, then one of the two parts, with the pair `u v` added, has a `K_4` minor as soon
as the union has one (`HasK4.two_sum`).
-/

@[expose] public section

open scoped Graph

noncomputable section

namespace SpanningTreesIsometricSubgraphsNetwork

variable {α β : Type} {G G₁ G₂ : Graph α β} {r r₁ r₂ : α → α → Prop} {u v s t : α}

/-- `y` can be reached from `x` by steps of the relation `r` inside the set `S`. -/
def Rc (r : α → α → Prop) (S : Set α) : α → α → Prop :=
  Relation.ReflTransGen fun a b => r a b ∧ a ∈ S ∧ b ∈ S

theorem fin4_ne : ∀ i : Fin 4, i ≠ i + 1 := by decide

theorem Rc.mono {S : Set α} {x y : α} (h : Rc r S x y) (hr : ∀ a b, r a b → r₁ a b) : Rc r₁ S x y := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail ⟨hr _ _ h.1, h.2⟩

/-- Four pairwise disjoint nonempty connected sets that are pairwise adjacent, for the adjacency relation `r`. -/
def HasK4 (r : α → α → Prop) : Prop :=
  ∃ B : Fin 4 → Set α, (∀ i, (B i).Nonempty) ∧ (∀ i, ∀ x ∈ B i, ∀ y ∈ B i, Rc r (B i) x y) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧ ∀ i j, i ≠ j → ∃ x ∈ B i, ∃ y ∈ B j, r x y

/-- The relation `r` with the additional adjacent pair `u v`. -/
def addPair (r : α → α → Prop) (u v : α) (a b : α) : Prop := r a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u)

/-- Adjacency in a multigraph. -/
def adj (G : Graph α β) (a b : α) : Prop := ∃ e, G.IsLink e a b

theorem HasK4.mono (h : HasK4 r) (hr : ∀ a b, r a b → r₁ a b) : HasK4 r₁ := by
  obtain ⟨B, h1, h2, h3, h4⟩ := h
  refine ⟨B, h1, fun i x hx y hy => (h2 i x hx y hy).mono hr, h3, fun i j hij => ?_⟩
  obtain ⟨x, hx, y, hy, h⟩ := h4 i j hij
  exact ⟨x, hx, y, hy, hr x y h⟩

/-- Four sets that are pairwise adjacent need four vertices with neighbours. -/
theorem not_hasK4_of_card {F : Finset α} (hF : F.card ≤ 3) (h : ∀ a b, r a b → a ∈ F) : ¬ HasK4 r := by
  classical
  rintro ⟨B, -, -, h3, h4⟩
  have hx : ∀ i : Fin 4, ∃ x ∈ F, x ∈ B i := fun i => by
    obtain ⟨x, hx, y, -, hxy⟩ := h4 i (i + 1) (fin4_ne i)
    exact ⟨x, h x y hxy, hx⟩
  choose f hf hfB using hx
  have hinj : Function.Injective f := fun i j hij => by
    by_contra hne
    exact Set.disjoint_left.1 (h3 i j hne) (hfB i) (hij ▸ hfB j)
  have := Finset.card_le_card_of_injOn f (s := Finset.univ) (fun i _ => hf i) hinj.injOn
  simp at this
  omega

theorem not_hasK4_of_nonadj {F : Finset α} (hF : F.card ≤ 4) (h : ∀ a b, r a b → a ∈ F) (hs : ∀ a b, r a b → r b a) (hu : u ∈ F) (hv : v ∈ F) (huv : u ≠ v)
    (hn : ¬ r u v) : ¬ HasK4 r := by
  classical
  rintro ⟨B, -, -, h3, h4⟩
  have hx : ∀ i : Fin 4, ∃ x ∈ F, x ∈ B i := fun i => by
    obtain ⟨x, hx, y, -, hxy⟩ := h4 i (i + 1) (fin4_ne i)
    exact ⟨x, h x y hxy, hx⟩
  choose f hf hfB using hx
  have hinj : Function.Injective f := fun i j hij => by
    by_contra hne
    exact Set.disjoint_left.1 (h3 i j hne) (hfB i) (hij ▸ hfB j)
  have hsurj : ∀ x ∈ F, ∃ i, f i = x := by
    have h1 : Finset.univ.image f = F := by
      refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx; exact hf i
      · rw [Finset.card_image_of_injective _ hinj]; simpa using hF
    intro x hx
    rw [← h1] at hx
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hx
    exact ⟨i, hi⟩
  -- every branch set contains only one vertex of `F`
  have hone : ∀ i, ∀ x ∈ F, x ∈ B i → x = f i := fun i x hx hxi => by
    obtain ⟨j, rfl⟩ := hsurj x hx
    by_cases hij : i = j
    · rw [hij]
    · exact absurd (hfB j) (Set.disjoint_left.1 (h3 i j hij) hxi)
  obtain ⟨i, rfl⟩ := hsurj u hu
  obtain ⟨j, rfl⟩ := hsurj v hv
  obtain ⟨x, hx, y, hy, hxy⟩ := h4 i j fun h => huv (h ▸ rfl)
  exact hn (hone i x (h x y hxy) hx ▸ hone j y (h y x (hs x y hxy)) hy ▸ hxy)

/-- The step of `HasK4.two_sum` in which two branch sets lie on the first side. -/
theorem HasK4.side {V₁ V₂ : Set α} (h₁ : ∀ a b, r₁ a b → a ∈ V₁ ∧ b ∈ V₁) (h₂ : ∀ a b, r₂ a b → a ∈ V₂ ∧ b ∈ V₂)
    (hV : ∀ x, x ∈ V₁ → x ∈ V₂ → x = u ∨ x = v) {B : Fin 4 → Set α}
    (hB : ∀ i, ∀ x ∈ B i, ∀ y ∈ B i, Rc (fun a b => r₁ a b ∨ r₂ a b) (B i) x y) (hd : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hl : ∀ i j, i ≠ j → ∃ x ∈ B i, ∃ y ∈ B j, r₁ x y ∨ r₂ x y) {i₀ : Fin 4} (hu : u ∉ B i₀) (hv : v ∉ B i₀)
    (hi₀ : B i₀ ⊆ V₁) : HasK4 (addPair r₁ u v) := by
  have hmeet : ∀ k, ∃ x ∈ B k, x ∈ V₁ := by
    intro k
    by_cases hk : i₀ = k
    · obtain ⟨x, hx, -⟩ := hl i₀ (i₀ + 1) (fin4_ne i₀)
      exact ⟨x, hk ▸ hx, hi₀ hx⟩
    · obtain ⟨x, hx, y, hy, h⟩ := hl i₀ k hk
      rcases h with h | h
      · exact ⟨y, hy, (h₁ x y h).2⟩
      · rcases hV x (hi₀ hx) (h₂ x y h).1 with rfl | rfl
        · exact absurd hx hu
        · exact absurd hx hv
  -- the invariant along a chain that starts in the first side
  have hinv : ∀ k, ∀ x ∈ B k, x ∈ V₁ → ∀ z, Rc (fun a b => r₁ a b ∨ r₂ a b) (B k) x z →
      (z ∈ V₁ → Rc (addPair r₁ u v) (B k ∩ V₁) x z) ∧
      (z ∉ V₁ → ∃ p ∈ B k, (p = u ∨ p = v) ∧ p ∈ V₁ ∧ z ∈ V₂ ∧ Rc (addPair r₁ u v) (B k ∩ V₁) x p) := by
    intro k x hxk hx z hz
    induction hz with
    | refl => exact ⟨fun _ => .refl, fun h => absurd hx h⟩
    | @tail b c _ hbc ih =>
      obtain ⟨hbc, hb, hc⟩ := hbc
      constructor
      · intro hc1
        by_cases hb1 : b ∈ V₁
        · by_cases hbc' : b = c
          · exact hbc' ▸ ih.1 hb1
          refine (ih.1 hb1).tail ⟨?_, ⟨hb, hb1⟩, hc, hc1⟩
          rcases hbc with h | h
          · exact Or.inl h
          · obtain ⟨hb2, hc2⟩ := h₂ b c h
            rcases hV b hb1 hb2 with rfl | rfl <;> rcases hV c hc1 hc2 with rfl | rfl
            · exact absurd rfl hbc'
            · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
            · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
            · exact absurd rfl hbc'
        · obtain ⟨p, hp, hpuv, hp1, hb2, hr⟩ := ih.2 hb1
          rcases hbc with h | h
          · exact absurd (h₁ b c h).1 hb1
          · have hc2 := (h₂ b c h).2
            by_cases hpc : p = c
            · exact hpc ▸ hr
            · refine hr.tail ⟨?_, ⟨hp, hp1⟩, hc, hc1⟩
              rcases hpuv with rfl | rfl <;> rcases hV c hc1 hc2 with rfl | rfl
              · exact absurd rfl hpc
              · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
              · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
              · exact absurd rfl hpc
      · intro hc1
        rcases hbc with h | h
        · exact absurd (h₁ b c h).2 hc1
        · obtain ⟨hb2, hc2⟩ := h₂ b c h
          by_cases hb1 : b ∈ V₁
          · exact ⟨b, hb, hV b hb1 hb2, hb1, hc2, ih.1 hb1⟩
          · obtain ⟨p, hp, hpuv, hp1, -, hr⟩ := ih.2 hb1
            exact ⟨p, hp, hpuv, hp1, hc2, hr⟩
  -- a branch set with an element of the second side contains `u` or `v`
  have huv : ∀ k, ∀ x ∈ B k, x ∈ V₂ → ∃ p ∈ B k, (p = u ∨ p = v) ∧ p ∈ V₁ := by
    intro k x hx hx2
    by_cases hx1 : x ∈ V₁
    · exact ⟨x, hx, hV x hx1 hx2, hx1⟩
    · obtain ⟨y, hy, hy1⟩ := hmeet k
      obtain ⟨p, hp, hpuv, hp1, -⟩ := (hinv k y hy hy1 x (hB k y hy x hx)).2 hx1
      exact ⟨p, hp, hpuv, hp1⟩
  refine ⟨fun k => B k ∩ V₁, fun k => ?_, fun k x hx y hy => (hinv k x hx.1 hx.2 y (hB k x hx.1 y hy.1)).1 hy.2,
    fun i j hij => (hd i j hij).mono Set.inter_subset_left Set.inter_subset_left, fun i j hij => ?_⟩
  · obtain ⟨x, hx, hx1⟩ := hmeet k; exact ⟨x, hx, hx1⟩
  · obtain ⟨x, hx, y, hy, h⟩ := hl i j hij
    rcases h with h | h
    · exact ⟨x, ⟨hx, (h₁ x y h).1⟩, y, ⟨hy, (h₁ x y h).2⟩, Or.inl h⟩
    · obtain ⟨p, hp, hpuv, hp1⟩ := huv i x hx (h₂ x y h).1
      obtain ⟨q, hq, hquv, hq1⟩ := huv j y hy (h₂ x y h).2
      refine ⟨p, ⟨hp, hp1⟩, q, ⟨hq, hq1⟩, ?_⟩
      have hpq : p ≠ q := fun h => Set.disjoint_left.1 (hd i j hij) hp (h ▸ hq)
      rcases hpuv with rfl | rfl <;> rcases hquv with rfl | rfl
      · exact absurd rfl hpq
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact absurd rfl hpq

/-- The fact about two graphs with two common vertices at the beginning of the proof of Lemma 4.12. -/
theorem HasK4.two_sum {V₁ V₂ : Set α} (h : HasK4 fun a b => r₁ a b ∨ r₂ a b) (h₁ : ∀ a b, r₁ a b → a ∈ V₁ ∧ b ∈ V₁)
    (h₂ : ∀ a b, r₂ a b → a ∈ V₂ ∧ b ∈ V₂) (hV : ∀ x, x ∈ V₁ → x ∈ V₂ → x = u ∨ x = v) :
    HasK4 (addPair r₁ u v) ∨ HasK4 (addPair r₂ u v) := by
  classical
  obtain ⟨B, -, hB, hd, hl⟩ := h
  -- two branch sets avoid `u` and `v`
  obtain ⟨i, hiu, hiv⟩ : ∃ i, u ∉ B i ∧ v ∉ B i := by
    by_contra hcon
    push Not at hcon
    have hf : ∀ i, ∃ b : Bool, (if b then u else v) ∈ B i := fun i => by
      by_cases hu : u ∈ B i
      · exact ⟨true, hu⟩
      · exact ⟨false, hcon i hu⟩
    choose f hf using hf
    have hinj : Function.Injective f := fun i j hij => by
      by_contra hne; exact Set.disjoint_left.1 (hd i j hne) (hf i) (hij ▸ hf j)
    have := Fintype.card_le_of_injective f hinj
    simp at this
  -- each of the sides is closed for such a branch set
  obtain ⟨x, hx, y, hy, hxy⟩ := hl i (i + 1) (fin4_ne i)
  have hclosed : ∀ z, Rc (fun a b => r₁ a b ∨ r₂ a b) (B i) x z → (x ∈ V₁ → z ∈ V₁) ∧ (x ∈ V₂ → z ∈ V₂) := by
    intro z hz
    induction hz with
    | refl => exact ⟨id, id⟩
    | @tail b c _ hbc ih =>
      obtain ⟨hbc, hb, -⟩ := hbc
      have hno : b ∈ V₁ → b ∈ V₂ → False := fun h1 h2 => by
        rcases hV b h1 h2 with rfl | rfl
        · exact hiu hb
        · exact hiv hb
      rcases hbc with h | h
      · exact ⟨fun _ => (h₁ b c h).2, fun h' => (hno (h₁ b c h).1 (ih.2 h')).elim⟩
      · exact ⟨fun h' => (hno (ih.1 h') (h₂ b c h).1).elim, fun _ => (h₂ b c h).2⟩
  rcases hxy with h | h
  · exact Or.inl (HasK4.side h₁ h₂ hV hB hd hl hiu hiv fun z hz => (hclosed z (hB i x hx z hz)).1 (h₁ x y h).1)
  · refine Or.inr (HasK4.side (r₂ := r₁) h₂ h₁ (fun x h h' => hV x h' h) (B := B) (fun k x hx y hy => ?_) hd (fun k l hkl => ?_) hiu hiv
      fun z hz => (hclosed z (hB i x hx z hz)).2 (h₂ x y h).1)
    · exact (hB k x hx y hy).mono fun a b hab => hab.symm
    · obtain ⟨x, hx, y, hy, h⟩ := hl k l hkl
      exact ⟨x, hx, y, hy, h.symm⟩

/-- Lemma 4.12: a network together with an additional edge between its terminals has no `K_4` minor. -/
theorem Real.not_hasK4 {X : Expr β} (h : Real X G s t) : ¬ HasK4 (addPair (adj G) s t) := by
  classical
  induction h with
  | @leaf G s t e hst hV hE hl =>
    refine not_hasK4_of_card (F := {s, t}) (Finset.card_le_two.trans (by norm_num)) fun a b hab => ?_
    rcases hab with ⟨f, hf⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have := hf.left_mem; rw [hV] at this; simpa using this
    · simp
    · simp
  | @par X Y G G₁ G₂ s t h₁ h₂ h ih₁ ih₂ =>
    intro hK
    have h1 : HasK4 fun a b => adj G₁ a b ∨ addPair (adj G₂) s t a b := by
      refine hK.mono fun a b hab => ?_
      rcases hab with ⟨f, hf⟩ | hab
      · rcases (h.link f a b).1 hf with hf | hf
        · exact Or.inl ⟨f, hf⟩
        · exact Or.inr (Or.inl ⟨f, hf⟩)
      · exact Or.inr (Or.inr hab)
    have hm := h₂.mem
    have h3 : ∀ a b, addPair (adj G₂) s t a b → a ∈ V(G₂) ∧ b ∈ V(G₂) := by
      rintro a b (⟨f, hf⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨hf.left_mem, hf.right_mem⟩
      · exact ⟨hm.1, hm.2.1⟩
      · exact ⟨hm.2.1, hm.1⟩
    have h4 : ∀ x, x ∈ V(G₁) → x ∈ V(G₂) → x = s ∨ x = t := fun x hx hx' => by
      have : x ∈ V(G₁) ∩ V(G₂) := ⟨hx, hx'⟩
      rw [h.inter] at this; simpa using this
    rcases h1.two_sum (fun a b ⟨f, hf⟩ => ⟨hf.left_mem, hf.right_mem⟩) h3 h4 with h2 | h2
    · exact ih₁ h2
    · exact ih₂ (h2.mono fun a b hab => hab.elim id Or.inr)
  | @ser X Y G G₁ G₂ s t c hst h₁ h₂ h ih₁ ih₂ =>
    intro hK
    have h1 : HasK4 fun a b => adj G₁ a b ∨ addPair (adj G₂) s t a b := by
      refine hK.mono fun a b hab => ?_
      rcases hab with ⟨f, hf⟩ | hab
      · rcases (h.link f a b).1 hf with hf | hf
        · exact Or.inl ⟨f, hf⟩
        · exact Or.inr (Or.inl ⟨f, hf⟩)
      · exact Or.inr (Or.inr hab)
    have hm := h₂.mem
    have hc : ∀ x, x ∈ V(G₁) → x ∈ V(G₂) → x = c := fun x hx hx' => by
      have : x ∈ V(G₁) ∩ V(G₂) := ⟨hx, hx'⟩
      rw [h.inter] at this; simpa using this
    have h5 : ∀ a b, addPair (adj G₂) s t a b → a ∈ V(G₂) ∪ {s} ∧ b ∈ V(G₂) ∪ {s} := by
      rintro a b (⟨f, hf⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨Or.inl hf.left_mem, Or.inl hf.right_mem⟩
      · exact ⟨Or.inr rfl, Or.inl hm.2.1⟩
      · exact ⟨Or.inl hm.2.1, Or.inr rfl⟩
    have h6 : ∀ x, x ∈ V(G₁) → x ∈ V(G₂) ∪ {s} → x = s ∨ x = c := by
      rintro x hx (hx' | rfl)
      · exact Or.inr (hc x hx hx')
      · exact Or.inl rfl
    rcases h1.two_sum (fun a b ⟨f, hf⟩ => ⟨hf.left_mem, hf.right_mem⟩) h5 h6 with h2 | h2
    · exact ih₁ h2
    · -- the vertex `s` has only the neighbours `t` and `c`
      have h3 : HasK4 fun a b => adj G₂ a b ∨ ((a = s ∧ b = t ∨ a = t ∧ b = s) ∨ (a = s ∧ b = c ∨ a = c ∧ b = s)) :=
        h2.mono fun a b hab => by
          rcases hab with (h | h) | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
      have h7 : ∀ a b, ((a = s ∧ b = t ∨ a = t ∧ b = s) ∨ (a = s ∧ b = c ∨ a = c ∧ b = s)) →
          a ∈ ({s, t, c} : Set α) ∧ b ∈ ({s, t, c} : Set α) := by
        rintro a b ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)) <;> simp
      have h8 : ∀ x, x ∈ V(G₂) → x ∈ ({s, t, c} : Set α) → x = c ∨ x = t := by
        rintro x hx (rfl | rfl | rfl)
        · exact Or.inl (hc _ h₁.mem.1 hx)
        · exact Or.inr rfl
        · exact Or.inl rfl
      rcases h3.two_sum (fun a b ⟨f, hf⟩ => ⟨hf.left_mem, hf.right_mem⟩) h7 h8 with h4 | h4
      · exact ih₂ h4
      · refine not_hasK4_of_card (F := {s, t, c}) Finset.card_le_three (fun a b hab => ?_) h4
        rcases hab with ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

theorem hasK4_of_mnr (h : Mnr 2 (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))) G) : HasK4 (adj G) := by
  obtain ⟨-, S, φ, hS, -⟩ := h
  refine ⟨S, fun i => hS.nonempty (z := i) trivial, fun i x hx y hy => ?_, fun i j hij => hS.disj i trivial j trivial hij, fun i j hij => ?_⟩
  · obtain ⟨p, hp⟩ := (hS.conn i trivial).2 x hx y hy
    induction p generalizing x with
    | nil => exact hp.2 ▸ .refl
    | cons a p ih => exact .head ⟨⟨a.1, hp.1.1⟩, hp.1.2.1, hp.1.2.2⟩ (ih a.2 hp.1.2.2 hp.2)
  · obtain ⟨x, hx, y, hy, hl⟩ := hS.link ⟨s(i, j), hij⟩ i j ⟨rfl, hij⟩
    exact ⟨x, hx, y, hy, _, hl⟩

theorem classV_zero_of_not (hG : IsFiniteLoopless G) (h : ¬ HasK4 (adj G)) : classV 0 G := by
  rw [classV]; exact ⟨hG, fun hm => h (hasK4_of_mnr (isMinor_iff.1 hm))⟩

/-- The network of a series-parallel expression is in `𝒱_0`. -/
theorem Real.classV {X : Expr β} (h : Real X G s t) (hG : IsFiniteLoopless G) : classV 0 G :=
  classV_zero_of_not hG fun hK => h.not_hasK4 (hK.mono fun _ _ h => Or.inl h)

end SpanningTreesIsometricSubgraphsNetwork
