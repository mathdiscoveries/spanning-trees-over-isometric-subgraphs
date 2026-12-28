/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpanningTreesIsometricSubgraphsNetwork.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith

/-!
# Finite random choices

A `Law A` is a random element of `A` that is given by a finite sample space with nonnegative weights of sum one. The proofs
build random trees with the operations `Law.pure`, `Law.map`, `Law.bind`, `Law.coin` and `Law.pi`, and `Law.E` is the
expectation. At the end of the file a law is turned into a `PMF` and back.
-/

@[expose] public section

noncomputable section

namespace SpanningTreesIsometricSubgraphsNetwork

/-- A random element of `A` on a finite sample space `Ω` with the weights `w`. -/
structure Law (A : Type) where
  Ω : Type
  [fin : Fintype Ω]
  w : Ω → ℝ
  val : Ω → A
  nonneg : ∀ ω, 0 ≤ w ω
  sum_one : ∑ ω, w ω = 1

attribute [instance] Law.fin

namespace Law

variable {A B C : Type}

/-- The expectation of `f`. -/
def E (μ : Law A) (f : A → ℝ) : ℝ := ∑ ω, μ.w ω * f (μ.val ω)

/-- Every value of the random element satisfies `P`. -/
def All (μ : Law A) (P : A → Prop) : Prop := ∀ ω, P (μ.val ω)

theorem E_mono {μ : Law A} {P : A → Prop} (h : μ.All P) {f g : A → ℝ} (hfg : ∀ a, P a → f a ≤ g a) :
    μ.E f ≤ μ.E g :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hfg _ (h ω)) (μ.nonneg ω)

theorem E_congr {μ : Law A} {P : A → Prop} (h : μ.All P) {f g : A → ℝ} (hfg : ∀ a, P a → f a = g a) :
    μ.E f = μ.E g :=
  Finset.sum_congr rfl fun ω _ => by rw [hfg _ (h ω)]

theorem all_true (μ : Law A) : μ.All fun _ => True := fun _ => trivial

theorem E_mono' {μ : Law A} {f g : A → ℝ} (hfg : ∀ a, f a ≤ g a) : μ.E f ≤ μ.E g :=
  E_mono μ.all_true fun a _ => hfg a

theorem E_const (μ : Law A) (c : ℝ) : μ.E (fun _ => c) = c := by
  simp [E, ← Finset.sum_mul, μ.sum_one]

theorem E_add (μ : Law A) (f g : A → ℝ) : μ.E (fun a => f a + g a) = μ.E f + μ.E g := by
  simp [E, mul_add, Finset.sum_add_distrib]

theorem E_sub (μ : Law A) (f g : A → ℝ) : μ.E (fun a => f a - g a) = μ.E f - μ.E g := by
  simp [E, mul_sub, Finset.sum_sub_distrib]

theorem E_mul (μ : Law A) (c : ℝ) (f : A → ℝ) : μ.E (fun a => c * f a) = c * μ.E f := by
  simp only [E, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem E_mul_right (μ : Law A) (c : ℝ) (f : A → ℝ) : μ.E (fun a => f a * c) = μ.E f * c := by
  simp only [E, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem E_le_const {μ : Law A} {P : A → Prop} (h : μ.All P) {f : A → ℝ} {c : ℝ} (hf : ∀ a, P a → f a ≤ c) :
    μ.E f ≤ c := (E_mono h hf).trans (E_const μ c).le

theorem E_nonneg {μ : Law A} {P : A → Prop} (h : μ.All P) {f : A → ℝ} (hf : ∀ a, P a → 0 ≤ f a) : 0 ≤ μ.E f :=
  (E_const μ 0).symm.le.trans (E_mono h hf)

theorem E_sum {ι : Type} (s : Finset ι) (μ : Law A) (f : ι → A → ℝ) :
    μ.E (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, μ.E (f i) := by
  simp only [E, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem exists_val (μ : Law A) : ∃ ω : μ.Ω, 0 < μ.w ω := by
  by_contra h
  push Not at h
  have : ∑ ω, μ.w ω ≤ 0 := Finset.sum_nonpos fun ω _ => h ω
  linarith [μ.sum_one]

/-- The constant random element. -/
def pure (a : A) : Law A where
  Ω := Unit
  w _ := 1
  val _ := a
  nonneg _ := zero_le_one
  sum_one := by simp

@[simp] theorem E_pure (a : A) (f : A → ℝ) : (pure a).E f = f a :=
  (Fintype.sum_unique (ι := Unit) fun _ => (1 : ℝ) * f a).trans (one_mul _)

theorem all_pure {a : A} {P : A → Prop} (h : P a) : (pure a).All P := fun _ => h

/-- The image of a random element under a function. -/
def map (g : A → B) (μ : Law A) : Law B where
  Ω := μ.Ω
  w := μ.w
  val ω := g (μ.val ω)
  nonneg := μ.nonneg
  sum_one := μ.sum_one

@[simp] theorem E_map (g : A → B) (μ : Law A) (f : B → ℝ) : (μ.map g).E f = μ.E fun a => f (g a) := rfl

theorem All.map {μ : Law A} {P : A → Prop} {Q : B → Prop} (h : μ.All P) {g : A → B} (hg : ∀ a, P a → Q (g a)) :
    (μ.map g).All Q := fun ω => hg _ (h ω)

/-- Choose `a` by `μ`, then choose by `k a`. -/
def bind (μ : Law A) (k : A → Law B) : Law B where
  Ω := Σ ω : μ.Ω, (k (μ.val ω)).Ω
  w x := μ.w x.1 * (k (μ.val x.1)).w x.2
  val x := (k (μ.val x.1)).val x.2
  nonneg x := mul_nonneg (μ.nonneg _) ((k _).nonneg _)
  sum_one := by
    rw [Fintype.sum_sigma]
    simp_rw [← Finset.mul_sum, Law.sum_one, mul_one, μ.sum_one]

@[simp] theorem E_bind (μ : Law A) (k : A → Law B) (f : B → ℝ) : (μ.bind k).E f = μ.E fun a => (k a).E f := by
  refine (Fintype.sum_sigma fun x : Σ ω : μ.Ω, (k (μ.val ω)).Ω =>
    μ.w x.1 * (k (μ.val x.1)).w x.2 * f ((k (μ.val x.1)).val x.2)).trans ?_
  exact Finset.sum_congr rfl fun ω _ => by
    simp only [E, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

theorem All.bind {μ : Law A} {P : A → Prop} {Q : B → Prop} (h : μ.All P) {k : A → Law B}
    (hk : ∀ a, P a → (k a).All Q) : (μ.bind k).All Q := fun x => hk _ (h x.1) x.2

/-- Independent pairs. -/
def prod (μ : Law A) (ν : Law B) : Law (A × B) := μ.bind fun a => ν.map fun b => (a, b)

@[simp] theorem E_prod (μ : Law A) (ν : Law B) (f : A × B → ℝ) :
    (μ.prod ν).E f = μ.E fun a => ν.E fun b => f (a, b) := by simp [prod]

theorem All.prod {μ : Law A} {ν : Law B} {P : A → Prop} {Q : B → Prop} (h : μ.All P) (h' : ν.All Q) :
    (μ.prod ν).All fun x => P x.1 ∧ Q x.2 := h.bind fun _ ha => h'.map fun _ hb => ⟨ha, hb⟩

theorem E_comm (μ : Law A) (ν : Law B) (f : A → B → ℝ) :
    (μ.E fun a => ν.E fun b => f a b) = ν.E fun b => μ.E fun a => f a b := by
  simp only [E, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- With probability `t` choose by `μ`, otherwise by `ν`. -/
def coin (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (μ ν : Law A) : Law A where
  Ω := μ.Ω ⊕ ν.Ω
  w := Sum.elim (fun ω => t * μ.w ω) fun ω => (1 - t) * ν.w ω
  val := Sum.elim μ.val ν.val
  nonneg := by
    rintro (ω | ω)
    · exact mul_nonneg h0 (μ.nonneg _)
    · exact mul_nonneg (by linarith) (ν.nonneg _)
  sum_one := by simp [← Finset.mul_sum, Law.sum_one]

@[simp] theorem E_coin (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (μ ν : Law A) (f : A → ℝ) :
    (coin t h0 h1 μ ν).E f = t * μ.E f + (1 - t) * ν.E f := by
  refine (Fintype.sum_sum_type fun ω : μ.Ω ⊕ ν.Ω =>
    Sum.elim (fun ω => t * μ.w ω) (fun ω => (1 - t) * ν.w ω) ω * f (Sum.elim μ.val ν.val ω)).trans ?_
  simp [E, Finset.mul_sum, mul_assoc]

theorem All.coin {t : ℝ} {h0 : 0 ≤ t} {h1 : t ≤ 1} {μ ν : Law A} {P : A → Prop} (h : μ.All P) (h' : ν.All P) :
    (coin t h0 h1 μ ν).All P := by
  rintro (ω | ω)
  · exact h ω
  · exact h' ω

/-- Independent choices for the members of a finite index type. -/
def pi {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Type} (μ : ∀ i, Law (A i)) : Law (∀ i, A i) where
  Ω := ∀ i, (μ i).Ω
  w ω := ∏ i, (μ i).w (ω i)
  val ω i := (μ i).val (ω i)
  nonneg ω := Finset.prod_nonneg fun i _ => (μ i).nonneg _
  sum_one := by
    rw [← Fintype.prod_sum fun i (x : (μ i).Ω) => (μ i).w x]
    exact Finset.prod_eq_one fun i _ => (μ i).sum_one

/-- One coordinate of independent choices has its own law. -/
theorem E_pi {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Type} (μ : ∀ i, Law (A i)) (i : ι) (f : A i → ℝ) :
    ((pi μ).E fun a => f (a i)) = (μ i).E f := by
  have h1 : ∀ ω : ∀ j, (μ j).Ω, (∏ j, (μ j).w (ω j)) * f ((μ i).val (ω i))
      = ∏ j, (μ j).w (ω j) * (if h : j = i then f ((μ i).val (h ▸ ω j)) else 1) := by
    intro ω
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  refine (Finset.sum_congr rfl fun ω _ => h1 ω).trans ((Fintype.prod_sum fun j (x : (μ j).Ω) =>
    (μ j).w x * (if h : j = i then f ((μ i).val (h ▸ x)) else 1)).symm.trans ?_)
  rw [Finset.prod_eq_single i]
  · simp [E]
  · intro j _ hj; simp [hj, Law.sum_one]
  · simp

theorem all_pi {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Type} {μ : ∀ i, Law (A i)} {P : ∀ i, A i → Prop}
    (h : ∀ i, (μ i).All (P i)) : (pi μ).All fun a => ∀ i, P i (a i) := fun ω i => h i (ω i)

/-! ### Laws and probability mass functions -/

/-- The distribution of a random element. -/
def toPMF (μ : Law A) : PMF A :=
  (PMF.ofFintype (fun ω => ENNReal.ofReal (μ.w ω)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun ω _ => μ.nonneg ω, μ.sum_one, ENNReal.ofReal_one])).map μ.val

theorem toPMF_support {μ : Law A} {P : A → Prop} (h : μ.All P) : ∀ a ∈ μ.toPMF.support, P a := by
  intro a ha
  rw [toPMF, PMF.support_map] at ha
  obtain ⟨ω, -, rfl⟩ := ha
  exact h ω

theorem toPMF_map (μ : Law A) (g : A → B) : μ.toPMF.map g = (μ.map g).toPMF := by
  rw [toPMF, PMF.map_comp]; rfl

theorem toPMF_apply_toReal [DecidableEq A] (μ : Law A) (a : A) :
    (μ.toPMF a).toReal = ∑ ω, if a = μ.val ω then μ.w ω else 0 := by
  rw [toPMF, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun ω _ => ?_
    split_ifs with h1
    · simp [PMF.ofFintype_apply, ENNReal.toReal_ofReal (μ.nonneg ω)]
    · simp
  · intro ω _
    split_ifs
    · simp [PMF.ofFintype_apply]
    · simp

/-- The sum over all values that defines `expectedDist` is the expectation. -/
theorem tsum_toPMF (μ : Law A) (f : A → ℝ) : ∑' a, (μ.toPMF a).toReal * f a = μ.E f := by
  classical
  simp_rw [toPMF_apply_toReal]
  rw [tsum_eq_sum (s := Finset.univ.image μ.val)]
  · simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.sum_eq_single (μ.val ω)]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ ω)) h
  · intro a ha
    rw [Finset.sum_eq_zero, zero_mul]
    intro ω _
    rw [ite_eq_right]
    rintro rfl
    exact ha (Finset.mem_image_of_mem _ (Finset.mem_univ ω))

/-- A probability mass function with finite support is the distribution of a finite random choice. -/
theorem exists_toPMF (p : PMF A) (hf : p.support.Finite) : ∃ μ : Law A, μ.toPMF = p ∧ μ.All (· ∈ p.support) := by
  classical
  have := hf.fintype
  have hs : ∑ a : p.support, (p a).toReal = 1 := by
    rw [← ENNReal.toReal_sum fun a _ => p.apply_ne_top _]
    have h1 := p.tsum_coe
    rw [← tsum_subtype_eq_of_support_subset (s := p.support) (by exact fun a ha => ha), tsum_fintype] at h1
    rw [h1]; rfl
  let μ : Law A := { Ω := p.support, w := fun a => (p a).toReal, val := Subtype.val, nonneg := fun _ => ENNReal.toReal_nonneg, sum_one := hs }
  refine ⟨μ, ?_, fun ω => ω.2⟩
  ext a
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), toPMF_apply_toReal]
  by_cases ha : a ∈ p.support
  · rw [Finset.sum_eq_single (⟨a, ha⟩ : p.support)]
    · simp [μ]
    · rintro ⟨b, hb⟩ _ hne
      rw [ite_eq_right]
      rintro rfl
      exact hne rfl
    · simp
  · rw [Finset.sum_eq_zero, (PMF.apply_eq_zero_iff _ _).2 ha]; · rfl
    rintro ⟨b, hb⟩ _
    rw [ite_eq_right]
    rintro rfl
    exact ha hb

end Law

end SpanningTreesIsometricSubgraphsNetwork
