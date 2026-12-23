module

public import B0075.Multilinear.Form
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace B0075

open Finset

section

variable {β γ : Type*} [Fintype β] [Fintype γ]

def IsProbability (w : β → ℝ) : Prop :=
  (∀ b, 0 ≤ w b) ∧ ∑ b, w b = 1

open scoped Classical in
noncomputable def mass (w : β → ℝ) (P : β → Prop) : ℝ :=
  ∑ b ∈ univ.filter P, w b

open scoped Classical in
theorem mass_eq (w : β → ℝ) (P : β → Prop) : mass w P = ∑ b, if P b then w b else 0 := by
  rw [mass, sum_filter]

theorem mass_nonneg {w : β → ℝ} (hw : ∀ b, 0 ≤ w b) (P : β → Prop) : 0 ≤ mass w P := by
  classical
  rw [mass_eq]
  exact sum_nonneg fun b _ => by split_ifs <;> simp [hw b]

theorem mass_le_mass {w : β → ℝ} (hw : ∀ b, 0 ≤ w b) {P Q : β → Prop}
    (h : ∀ b, w b ≠ 0 → P b → Q b) : mass w P ≤ mass w Q := by
  classical
  rw [mass_eq, mass_eq]
  refine sum_le_sum fun b _ => ?_
  by_cases hb : w b = 0
  · simp [hb]
  · by_cases hP : P b
    · simp [hP, h b hb hP]
    · by_cases hQ : Q b <;> simp [hP, hQ, hw b]

theorem mass_add_mass_not (w : β → ℝ) (P : β → Prop) :
    mass w P + mass w (fun b => ¬ P b) = ∑ b, w b := by
  classical
  rw [mass_eq, mass_eq, ← sum_add_distrib]
  exact sum_congr rfl fun b _ => by by_cases h : P b <;> simp [h]

theorem mass_eq_one {w : β → ℝ} (hw : IsProbability w) {P : β → Prop} (h : ∀ b, w b ≠ 0 → P b) :
    mass w P = 1 := by
  classical
  rw [mass_eq, ← hw.2]
  refine sum_congr rfl fun b _ => ?_
  by_cases hb : w b = 0
  · simp [hb]
  · simp [h b hb]

theorem mass_le_one {w : β → ℝ} (hw : IsProbability w) (P : β → Prop) : mass w P ≤ 1 := by
  have h := mass_add_mass_not w P
  rw [hw.2] at h
  linarith [mass_nonneg hw.1 (fun b => ¬ P b)]

theorem one_sub_mass_le {w : β → ℝ} (hw : IsProbability w) {P Q : β → Prop}
    (h : ∀ b, w b ≠ 0 → ¬ P b → Q b) : 1 - mass w Q ≤ mass w P := by
  have h1 := mass_add_mass_not w P
  rw [hw.2] at h1
  have h2 : mass w (fun b => ¬ P b) ≤ mass w Q := mass_le_mass hw.1 h
  linarith

noncomputable def pushforward (g : β → γ) (w : β → ℝ) : γ → ℝ :=
  fun c => mass w fun b => g b = c

theorem mass_pushforward (g : β → γ) (w : β → ℝ) (P : γ → Prop) :
    mass (pushforward g w) P = mass w fun b => P (g b) := by
  classical
  simp only [pushforward, mass_eq]
  have h : ∀ c, (if P c then ∑ b, (if g b = c then w b else 0) else 0) =
      ∑ b, if g b = c then (if P c then w b else 0) else 0 := fun c => by
    by_cases hc : P c <;> simp [hc]
  rw [sum_congr rfl fun c _ => h c, sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_ite_eq]
  simp

theorem mass_true (w : β → ℝ) : mass w (fun _ => True) = ∑ b, w b := by
  classical
  simp [mass_eq]

theorem isProbability_pushforward (g : β → γ) {w : β → ℝ} (hw : IsProbability w) :
    IsProbability (pushforward g w) := by
  refine ⟨fun c => mass_nonneg hw.1 _, ?_⟩
  have h := mass_pushforward g w fun _ => True
  rw [mass_true, mass_true] at h
  rw [h, hw.2]

omit [Fintype γ] in
theorem exists_of_pushforward_ne_zero {g : β → γ} {w : β → ℝ} {c : γ} (h : pushforward g w c ≠ 0) :
    ∃ b, g b = c ∧ w b ≠ 0 := by
  classical
  by_contra hne
  push Not at hne
  refine h ?_
  rw [pushforward, mass_eq]
  exact sum_eq_zero fun b _ => by
    by_cases hb : g b = c
    · simp [hb, hne b hb]
    · simp [hb]

noncomputable def average (w w' : β → ℝ) : β → ℝ := fun b => (w b + w' b) / 2

theorem mass_average (w w' : β → ℝ) (P : β → Prop) :
    mass (average w w') P = (mass w P + mass w' P) / 2 := by
  classical
  rw [mass_eq, mass_eq, mass_eq, ← sum_add_distrib, sum_div]
  exact sum_congr rfl fun b _ => by simp only [average]; split_ifs <;> ring

theorem isProbability_average {w w' : β → ℝ} (hw : IsProbability w) (hw' : IsProbability w') :
    IsProbability (average w w') := by
  refine ⟨fun b => by simp only [average]; linarith [hw.1 b, hw'.1 b], ?_⟩
  simp only [average]
  rw [← sum_div, sum_add_distrib, hw.2, hw'.2]
  norm_num

omit [Fintype β] in
theorem average_ne_zero {w w' : β → ℝ} {b : β} (h : average w w' b ≠ 0) : w b ≠ 0 ∨ w' b ≠ 0 := by
  by_contra hne
  push Not at hne
  exact h (by simp [average, hne.1, hne.2])

def compProd (w : β → ℝ) (ws : β → γ → ℝ) : β × γ → ℝ := fun p => w p.1 * ws p.1 p.2

theorem mass_compProd (w : β → ℝ) (ws : β → γ → ℝ) (P : β × γ → Prop) :
    mass (compProd w ws) P = ∑ b, w b * mass (ws b) fun c => P (b, c) := by
  classical
  simp only [mass_eq, compProd, Fintype.sum_prod_type, mul_sum]
  exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => by split_ifs <;> simp

theorem isProbability_compProd {w : β → ℝ} {ws : β → γ → ℝ} (hw : IsProbability w)
    (hws : ∀ b, w b ≠ 0 → IsProbability (ws b)) : IsProbability (compProd w ws) := by
  refine ⟨fun p => ?_, ?_⟩
  · by_cases hb : w p.1 = 0
    · simp [compProd, hb]
    · exact mul_nonneg (hw.1 _) ((hws _ hb).1 _)
  · simp only [compProd, Fintype.sum_prod_type]
    rw [← hw.2]
    refine sum_congr rfl fun b _ => ?_
    by_cases hb : w b = 0
    · simp [hb]
    · rw [← mul_sum, (hws b hb).2, mul_one]

omit [Fintype β] [Fintype γ] in
theorem compProd_ne_zero {w : β → ℝ} {ws : β → γ → ℝ} {p : β × γ} (h : compProd w ws p ≠ 0) :
    w p.1 ≠ 0 ∧ ws p.1 p.2 ≠ 0 := by
  refine ⟨fun h0 => h (by simp [compProd, h0]), fun h0 => h (by simp [compProd, h0])⟩

open scoped Classical in
noncomputable def uniform (X : Finset β) : β → ℝ := fun b => if b ∈ X then 1 / X.card else 0

theorem isProbability_uniform {X : Finset β} (hX : X.Nonempty) : IsProbability (uniform X) := by
  classical
  refine ⟨fun b => by unfold uniform; split_ifs <;> positivity, ?_⟩
  simp only [uniform]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  have : (X.card : ℝ) ≠ 0 := by exact_mod_cast hX.card_pos.ne'
  field_simp

omit [Fintype β] in
theorem mem_of_uniform_ne_zero {X : Finset β} {b : β} (h : uniform X b ≠ 0) : b ∈ X := by
  classical
  by_contra hb
  exact h (by simp [uniform, hb])

open scoped Classical in
theorem mass_uniform_mul (X : Finset β) (P : β → Prop) :
    mass (uniform X) P * X.card = (X.filter P).card := by
  simp only [mass, uniform]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have h : ((univ.filter P).filter fun b => b ∈ X) = X.filter P := by
    ext b
    simp [and_comm]
  rw [h]
  rcases X.eq_empty_or_nonempty with hX | hX
  · simp [hX]
  · have : (X.card : ℝ) ≠ 0 := by exact_mod_cast hX.card_pos.ne'
    field_simp

theorem mass_mul_le {w : β → ℝ} (hw : IsProbability w) (f : β → ℝ) (hf : ∀ b, w b ≠ 0 → f b ≤ 1)
    {ε η : ℝ} (h : 1 - η ≤ ∑ b, w b * f b) :
    mass w (fun b => f b ≤ 1 - ε) * ε ≤ η := by
  classical
  have h1 : ∑ b, w b * (1 - f b) ≤ η := by
    simp only [mul_sub, mul_one, sum_sub_distrib, hw.2]
    linarith
  refine le_trans ?_ h1
  rw [mass_eq, sum_mul]
  refine sum_le_sum fun b _ => ?_
  by_cases hb : f b ≤ 1 - ε
  · simp only [hb, ↓reduceIte]
    exact mul_le_mul_of_nonneg_left (by linarith) (hw.1 b)
  · simp only [hb, ↓reduceIte, zero_mul]
    by_cases hw0 : w b = 0
    · simp [hw0]
    · exact mul_nonneg (hw.1 b) (by linarith [hf b hw0])

end

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
  {α : Type*} [DecidableEq α]

def InBoundedSpan (S : Finset α) (X : Set (α → V)) (c : ℕ) (u : α → V) : Prop :=
  ∃ T : Finset (α → V), (∀ x ∈ T, x ∈ X) ∧ T.card ≤ c ∧ ∃ a : (α → V) → F,
    ∀ r ∈ forms (F := F) S, r u = ∑ x ∈ T, a x * r x

variable {S I : Finset α} {X Y : Set (α → V)} {c c' : ℕ} {u : α → V}

theorem inBoundedSpan_of_sum {κ : Type*} (K : Finset κ) (φ : κ → α → V) (b : κ → F)
    (hK : K.card ≤ c) (hφ : ∀ k ∈ K, φ k ∈ X)
    (h : ∀ r ∈ forms (F := F) S, r u = ∑ k ∈ K, b k * r (φ k)) :
    InBoundedSpan (F := F) S X c u := by
  classical
  refine ⟨K.image φ, fun x hx => ?_, card_image_le.trans hK,
    fun x => ∑ k ∈ K.filter (fun k => φ k = x), b k, fun r hr => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := mem_image.1 hx
    exact hφ k hk
  · rw [h r hr]
    simp_rw [sum_mul]
    rw [← sum_fiberwise_of_maps_to (s := K) (t := K.image φ) (g := φ)
      (fun k hk => mem_image_of_mem φ hk)]
    refine sum_congr rfl fun x _ => sum_congr rfl fun k hk => ?_
    rw [(mem_filter.1 hk).2]

theorem InBoundedSpan.mono (h : InBoundedSpan (F := F) S X c u) (hc : c ≤ c') (hX : X ⊆ Y) :
    InBoundedSpan (F := F) S Y c' u := by
  obtain ⟨T, hT, hTc, a, ha⟩ := h
  exact ⟨T, fun x hx => hX (hT x hx), hTc.trans hc, a, ha⟩

theorem inBoundedSpan_self (hu : u ∈ X) : InBoundedSpan (F := F) S X 1 u :=
  ⟨{u}, fun x hx => (mem_singleton.1 hx) ▸ hu, (card_singleton u).le, fun _ => 1,
    fun r _ => by simp⟩

theorem InBoundedSpan.apply_eq_zero (h : InBoundedSpan (F := F) S X c u) {r : (α → V) → F}
    (hr : r ∈ forms S) (hX : ∀ x ∈ X, r x = 0) : r u = 0 := by
  obtain ⟨T, hT, -, a, ha⟩ := h
  rw [ha r hr]
  exact sum_eq_zero fun x hx => by rw [hX x (hT x hx), mul_zero]

theorem InBoundedSpan.trans (h : InBoundedSpan (F := F) S Y c u)
    (hY : ∀ y ∈ Y, InBoundedSpan (F := F) S X c' y) : InBoundedSpan (F := F) S X (c * c') u := by
  classical
  obtain ⟨T, hT, hTc, a, ha⟩ := h
  choose! T' hT' hT'c b hb using hY
  refine inBoundedSpan_of_sum (T.sigma T') (fun p => p.2) (fun p => a p.1 * b p.1 p.2) ?_ ?_ ?_
  · rw [card_sigma]
    calc ∑ y ∈ T, (T' y).card ≤ ∑ _y ∈ T, c' := sum_le_sum fun y hy => hT'c y (hT y hy)
      _ = T.card * c' := by rw [sum_const, smul_eq_mul]
      _ ≤ c * c' := Nat.mul_le_mul_right _ hTc
  · intro p hp
    exact hT' p.1 (hT p.1 (mem_sigma.1 hp).1) p.2 (mem_sigma.1 hp).2
  · intro r hr
    rw [ha r hr, sum_sigma]
    refine sum_congr rfl fun y hy => ?_
    rw [hb y (hT y hy) r hr, mul_sum]
    exact sum_congr rfl fun x _ => by ring

theorem update_mem_forms {r : (α → V) → F} (hr : r ∈ forms S) (i : α) (a : V) :
    (fun x => r (Function.update x i a)) ∈ forms (S.erase i) := by
  have h := contract_mem_forms (J := {i}) (fun _ => a) hr
  rw [sdiff_singleton_eq_erase] at h
  convert h using 1
  funext x
  rw [contract_apply, piecewise_singleton]

theorem inBoundedSpan_update {m : ℕ} {i : α} (hi : i ∈ S) (y : Fin m → V) (b : Fin m → F)
    (hu : u i = ∑ j, b j • y j)
    (h : ∀ j, InBoundedSpan (F := F) (S.erase i) {x | Function.update x i (y j) ∈ X} c u) :
    InBoundedSpan (F := F) S X (m * c) u := by
  classical
  choose T hT hTc a ha using h
  refine inBoundedSpan_of_sum (univ.sigma T) (fun p => Function.update p.2 i (y p.1))
    (fun p => b p.1 * a p.1 p.2) ?_ ?_ ?_
  · rw [card_sigma]
    calc ∑ j, (T j).card ≤ ∑ _j : Fin m, c := sum_le_sum fun j _ => hTc j
      _ = m * c := by simp
  · intro p hp
    exact hT p.1 p.2 (mem_sigma.1 hp).2
  · intro r hr
    have h1 : r u = ∑ j, b j * r (Function.update u i (y j)) := by
      rw [← forms_apply_update_self hr hi u, hu, map_sum]
      simp only [map_smul, smul_eq_mul, coordinateSlice_apply]
    rw [h1, sum_sigma]
    refine sum_congr rfl fun j _ => ?_
    have h2 := ha j _ (update_mem_forms hr i (y j))
    rw [h2, mul_sum]
    exact sum_congr rfl fun x _ => by ring

theorem inBoundedSpan_piecewise [Fintype α] (hI : I ⊆ S) {s t : α → V} (T : Finset (α → V))
    (a : (α → V) → F)
    (hs : ∀ g ∈ forms (F := F) I, g s = ∑ x ∈ T, a x * g x)
    (ht : ∀ x ∈ T, InBoundedSpan (F := F) (S \ I) {t' | I.piecewise x t' ∈ X} c t) :
    InBoundedSpan (F := F) S X (T.card * c) (I.piecewise s t) := by
  classical
  choose! T' hT' hT'c b hb using ht
  refine inBoundedSpan_of_sum (T.sigma T') (fun p => I.piecewise p.1 p.2)
    (fun p => a p.1 * b p.1 p.2) ?_ ?_ ?_
  · rw [card_sigma]
    calc ∑ x ∈ T, (T' x).card ≤ ∑ _x ∈ T, c := sum_le_sum fun x hx => hT'c x hx
      _ = T.card * c := by rw [sum_const, smul_eq_mul]
  · intro p hp
    exact hT' p.1 (mem_sigma.1 hp).1 p.2 (mem_sigma.1 hp).2
  · intro r hr
    have h1 := hs _ (contract_compl_mem_forms t hr hI)
    rw [h1, sum_sigma]
    refine sum_congr rfl fun x hx => ?_
    have h2 := hb x hx _ (contract_mem_forms (J := I) x hr)
    simp only [contract_apply] at h2
    rw [h2, mul_sum]
    exact sum_congr rfl fun t' _ => by ring

theorem inBoundedSpan_of_average_ne_zero {w w' : (α → V) → ℝ}
    (hw : ∀ u, w u ≠ 0 → InBoundedSpan (F := F) S X c u)
    (hw' : ∀ u, w' u ≠ 0 → InBoundedSpan (F := F) S X c' u) (h : average w w' u ≠ 0) :
    InBoundedSpan (F := F) S X (max c c') u := by
  rcases average_ne_zero h with h | h
  · exact (hw u h).mono (le_max_left _ _) subset_rfl
  · exact (hw' u h).mono (le_max_right _ _) subset_rfl

variable [Fintype α] [Fintype V]

noncomputable def vanishingProb (w : (α → V) → ℝ) (r : (α → V) → F) : ℝ :=
  mass w fun u => r u = 0

omit [AddCommGroup V] [Module F V] in
theorem vanishingProb_piecewise (I : Finset α) (w : (α → V) → ℝ) (ws : (α → V) → (α → V) → ℝ)
    (r : (α → V) → F) :
    vanishingProb (pushforward (fun p => I.piecewise p.1 p.2) (compProd w ws)) r =
      ∑ s, w s * vanishingProb (ws s) (contract I s r) := by
  rw [vanishingProb, mass_pushforward, mass_compProd]
  rfl

theorem vanishingProb_eq_one {w : (α → V) → ℝ} (hw : IsProbability w)
    (hc : ∀ u, w u ≠ 0 → InBoundedSpan (F := F) S X c u) {r : (α → V) → F} (hr : r ∈ forms S)
    (hX : ∀ x ∈ X, r x = 0) : vanishingProb w r = 1 :=
  mass_eq_one hw fun u hu => (hc u hu).apply_eq_zero hr hX

omit [AddCommGroup V] [Module F V] in
theorem le_vanishingProb_of_average {w w' : (α → V) → ℝ} (hw : IsProbability w)
    (hw' : IsProbability w') {r : (α → V) → F} {θ : ℝ}
    (h : 1 - θ ≤ vanishingProb (average w w') r) :
    1 - 2 * θ ≤ vanishingProb w r ∧ 1 - 2 * θ ≤ vanishingProb w' r := by
  have h0 := mass_average w w' fun u => r u = 0
  have h1 := mass_le_one hw fun u => r u = 0
  have h2 := mass_le_one hw' fun u => r u = 0
  unfold vanishingProb at h ⊢
  constructor <;> linarith

def VanishingImpliesLowRank (S : Finset α) (w : (α → V) → ℝ) (k : ℕ) (θ : ℝ) : Prop :=
  ∃ W : Finset α → Submodule F ((α → V) → F), (∀ J, W J ≤ forms J ∧
    Module.finrank F (W J) ≤ k) ∧ ∀ r ∈ forms S, θ ≤ vanishingProb w r →
      r ∈ ⨆ J ∈ S.powerset.erase ∅, W J * forms (S \ J)

theorem VanishingImpliesLowRank.mono {w : (α → V) → ℝ} {k k' : ℕ} {θ θ' : ℝ}
    (h : VanishingImpliesLowRank (F := F) S w k θ) (hk : k ≤ k') (hθ : θ ≤ θ') :
    VanishingImpliesLowRank (F := F) S w k' θ' := by
  obtain ⟨W, hW, h⟩ := h
  exact ⟨W, fun J => ⟨(hW J).1, (hW J).2.trans hk⟩, fun r hr hz => h r hr (hθ.trans hz)⟩

end B0075
