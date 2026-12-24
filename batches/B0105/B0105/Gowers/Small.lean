module

public import B0057.Gowers.Phase

@[expose] public section

namespace B0105

open B0057

open Finset Function
open scoped BigOperators ComplexConjugate

noncomputable section

theorem conjPow_add (k : ℕ) (a b : ℂ) : conjPow k (a + b) = conjPow k a + conjPow k b := by
  induction k with
  | zero => rfl
  | succ k ih => rw [conjPow_succ, conjPow_succ, conjPow_succ, ih, map_add]

theorem conjPow_sum {J : Type*} (k : ℕ) (u : Finset J) (f : J → ℂ) :
    conjPow k (∑ j ∈ u, f j) = ∑ j ∈ u, conjPow k (f j) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [conjPow_succ, ih, map_sum]

theorem conjPow_sub (k : ℕ) (a b : ℂ) : conjPow k (a - b) = conjPow k a - conjPow k b := by
  induction k with
  | zero => rfl
  | succ k ih => rw [conjPow_succ, conjPow_succ, conjPow_succ, ih, map_sub]

variable {G : Type*} [AddCommGroup G] [Fintype G]

omit [Fintype G] in
theorem cubeProduct_update {s : ℕ} (F : (Fin s → Bool) → G → ℂ) (ω₁ : Fin s → Bool)
    (g : G → ℂ) (x : G) (h : Fin s → G) :
    cubeProduct (update F ω₁ g) x h = conjPow #{i | ω₁ i} (g (x + cubeSum ω₁ h)) *
      ∏ ω ∈ {ω₁}ᶜ, conjPow #{i | ω i} (F ω (x + cubeSum ω h)) := by
  unfold cubeProduct
  rw [Fintype.prod_eq_mul_prod_compl ω₁, update_self]
  congr 1
  refine prod_congr rfl fun ω hω => ?_
  rw [update_of_ne (by simpa using hω)]

theorem gowersInner_update_sum {s : ℕ} (F : (Fin s → Bool) → G → ℂ) (ω₁ : Fin s → Bool)
    {J : Type*} (u : Finset J) (c : J → ℂ) (φ : J → G → ℂ) :
    gowersInner s (update F ω₁ fun x => ∑ j ∈ u, c j * φ j x) =
      ∑ j ∈ u, conjPow #{i | ω₁ i} (c j) * gowersInner s (update F ω₁ (φ j)) := by
  simp only [gowersInner, cubeProduct_update, conjPow_sum, conjPow_mul, sum_mul,
    Finset.expect_sum_comm, Finset.mul_expect, mul_assoc]

theorem gowersInner_toCircle {s : ℕ} (R : (Fin s → Bool) → G → UnitAddCircle) :
    gowersInner s (fun ω y => (AddCircle.toCircle (R ω y) : ℂ)) =
      𝔼 x, 𝔼 h : Fin s → G,
        (AddCircle.toCircle (∑ ω, ((-1 : ℤ) ^ #{i | ω i}) • R ω (x + cubeSum ω h)) : ℂ) := by
  simp only [gowersInner, cubeProduct, conjPow_toCircle, coe_toCircle_sum]

def IsGowersSmall (s : ℕ) (η : ℝ) (g : G → ℂ) : Prop :=
  ∀ (ω₀ : Fin s → Bool) (F : (Fin s → Bool) → G → ℂ), F ω₀ = g →
    (∀ ω, ω ≠ ω₀ → ∀ x, ‖F ω x‖ ≤ 1) → ‖gowersInner s F‖ ≤ η

theorem IsGowersSmall.mono {s : ℕ} {η η' : ℝ} {g : G → ℂ} (hg : IsGowersSmall s η g)
    (h : η ≤ η') : IsGowersSmall s η' g :=
  fun ω₀ F hF hb => (hg ω₀ F hF hb).trans h

theorem isGowersSmall_of_norm_gowersAvg_le {s : ℕ} {η : ℝ} (hη : 0 ≤ η) {g : G → ℂ}
    (h : ‖gowersAvg (s + 1) g‖ ≤ η ^ 2 ^ (s + 1)) : IsGowersSmall (s + 1) η g := by
  intro ω₀ F hF hb
  have h1 := norm_gowersInner_pow_le s ω₀ F hb
  rw [hF] at h1
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hη (pow_ne_zero _ two_ne_zero)).1 (h1.trans h)

omit [AddCommGroup G] [Fintype G] in
theorem eq_update_of_apply_eq {s : ℕ} {F : (Fin s → Bool) → G → ℂ} {ω₁ : Fin s → Bool}
    {g : G → ℂ} (h : ∀ x, F ω₁ x = g x) : F = update F ω₁ g := by
  funext ω x
  by_cases hω : ω = ω₁
  · subst hω
    rw [update_self, h]
  · rw [update_of_ne hω]

theorem IsGowersSmall.sum {s : ℕ} {J : Type*} (u : Finset J) (c : J → ℂ) (φ : J → G → ℂ)
    (η : J → ℝ) (h : ∀ j ∈ u, IsGowersSmall s (η j) (φ j)) {g : G → ℂ}
    (hg : ∀ x, g x = ∑ j ∈ u, c j * φ j x) : IsGowersSmall s (∑ j ∈ u, ‖c j‖ * η j) g := by
  intro ω₀ F hF hb
  rw [eq_update_of_apply_eq (F := F) (ω₁ := ω₀) (g := fun x => ∑ j ∈ u, c j * φ j x)
    fun x => by rw [hF, hg], gowersInner_update_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
  rw [norm_mul, norm_conjPow]
  refine mul_le_mul_of_nonneg_left (h j hj ω₀ _ (update_self _ _ _) fun ω hω x => ?_)
    (norm_nonneg _)
  rw [update_of_ne hω]
  exact hb ω hω x

theorem isGowersSmall_zero (s : ℕ) {g : G → ℂ} (hg : ∀ x, g x = 0) :
    IsGowersSmall s 0 g := by
  have h := IsGowersSmall.sum (s := s) (∅ : Finset Empty) (fun _ => 0) (fun _ _ => 0)
    (fun _ => 0) (fun j hj => absurd hj (notMem_empty j)) (g := g) fun x => by
      rw [hg x, sum_empty]
  simpa using h

theorem norm_gowersInner_le_of_expansion {s : ℕ} {η : ℝ} {g : G → ℂ} {ω₀ : Fin s → Bool}
    (hg : IsGowersSmall s η g) {J : (Fin s → Bool) → Type*} [∀ ω, Fintype (J ω)]
    (a : ∀ ω, J ω → ℂ) (φ : ∀ ω, J ω → G → ℂ) (hφ : ∀ ω j x, ‖φ ω j x‖ ≤ 1)
    (S : Finset (Fin s → Bool)) :
    ω₀ ∉ S → ∀ F : (Fin s → Bool) → G → ℂ, F ω₀ = g →
      (∀ ω ∈ S, ∀ x, F ω x = ∑ j, a ω j * φ ω j x) →
      (∀ ω, ω ≠ ω₀ → ω ∉ S → ∀ x, ‖F ω x‖ ≤ 1) →
      ‖gowersInner s F‖ ≤ η * ∏ ω ∈ S, ∑ j, ‖a ω j‖ := by
  induction S using Finset.induction_on with
  | empty =>
    intro _ F hF _ hb
    simpa using hg ω₀ F hF fun ω hω x => hb ω hω (notMem_empty ω) x
  | insert ω₁ S h1 ih =>
    intro hS F hF hc hb
    have hω₁ : ω₁ ≠ ω₀ := by
      rintro rfl
      exact hS (mem_insert_self _ _)
    have hS' : ω₀ ∉ S := fun h => hS (mem_insert_of_mem h)
    rw [eq_update_of_apply_eq (hc ω₁ (mem_insert_self _ _)), gowersInner_update_sum,
      prod_insert h1, ← mul_assoc, mul_comm η, mul_assoc, sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    rw [norm_mul, norm_conjPow]
    refine mul_le_mul_of_nonneg_left (ih hS' (update F ω₁ (φ ω₁ j))
      (by rw [update_of_ne hω₁.symm, hF]) (fun ω hω x => ?_) (fun ω hω hωS x => ?_))
      (norm_nonneg _)
    · rw [update_of_ne (by rintro rfl; exact h1 hω)]
      exact hc ω (mem_insert_of_mem hω) x
    · by_cases h : ω = ω₁
      · subst h
        rw [update_self]
        exact hφ _ j x
      · rw [update_of_ne h]
        exact hb ω hω (fun h' => (mem_insert.1 h').elim h hωS) x

theorem exists_le_norm_gowersInner_update {s : ℕ} (F : (Fin s → Bool) → G → ℂ)
    (ω₁ : Fin s → Bool) {J : Type*} [Fintype J] (c : J → ℂ) (φ : J → G → ℂ)
    (hF : ∀ x, F ω₁ x = ∑ j, c j * φ j x) {δ W : ℝ} (hδ : 0 < δ) (hW : ∑ j, ‖c j‖ ≤ W)
    (hFδ : δ ≤ ‖gowersInner s F‖) :
    ∃ j, δ ≤ W * ‖gowersInner s (update F ω₁ (φ j))‖ := by
  rw [eq_update_of_apply_eq hF, gowersInner_update_sum] at hFδ
  rcases isEmpty_or_nonempty J with hJ | hJ
  · rw [univ_eq_empty, sum_empty, norm_zero] at hFδ
    linarith
  obtain ⟨j₀, -, hj₀⟩ := exists_max_image univ
    (fun j => ‖gowersInner s (update F ω₁ (φ j))‖) univ_nonempty
  refine ⟨j₀, hFδ.trans ?_⟩
  calc _ ≤ ∑ j, ‖c j‖ * ‖gowersInner s (update F ω₁ (φ j))‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun j _ => ?_))
        rw [norm_mul, norm_conjPow]
    _ ≤ ∑ j, ‖c j‖ * ‖gowersInner s (update F ω₁ (φ j₀))‖ :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hj₀ j (mem_univ _)) (norm_nonneg _)
    _ = (∑ j, ‖c j‖) * ‖gowersInner s (update F ω₁ (φ j₀))‖ := by rw [sum_mul]
    _ ≤ W * ‖gowersInner s (update F ω₁ (φ j₀))‖ :=
        mul_le_mul_of_nonneg_right hW (norm_nonneg _)

theorem gowersInner_update_sub {s : ℕ} (F : (Fin s → Bool) → G → ℂ) (ω₁ : Fin s → Bool)
    (g g' : G → ℂ) :
    gowersInner s (update F ω₁ fun x => g x - g' x) =
      gowersInner s (update F ω₁ g) - gowersInner s (update F ω₁ g') := by
  simp only [gowersInner, cubeProduct_update, conjPow_sub, sub_mul, Finset.expect_sub_distrib]

theorem exists_le_norm_gowersInner_choice {s : ℕ} {J : (Fin s → Bool) → Type*}
    [∀ ω, Fintype (J ω)] (c : ∀ ω, J ω → ℂ) (φ : ∀ ω, J ω → G → ℂ) (W : (Fin s → Bool) → ℝ)
    (hW : ∀ ω, ∑ j, ‖c ω j‖ ≤ W ω) (hW0 : ∀ ω, 0 < W ω) (S : Finset (Fin s → Bool)) :
    ∀ F : (Fin s → Bool) → G → ℂ, (∀ ω ∈ S, ∀ x, F ω x = ∑ j, c ω j * φ ω j x) →
      ∀ δ : ℝ, 0 < δ → δ ≤ ‖gowersInner s F‖ →
      ∃ Φ : (Fin s → Bool) → G → ℂ, (∀ ω ∈ S, ∃ j, Φ ω = φ ω j) ∧
        (∀ ω, ω ∉ S → Φ ω = F ω) ∧ δ ≤ (∏ ω ∈ S, W ω) * ‖gowersInner s Φ‖ := by
  induction S using Finset.induction_on with
  | empty =>
    intro F _ δ _ hδ
    exact ⟨F, fun ω h => absurd h (notMem_empty ω), fun _ _ => rfl, by simpa using hδ⟩
  | insert ω₁ S h1 ih =>
    intro F hF δ hδ hδF
    obtain ⟨j₁, hj₁⟩ := exists_le_norm_gowersInner_update F ω₁ (c ω₁) (φ ω₁)
      (hF ω₁ (mem_insert_self _ _)) hδ (hW ω₁) hδF
    have hδ' : δ / W ω₁ ≤ ‖gowersInner s (update F ω₁ (φ ω₁ j₁))‖ := by
      rw [div_le_iff₀ (hW0 ω₁), mul_comm]
      exact hj₁
    obtain ⟨Φ, hΦS, hΦF, hΦ⟩ := ih (update F ω₁ (φ ω₁ j₁)) (fun ω hω x => by
        rw [update_of_ne (by rintro rfl; exact h1 hω)]
        exact hF ω (mem_insert_of_mem hω) x) (δ / W ω₁) (div_pos hδ (hW0 ω₁)) hδ'
    refine ⟨Φ, fun ω hω => ?_, fun ω hω => ?_, ?_⟩
    · rcases mem_insert.1 hω with rfl | hω
      · exact ⟨j₁, by rw [hΦF _ h1, update_self]⟩
      · exact hΦS ω hω
    · rw [hΦF ω fun h => hω (mem_insert_of_mem h),
        update_of_ne (by rintro rfl; exact hω (mem_insert_self _ _))]
    · have e : W ω₁ * (δ / W ω₁) = δ := mul_div_cancel₀ δ (hW0 ω₁).ne'
      rw [prod_insert h1, mul_assoc, ← e]
      exact mul_le_mul_of_nonneg_left hΦ (hW0 ω₁).le

end

end B0105
