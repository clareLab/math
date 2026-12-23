module

public import B0062.Sofic.Translation
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Group
public import Mathlib.Data.Fin.SuccPred

@[expose] public section

namespace B0062

open scoped Pointwise

noncomputable section

section

variable {G : Type*} [Group G] [DecidableEq G]

open scoped Classical in
def tiles (T : Finset G) (C : Set G) (Ω : Finset G) : Finset G :=
  (T⁻¹ * Ω).filter fun c => c ∈ C ∧ ∀ t ∈ T, t * c ∈ Ω

theorem mem_tiles {T : Finset G} {C : Set G} {Ω : Finset G} (hT : T.Nonempty) {c : G} :
    c ∈ tiles T C Ω ↔ c ∈ C ∧ ∀ t ∈ T, t * c ∈ Ω := by
  unfold tiles
  simp only [Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    obtain ⟨t, ht⟩ := hT
    exact Finset.mem_mul.mpr ⟨t⁻¹, Finset.inv_mem_inv ht, t * c, h.2 t ht, by group⟩

theorem card_le_tiles_mul_add {T : Finset G} {C : Set G} (hTC : IsTiling T C) (hT : T.Nonempty)
    (Ω : Finset G) : Ω.card ≤ (tiles T C Ω).card * T.card + (bdry (T * T⁻¹) Ω).card := by
  have hsub : Ω ⊆ ((tiles T C Ω).biUnion fun c => T.image (· * c)) ∪ bdry (T * T⁻¹) Ω := by
    intro x hx
    obtain ⟨⟨t, c⟩, ⟨ht, hc, htc⟩, -⟩ := hTC x
    change t ∈ T at ht
    change c ∈ C at hc
    change t * c = x at htc
    by_cases hall : ∀ t' ∈ T, t' * c ∈ Ω
    · apply Finset.mem_union_left
      exact Finset.mem_biUnion.mpr
        ⟨c, (mem_tiles hT).mpr ⟨hc, hall⟩, Finset.mem_image.mpr ⟨t, ht, htc⟩⟩
    · apply Finset.mem_union_right
      push Not at hall
      obtain ⟨t', ht', hout⟩ := hall
      rw [mem_bdry]
      refine ⟨hx, t' * t⁻¹, Finset.mem_mul.mpr ⟨t', ht', t⁻¹, Finset.inv_mem_inv ht, rfl⟩, ?_⟩
      have h1 : t' * t⁻¹ * x = t' * c := by
        rw [← htc]
        group
      rw [h1]
      exact hout
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 : ((tiles T C Ω).biUnion fun c => T.image (· * c)).card ≤
      (tiles T C Ω).card * T.card := by
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ c ∈ tiles T C Ω, (T.image (· * c)).card ≤ ∑ _c ∈ tiles T C Ω, T.card :=
          Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ = (tiles T C Ω).card * T.card := by rw [Finset.sum_const, smul_eq_mul]
  exact h1.trans (Nat.add_le_add_right h2 _)

theorem exists_conjugator (α : G ≃* G) {T : Finset G} {C : Set G} (hTC : IsTiling T C)
    (hT : T.Nonempty) (Ω : Finset G) :
    ∃ τ : Equiv.Perm Ω, ∀ g : G,
      (hammingDist (τ * translationPerm Ω g * τ⁻¹) (translationPerm Ω (α g)) : ℝ) ≤
        (bdry (T * T⁻¹) Ω).card + (bdry (T.image α * (T.image α)⁻¹) Ω).card +
          (Ω.card : ℝ) / T.card * (bdry {g} T).card := by
  set C₁ := tiles T C Ω
  set C₂ := tiles (T.image α) (α '' C) Ω
  have hTC₂ : IsTiling (T.image α) (α '' C) := hTC.image α
  have hT₂ : (T.image α).Nonempty := hT.image _
  set M := min C₁.card C₂.card
  let c : Fin M → G := fun k => (C₁.equivFin.symm (Fin.castLE (min_le_left _ _) k)).1
  let d : Fin M → G := fun k => (C₂.equivFin.symm (Fin.castLE (min_le_right _ _) k)).1
  have hc : ∀ k, c k ∈ C₁ := fun k => (C₁.equivFin.symm _).2
  have hd : ∀ k, d k ∈ C₂ := fun k => (C₂.equivFin.symm _).2
  have hc_inj : Function.Injective c := by
    intro k k' h
    have h1 := Subtype.ext h
    rw [Equiv.apply_eq_iff_eq] at h1
    exact Fin.castLE_injective _ h1
  have hd_inj : Function.Injective d := by
    intro k k' h
    have h1 := Subtype.ext h
    rw [Equiv.apply_eq_iff_eq] at h1
    exact Fin.castLE_injective _ h1
  have hcΩ : ∀ (t : T) (k : Fin M), (t : G) * c k ∈ Ω := fun t k =>
    ((mem_tiles hT).mp (hc k)).2 t t.2
  have hdΩ : ∀ (t : T) (k : Fin M), α t * d k ∈ Ω := fun t k =>
    ((mem_tiles hT₂).mp (hd k)).2 (α t) (Finset.mem_image_of_mem _ t.2)
  let f₁ : T × Fin M → Ω := fun p => ⟨p.1 * c p.2, hcΩ p.1 p.2⟩
  let f₂ : T × Fin M → Ω := fun p => ⟨α p.1 * d p.2, hdΩ p.1 p.2⟩
  have hf₁ : Function.Injective f₁ := by
    rintro ⟨t, k⟩ ⟨t', k'⟩ h
    have h1 : (t : G) * c k = t' * c k' := congrArg Subtype.val h
    obtain ⟨_, -, hu⟩ := hTC ((t : G) * c k)
    have e1 := hu ((t : G), c k) ⟨t.2, ((mem_tiles hT).mp (hc k)).1, rfl⟩
    have e2 := hu ((t' : G), c k') ⟨t'.2, ((mem_tiles hT).mp (hc k')).1, h1.symm⟩
    have e3 := e1.trans e2.symm
    simp only [Prod.mk.injEq] at e3
    rw [Subtype.ext e3.1, hc_inj e3.2]
  have hf₂ : Function.Injective f₂ := by
    rintro ⟨t, k⟩ ⟨t', k'⟩ h
    have h1 : α t * d k = α t' * d k' := congrArg Subtype.val h
    obtain ⟨_, -, hu⟩ := hTC₂ (α t * d k)
    have e1 := hu (α t, d k)
      ⟨Finset.mem_image_of_mem _ t.2, ((mem_tiles hT₂).mp (hd k)).1, rfl⟩
    have e2 := hu (α t', d k')
      ⟨Finset.mem_image_of_mem _ t'.2, ((mem_tiles hT₂).mp (hd k')).1, h1.symm⟩
    have e3 := e1.trans e2.symm
    simp only [Prod.mk.injEq] at e3
    rw [Subtype.ext (α.injective e3.1), hd_inj e3.2]
  obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair f₁ f₂ hf₁ hf₂
  refine ⟨τ, fun g => ?_⟩
  have hgood : ∀ p : T × Fin M, g * (p.1 : G) ∈ T →
      (τ * translationPerm Ω g * τ⁻¹) (f₂ p) = translationPerm Ω (α g) (f₂ p) := by
    intro p hp
    have hτinv : τ⁻¹ (f₂ p) = f₁ p := by
      rw [Equiv.Perm.inv_eq_iff_eq, hτ]
    have hg1 : g * ((f₁ p : Ω) : G) ∈ Ω := by
      show g * ((p.1 : G) * c p.2) ∈ Ω
      rw [← mul_assoc]
      exact hcΩ ⟨_, hp⟩ p.2
    have hσ1 : translationPerm Ω g (f₁ p) = f₁ (⟨_, hp⟩, p.2) := by
      apply Subtype.ext
      rw [translationPerm_apply _ _ _ hg1]
      show g * ((p.1 : G) * c p.2) = g * p.1 * c p.2
      rw [mul_assoc]
    have hg2 : α g * ((f₂ p : Ω) : G) ∈ Ω := by
      show α g * (α p.1 * d p.2) ∈ Ω
      rw [← mul_assoc, ← map_mul]
      exact hdΩ ⟨_, hp⟩ p.2
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hτinv, hσ1, hτ]
    apply Subtype.ext
    rw [translationPerm_apply _ _ _ hg2]
    show α (g * p.1) * d p.2 = α g * (α p.1 * d p.2)
    rw [map_mul, mul_assoc]
  have hbad : (Finset.univ.filter fun y =>
      (τ * translationPerm Ω g * τ⁻¹) y ≠ translationPerm Ω (α g) y) ⊆
      (Finset.univ \ Finset.univ.image f₂) ∪
        (Finset.univ.filter fun p : T × Fin M => g * (p.1 : G) ∉ T).image f₂ := by
    intro y hy
    rw [Finset.mem_filter] at hy
    by_cases hy2 : y ∈ Finset.univ.image f₂
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hy2
      apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      intro hp
      exact hy.2 (hgood p hp)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy2⟩)
  have hcard1 : (Finset.univ \ Finset.univ.image f₂).card + T.card * M = Ω.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Finset.univ.image f₂))
    rw [Finset.card_image_of_injective _ hf₂] at h1
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] at h1
    exact h1
  have hcard2 : ((Finset.univ.filter fun p : T × Fin M => g * (p.1 : G) ∉ T).image f₂).card ≤
      (bdry {g} T).card * M := by
    refine Finset.card_image_le.trans ?_
    have h1 : (Finset.univ.filter fun p : T × Fin M => g * (p.1 : G) ∉ T).card ≤
        ((bdry {g} T) ×ˢ (Finset.univ : Finset (Fin M))).card := by
      refine Finset.card_le_card_of_injOn (fun p => ((p.1 : G), p.2)) ?_ ?_
      · intro p hp
        rw [Finset.mem_coe, Finset.mem_filter] at hp
        rw [Finset.mem_coe, Finset.mem_product, mem_bdry]
        exact ⟨⟨p.1.2, g, Finset.mem_singleton_self g, hp.2⟩, Finset.mem_univ _⟩
      · rintro ⟨t, k⟩ - ⟨t', k'⟩ - h
        simp only [Prod.mk.injEq] at h
        rw [Subtype.ext h.1, h.2]
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at h1
    exact h1
  have hM1 : T.card * M ≤ Ω.card := by
    have h1 := Fintype.card_le_of_injective f₁ hf₁
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] at h1
    exact h1
  have hcov1 : Ω.card ≤ C₁.card * T.card + (bdry (T * T⁻¹) Ω).card :=
    card_le_tiles_mul_add hTC hT Ω
  have hcov2 : Ω.card ≤ C₂.card * (T.image α).card +
      (bdry (T.image α * (T.image α)⁻¹) Ω).card :=
    card_le_tiles_mul_add hTC₂ hT₂ Ω
  rw [Finset.card_image_of_injective _ α.injective] at hcov2
  have hmain : hammingDist (τ * translationPerm Ω g * τ⁻¹) (translationPerm Ω (α g)) ≤
      (Finset.univ \ Finset.univ.image f₂).card + (bdry {g} T).card * M := by
    unfold hammingDist
    exact (Finset.card_le_card hbad).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left hcard2 _))
  have hsd : (Finset.univ \ Finset.univ.image f₂).card ≤
      (bdry (T * T⁻¹) Ω).card + (bdry (T.image α * (T.image α)⁻¹) Ω).card := by
    rcases le_total C₁.card C₂.card with h | h
    · have hM : T.card * M = T.card * C₁.card := by
        rw [show M = C₁.card from min_eq_left h]
      linarith
    · have hM : T.card * M = T.card * C₂.card := by
        rw [show M = C₂.card from min_eq_right h]
      linarith
  have hTpos : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  have hMle : (M : ℝ) ≤ (Ω.card : ℝ) / T.card := by
    rw [le_div_iff₀ hTpos]
    exact_mod_cast (show M * T.card ≤ Ω.card by rw [Nat.mul_comm]; exact hM1)
  have hmainR : (hammingDist (τ * translationPerm Ω g * τ⁻¹) (translationPerm Ω (α g)) : ℝ) ≤
      ((bdry (T * T⁻¹) Ω).card + (bdry (T.image α * (T.image α)⁻¹) Ω).card : ℕ) +
        ((bdry {g} T).card : ℝ) * M := by
    have := hmain.trans (Nat.add_le_add_right hsd _)
    exact_mod_cast this
  have hbM : ((bdry {g} T).card : ℝ) * M ≤ (Ω.card : ℝ) / T.card * (bdry {g} T).card := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hMle (Nat.cast_nonneg _)
  push_cast at hmainR
  linarith

end

end

end B0062
