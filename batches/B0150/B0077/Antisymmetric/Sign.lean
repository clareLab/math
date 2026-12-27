module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.GroupTheory.Perm.Sign

@[expose] public section

namespace B0077

open Finset Equiv

variable {r : ℕ} (A : Finset (Fin r × Fin r))

def rowSet (σ : Perm (Fin r)) : Finset (Fin r) := {i | (i, σ i) ∈ A}

def rowColumnSets (σ : Perm (Fin r)) : Finset (Fin r) × Finset (Fin r) :=
  (rowSet A σ, (rowSet A σ).image σ)

variable {A}

theorem mem_rowSet {σ : Perm (Fin r)} {i : Fin r} : i ∈ rowSet A σ ↔ (i, σ i) ∈ A := by
  simp [rowSet]

theorem mem_iff_of_rowSet_eq {σ τ : Perm (Fin r)} (h : rowSet A σ = rowSet A τ) (i : Fin r) :
    (i, σ i) ∈ A ↔ (i, τ i) ∈ A := by
  rw [← mem_rowSet, h, mem_rowSet]

theorem rowSet_eq_of {σ τ : Perm (Fin r)} (h : rowColumnSets A σ = rowColumnSets A τ) :
    rowSet A σ = rowSet A τ :=
  congrArg Prod.fst h

theorem mem_of_apply_eq {σ τ : Perm (Fin r)} (h : rowColumnSets A σ = rowColumnSets A τ)
    {i k : Fin r} (hik : σ i = τ k) (hi : (i, σ i) ∈ A) : (k, τ k) ∈ A := by
  have hmem : σ i ∈ (rowSet A σ).image σ := mem_image_of_mem σ (mem_rowSet.mpr hi)
  rw [show (rowSet A σ).image σ = (rowSet A τ).image τ from congrArg Prod.snd h] at hmem
  obtain ⟨k', hk', hk'eq⟩ := mem_image.mp hmem
  rw [hik] at hk'eq
  rw [← τ.injective hk'eq]
  exact mem_rowSet.mp hk'

theorem mem_iff_of_apply_eq {σ τ : Perm (Fin r)} (h : rowColumnSets A σ = rowColumnSets A τ)
    {i k : Fin r} (hik : σ i = τ k) : (i, σ i) ∈ A ↔ (k, τ k) ∈ A :=
  ⟨mem_of_apply_eq h hik, mem_of_apply_eq h.symm hik.symm⟩

variable (A)

def piecewiseFun (σ τ : Perm (Fin r)) : Fin r → Fin r :=
  fun i => if (i, σ i) ∈ A then σ i else τ i

variable {A}

theorem piecewiseFun_injective {σ τ : Perm (Fin r)}
    (h : rowColumnSets A σ = rowColumnSets A τ) : Function.Injective (piecewiseFun A σ τ) := by
  have hr := rowSet_eq_of h
  intro i k hik
  simp only [piecewiseFun] at hik
  split_ifs at hik with hi hk hk
  · exact σ.injective hik
  · exact absurd ((mem_iff_of_rowSet_eq hr k).mpr (mem_of_apply_eq h hik hi)) hk
  · exact absurd ((mem_iff_of_rowSet_eq hr i).mpr (mem_of_apply_eq h hik.symm hk)) hi
  · exact τ.injective hik

variable (A)

noncomputable def piecewise (σ τ : Perm (Fin r)) : Perm (Fin r) :=
  if h : rowColumnSets A σ = rowColumnSets A τ then
    Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (piecewiseFun_injective h))
  else σ

variable {A}

theorem piecewise_apply {σ τ : Perm (Fin r)} (h : rowColumnSets A σ = rowColumnSets A τ)
    (i : Fin r) : piecewise A σ τ i = if (i, σ i) ∈ A then σ i else τ i := by
  simp [piecewise, h, piecewiseFun]

theorem piecewise_apply_of_mem {σ τ : Perm (Fin r)} (h : rowColumnSets A σ = rowColumnSets A τ)
    {i : Fin r} (hi : (i, σ i) ∈ A) : piecewise A σ τ i = σ i := by
  rw [piecewise_apply h, ite_eq_left hi]

theorem piecewise_apply_of_notMem {σ τ : Perm (Fin r)}
    (h : rowColumnSets A σ = rowColumnSets A τ) {i : Fin r} (hi : (i, σ i) ∉ A) :
    piecewise A σ τ i = τ i := by
  rw [piecewise_apply h, ite_eq_right hi]

theorem rowSet_piecewise {σ τ : Perm (Fin r)} (h : rowColumnSets A σ = rowColumnSets A τ) :
    rowSet A (piecewise A σ τ) = rowSet A σ := by
  ext i
  rw [mem_rowSet, mem_rowSet]
  by_cases hi : (i, σ i) ∈ A
  · rw [piecewise_apply_of_mem h hi]
  · rw [piecewise_apply_of_notMem h hi]
    exact (mem_iff_of_rowSet_eq (rowSet_eq_of h) i).symm

theorem rowColumnSets_piecewise {σ τ : Perm (Fin r)}
    (h : rowColumnSets A σ = rowColumnSets A τ) :
    rowColumnSets A (piecewise A σ τ) = rowColumnSets A σ := by
  have hr := rowSet_piecewise h
  simp only [rowColumnSets, hr, Prod.mk.injEq, true_and]
  refine Finset.image_congr fun i hi => ?_
  exact piecewise_apply_of_mem h (mem_rowSet.mp hi)

theorem piecewise_self (σ : Perm (Fin r)) : piecewise A σ σ = σ := by
  ext i
  rw [piecewise_apply rfl]
  split_ifs <;> rfl

theorem piecewise_piecewise_left {σ τ ρ : Perm (Fin r)}
    (h₁ : rowColumnSets A σ = rowColumnSets A τ) (h₂ : rowColumnSets A τ = rowColumnSets A ρ) :
    piecewise A (piecewise A σ τ) ρ = piecewise A σ ρ := by
  have h₃ : rowColumnSets A (piecewise A σ τ) = rowColumnSets A ρ :=
    (rowColumnSets_piecewise h₁).trans (h₁.trans h₂)
  ext i
  by_cases hi : (i, σ i) ∈ A
  · have hi' : (i, piecewise A σ τ i) ∈ A := by rw [piecewise_apply_of_mem h₁ hi]; exact hi
    rw [piecewise_apply_of_mem h₃ hi', piecewise_apply_of_mem h₁ hi,
      piecewise_apply_of_mem (h₁.trans h₂) hi]
  · have hi' : (i, piecewise A σ τ i) ∉ A := by
      rw [← mem_rowSet, rowSet_piecewise h₁, mem_rowSet]
      exact hi
    rw [piecewise_apply_of_notMem h₃ hi', piecewise_apply_of_notMem (h₁.trans h₂) hi]

theorem piecewise_piecewise_right {σ τ ρ : Perm (Fin r)}
    (h₁ : rowColumnSets A σ = rowColumnSets A τ) (h₂ : rowColumnSets A τ = rowColumnSets A ρ) :
    piecewise A σ (piecewise A τ ρ) = piecewise A σ ρ := by
  have h₃ : rowColumnSets A σ = rowColumnSets A (piecewise A τ ρ) :=
    h₁.trans (rowColumnSets_piecewise h₂).symm
  ext i
  by_cases hi : (i, σ i) ∈ A
  · rw [piecewise_apply_of_mem h₃ hi, piecewise_apply_of_mem (h₁.trans h₂) hi]
  · have hi' : (i, τ i) ∉ A := by rwa [← mem_iff_of_rowSet_eq (rowSet_eq_of h₁) i]
    rw [piecewise_apply_of_notMem h₃ hi, piecewise_apply_of_notMem (h₁.trans h₂) hi,
      piecewise_apply_of_notMem h₂ hi']

theorem sign_piecewise_mul_sign_piecewise {σ τ : Perm (Fin r)}
    (h : rowColumnSets A σ = rowColumnSets A τ) :
    Perm.sign (piecewise A σ τ) * Perm.sign (piecewise A τ σ) =
      Perm.sign σ * Perm.sign τ := by
  have hr := rowSet_eq_of h
  obtain ⟨ρ, hρ⟩ : ∃ ρ, piecewise A σ τ = σ * ρ :=
    ⟨σ⁻¹ * piecewise A σ τ, by rw [mul_inv_cancel_left]⟩
  obtain ⟨ρ', hρ'⟩ : ∃ ρ', piecewise A τ σ = τ * ρ' :=
    ⟨τ⁻¹ * piecewise A τ σ, by rw [mul_inv_cancel_left]⟩
  have hinv : ρ * ρ' = 1 := by
    refine Equiv.ext fun i => ?_
    have h₁ : τ (ρ' i) = piecewise A τ σ i := by rw [hρ']; rfl
    have h₂ : σ (ρ (ρ' i)) = piecewise A σ τ (ρ' i) := by rw [hρ]; rfl
    apply σ.injective
    rw [Perm.mul_apply, Perm.one_apply, h₂]
    by_cases hi : (i, τ i) ∈ A
    · rw [piecewise_apply_of_mem h.symm hi] at h₁
      rw [τ.injective h₁]
      exact piecewise_apply_of_mem h ((mem_iff_of_rowSet_eq hr i).mpr hi)
    · rw [piecewise_apply_of_notMem h.symm hi] at h₁
      have hk : (ρ' i, σ (ρ' i)) ∉ A := by
        rw [mem_iff_of_rowSet_eq hr, mem_iff_of_apply_eq h.symm h₁, mem_iff_of_rowSet_eq hr]
        exact hi
      rw [piecewise_apply_of_notMem h hk, h₁]
  have hs : Perm.sign ρ * Perm.sign ρ' = 1 := by
    rw [← Perm.sign_mul, hinv, Perm.sign_one]
  rw [hρ, hρ', Perm.sign_mul, Perm.sign_mul]
  calc Perm.sign σ * Perm.sign ρ * (Perm.sign τ * Perm.sign ρ')
      = Perm.sign σ * Perm.sign τ * (Perm.sign ρ * Perm.sign ρ') := by ac_rfl
    _ = Perm.sign σ * Perm.sign τ := by rw [hs, mul_one]

variable (A)

noncomputable def classRepresentative (c : Finset (Fin r) × Finset (Fin r)) : Perm (Fin r) :=
  if h : ∃ σ, rowColumnSets A σ = c then h.choose else 1

noncomputable def leftFactorSet (c : Finset (Fin r) × Finset (Fin r)) : Finset (Perm (Fin r)) :=
  {τ | rowColumnSets A τ = c ∧ piecewise A τ (classRepresentative A c) = τ}

noncomputable def rightFactorSet (c : Finset (Fin r) × Finset (Fin r)) : Finset (Perm (Fin r)) :=
  {τ | rowColumnSets A τ = c ∧ piecewise A (classRepresentative A c) τ = τ}

abbrev EqualCardPairs (r : ℕ) := {c : Finset (Fin r) × Finset (Fin r) // #c.1 = #c.2}

variable {A}

theorem card_rowColumnSets (σ : Perm (Fin r)) :
    #(rowColumnSets A σ).1 = #(rowColumnSets A σ).2 :=
  (card_image_of_injective _ σ.injective).symm

theorem sum_sign_mul_eq_sum_classes (a b : Perm (Fin r) → ℂ)
    (ha : ∀ σ τ, rowColumnSets A σ = rowColumnSets A τ → a (piecewise A σ τ) = a σ)
    (hb : ∀ σ τ, rowColumnSets A σ = rowColumnSets A τ → b (piecewise A τ σ) = b σ) :
    ∑ σ, ((Perm.sign σ : ℤ) : ℂ) * a σ * b σ =
      ∑ c : EqualCardPairs r, (∑ τ ∈ leftFactorSet A c.1, ((Perm.sign τ : ℤ) : ℂ) * a τ) *
        (((Perm.sign (classRepresentative A c.1) : ℤ) : ℂ) *
          ∑ τ ∈ rightFactorSet A c.1, ((Perm.sign τ : ℤ) : ℂ) * b τ) := by
  let g : Perm (Fin r) → EqualCardPairs r := fun σ => ⟨rowColumnSets A σ, card_rowColumnSets σ⟩
  rw [← Finset.sum_fiberwise Finset.univ g]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : ∃ σ, rowColumnSets A σ = c.1
  · set ρ := classRepresentative A c.1 with hρdef
    have hρ : rowColumnSets A ρ = c.1 := by
      rw [hρdef, classRepresentative, dite_eq_left hc]
      exact hc.choose_spec
    rw [Finset.mul_sum, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_nbij' (fun σ => (piecewise A σ ρ, piecewise A ρ σ))
      (fun p => piecewise A p.1 p.2) ?_ ?_ ?_ ?_ ?_
    · intro σ hσ
      have hσ' : rowColumnSets A σ = c.1 := by
        simpa [g, Subtype.ext_iff] using hσ
      have h₁ : rowColumnSets A σ = rowColumnSets A ρ := hσ'.trans hρ.symm
      simp only [leftFactorSet, rightFactorSet, Finset.mem_product, Finset.mem_filter,
        Finset.mem_univ, true_and, ← hρdef]
      refine ⟨⟨(rowColumnSets_piecewise h₁).trans hσ', ?_⟩,
        ⟨(rowColumnSets_piecewise h₁.symm).trans hρ, ?_⟩⟩
      · exact piecewise_piecewise_left h₁ rfl
      · exact piecewise_piecewise_right rfl h₁.symm
    · intro p hp
      simp only [leftFactorSet, rightFactorSet, Finset.mem_product, Finset.mem_filter,
        Finset.mem_univ, true_and, ← hρdef] at hp
      have h₁ : rowColumnSets A p.1 = rowColumnSets A p.2 := hp.1.1.trans hp.2.1.symm
      simp only [g, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.ext_iff]
      exact (rowColumnSets_piecewise h₁).trans hp.1.1
    · intro σ hσ
      have hσ' : rowColumnSets A σ = c.1 := by
        simpa [g, Subtype.ext_iff] using hσ
      have h₁ : rowColumnSets A σ = rowColumnSets A ρ := hσ'.trans hρ.symm
      simp only
      rw [piecewise_piecewise_left h₁ (rowColumnSets_piecewise h₁.symm).symm,
        piecewise_piecewise_right h₁ h₁.symm, piecewise_self]
    · intro p hp
      simp only [leftFactorSet, rightFactorSet, Finset.mem_product, Finset.mem_filter,
        Finset.mem_univ, true_and, ← hρdef] at hp
      have h₁ : rowColumnSets A p.1 = rowColumnSets A p.2 := hp.1.1.trans hp.2.1.symm
      have h₂ : rowColumnSets A p.2 = rowColumnSets A ρ := hp.2.1.trans hρ.symm
      have h₃ : rowColumnSets A ρ = rowColumnSets A p.1 := hρ.trans hp.1.1.symm
      rw [piecewise_piecewise_left h₁ h₂, hp.1.2, piecewise_piecewise_right h₃ h₁, hp.2.2]
    · intro σ hσ
      have hσ' : rowColumnSets A σ = c.1 := by
        simpa [g, Subtype.ext_iff] using hσ
      have h₁ : rowColumnSets A σ = rowColumnSets A ρ := hσ'.trans hρ.symm
      rw [ha σ ρ h₁, hb σ ρ h₁]
      have hs := sign_piecewise_mul_sign_piecewise h₁
      have hs' : ((Perm.sign σ : ℤ) : ℂ) = ((Perm.sign ρ : ℤ) : ℂ) *
          (((Perm.sign (piecewise A σ ρ) : ℤ) : ℂ) * ((Perm.sign (piecewise A ρ σ) : ℤ) : ℂ)) := by
        have hu : Perm.sign σ = Perm.sign ρ *
            (Perm.sign (piecewise A σ ρ) * Perm.sign (piecewise A ρ σ)) := by
          rw [hs, mul_left_comm, Int.units_mul_self, mul_one]
        rw [hu]
        push_cast
        ring
      rw [hs']
      ring
  · have hempty : leftFactorSet A c.1 = ∅ := by
      ext τ
      simp only [leftFactorSet, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false, not_and]
      exact fun h => absurd ⟨τ, h⟩ hc
    rw [hempty, Finset.sum_empty, zero_mul]
    refine Finset.sum_eq_zero fun σ hσ => absurd ⟨σ, ?_⟩ hc
    simpa [g, Subtype.ext_iff] using hσ

theorem card_equalCardPairs (r : ℕ) : Fintype.card (EqualCardPairs r) = (2 * r).choose r := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type,
    ← Nat.sum_range_choose_sq]
  have h₁ : ∀ I : Finset (Fin r),
      (∑ J : Finset (Fin r), if #I = #J then 1 else 0) = r.choose #I := by
    intro I
    rw [← Finset.card_filter]
    have hI : ({J | #I = #J} : Finset (Finset (Fin r))) = Finset.powersetCard #I Finset.univ := by
      ext J
      simp [Finset.mem_powersetCard, eq_comm]
    rw [hI, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  simp only [h₁]
  have h₂ := Finset.sum_powerset_apply_card (fun m => r.choose m)
    (x := (Finset.univ : Finset (Fin r)))
  rw [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at h₂
  rw [h₂]
  simp [sq]

end B0077
