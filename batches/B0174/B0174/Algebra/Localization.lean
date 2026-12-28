module

public import B0174.Abelian.CommutatorIdeal
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

namespace B0174

open Polynomial

noncomputable section

theorem mem_span_C_mul_X_sub_one {S K : Type*} [CommRing S] [CommRing K] [Algebra S K]
    (hS : Function.Injective (algebraMap S K)) (D : S) (d : K) (hd : algebraMap S K D * d = 1)
    (g : S[X]) (hg : g.eval₂ (algebraMap S K) d = 0) : g ∈ Ideal.span {C D * X - 1} := by
  set J := Ideal.span {C D * X - 1} with hJdef
  have hJ : ∀ f ∈ J, f.eval₂ (algebraMap S K) d = 0 := by
    intro f hf
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hf
    simp [eval₂_mul, hd]
  have hpow : ∀ k : ℕ, (C D * X) ^ k - 1 ∈ J := fun k =>
    Ideal.mem_span_singleton.mpr (by
      have h := sub_dvd_pow_sub_pow (C D * X) (1 : S[X]) k
      rwa [one_pow] at h)
  have key : ∀ f : S[X], ∃ (n : ℕ) (s : S), C D ^ n * f - C s ∈ J := by
    intro f
    induction f using Polynomial.induction_on' with
    | add f h hf hh =>
      obtain ⟨n₁, s₁, h₁⟩ := hf
      obtain ⟨n₂, s₂, h₂⟩ := hh
      refine ⟨n₁ + n₂, D ^ n₂ * s₁ + D ^ n₁ * s₂, ?_⟩
      have e : C D ^ (n₁ + n₂) * (f + h) - C (D ^ n₂ * s₁ + D ^ n₁ * s₂) =
          C D ^ n₂ * (C D ^ n₁ * f - C s₁) + C D ^ n₁ * (C D ^ n₂ * h - C s₂) := by
        simp only [map_add, map_mul, map_pow]
        ring
      rw [e]
      exact J.add_mem (J.mul_mem_left _ h₁) (J.mul_mem_left _ h₂)
    | monomial k a =>
      refine ⟨k, a, ?_⟩
      have e : C D ^ k * monomial k a - C a = C a * ((C D * X) ^ k - 1) := by
        rw [← C_mul_X_pow_eq_monomial]
        ring
      rw [e]
      exact J.mul_mem_left _ (hpow k)
  obtain ⟨n, s, hns⟩ := key g
  have hs : s = 0 := by
    have h0 := hJ _ hns
    simp only [eval₂_sub, eval₂_mul, eval₂_pow, eval₂_C, hg, mul_zero, zero_sub,
      neg_eq_zero] at h0
    exact hS (by rw [h0, map_zero])
  rw [hs, map_zero, sub_zero] at hns
  have e : g = -((C D * X) ^ n - 1) * g + X ^ n * (C D ^ n * g) := by ring
  rw [e]
  exact J.add_mem (J.mul_mem_right _ (J.neg_mem (hpow n))) (J.mul_mem_left _ hns)

variable {c : ℕ}

abbrev coordinateField (c : ℕ) := FractionRing (MvPolynomial (Fin c) ℂ)

theorem finSuccEquiv_rename_succ (D : MvPolynomial (Fin c) ℂ) :
    MvPolynomial.finSuccEquiv ℂ c (MvPolynomial.rename Fin.succ D) = Polynomial.C D := by
  induction D using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.rename_C, MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_C]
    rfl
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, MvPolynomial.rename_X, MvPolynomial.finSuccEquiv_X_succ, map_mul]

abbrev coordinateMap (c : ℕ) : MvPolynomial (Fin c) ℂ →+* coordinateField c :=
  algebraMap (MvPolynomial (Fin c) ℂ) (coordinateField c)

def localizationPoint (d : coordinateField c) : Fin (c + 1) → coordinateField c :=
  Fin.cons d fun i => coordinateMap c (MvPolynomial.X i)

@[simp] theorem localizationPoint_zero (d : coordinateField c) : localizationPoint d 0 = d := rfl

@[simp] theorem localizationPoint_succ (d : coordinateField c) (i : Fin c) :
    localizationPoint d i.succ = coordinateMap c (MvPolynomial.X i) := rfl

theorem aeval_eq_eval₂_finSuccEquiv (d : coordinateField c) (f : MvPolynomial (Fin (c + 1)) ℂ) :
    MvPolynomial.aeval (localizationPoint d) f =
      (MvPolynomial.finSuccEquiv ℂ c f).eval₂ (coordinateMap c) d := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_C]
    simp only [RingHom.coe_comp, Function.comp_apply, eval₂_C]
    exact IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin c) ℂ) (coordinateField c) a
  | add p q hp hq => rw [map_add, map_add, hp, hq, eval₂_add]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, eval₂_mul, MvPolynomial.aeval_X]
    congr 1
    induction i using Fin.cases with
    | zero => rw [MvPolynomial.finSuccEquiv_X_zero, eval₂_X, localizationPoint_zero]
    | succ j => rw [MvPolynomial.finSuccEquiv_X_succ, eval₂_C, localizationPoint_succ]

theorem mem_span_rename_mul_X_sub_one (D : MvPolynomial (Fin c) ℂ) (hD : D ≠ 0)
    (f : MvPolynomial (Fin (c + 1)) ℂ)
    (hf : MvPolynomial.aeval (localizationPoint (coordinateMap c D)⁻¹) f = 0) :
    f ∈ Ideal.span {MvPolynomial.rename Fin.succ D * MvPolynomial.X 0 - 1} := by
  have hinj : Function.Injective (coordinateMap c) := IsFractionRing.injective _ _
  have hd : coordinateMap c D * (coordinateMap c D)⁻¹ = 1 :=
    mul_inv_cancel₀ fun h => hD (hinj (by rw [h, map_zero]))
  rw [aeval_eq_eval₂_finSuccEquiv] at hf
  have hmem := mem_span_C_mul_X_sub_one hinj D _ hd _ hf
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hmem
  refine Ideal.mem_span_singleton'.mpr ⟨(MvPolynomial.finSuccEquiv ℂ c).symm a, ?_⟩
  apply (MvPolynomial.finSuccEquiv ℂ c).injective
  rw [map_mul, AlgEquiv.apply_symm_apply, map_sub, map_mul, finSuccEquiv_rename_succ,
    MvPolynomial.finSuccEquiv_X_zero, map_one, ha]

def abelianizationMap (c : ℕ) : FreeAlgebra ℂ (Fin c) →ₐ[ℂ] MvPolynomial (Fin c) ℂ :=
  FreeAlgebra.lift ℂ MvPolynomial.X

def shiftVariables (c : ℕ) : FreeAlgebra ℂ (Fin c) →ₐ[ℂ] FreeAlgebra ℂ (Fin (c + 1)) :=
  FreeAlgebra.lift ℂ fun i => FreeAlgebra.ι ℂ i.succ

def localizationIdeal (D : FreeAlgebra ℂ (Fin c)) : TwoSidedIdeal (FreeAlgebra ℂ (Fin (c + 1))) :=
  TwoSidedIdeal.span ({x | ∃ a b : Fin (c + 1), x = FreeAlgebra.ι ℂ a * FreeAlgebra.ι ℂ b -
    FreeAlgebra.ι ℂ b * FreeAlgebra.ι ℂ a} ∪ {shiftVariables c D * FreeAlgebra.ι ℂ 0 - 1})

def localizationEval (D : MvPolynomial (Fin c) ℂ) :
    FreeAlgebra ℂ (Fin (c + 1)) →ₐ[ℂ] coordinateField c :=
  FreeAlgebra.lift ℂ (localizationPoint (coordinateMap c D)⁻¹)

theorem abelianizationMap_surjective (c : ℕ) : Function.Surjective (abelianizationMap c) := by
  intro f
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨algebraMap ℂ _ a, by rw [AlgHom.commutes]; rfl⟩
  | add p q hp hq =>
    obtain ⟨x, rfl⟩ := hp
    obtain ⟨y, rfl⟩ := hq
    exact ⟨x + y, map_add _ _ _⟩
  | mul_X p i hp =>
    obtain ⟨x, rfl⟩ := hp
    exact ⟨x * FreeAlgebra.ι ℂ i, by rw [map_mul, abelianizationMap, FreeAlgebra.lift_ι_apply]⟩

theorem commutatorIdeal_le_localizationIdeal (D : FreeAlgebra ℂ (Fin c)) :
    commutatorIdeal ℂ (c + 1) ≤ localizationIdeal D := by
  rw [commutatorIdeal, TwoSidedIdeal.span_le]
  intro x hx
  exact TwoSidedIdeal.subset_span (Set.mem_union_left _ hx)

theorem mem_localizationIdeal (D : FreeAlgebra ℂ (Fin c)) (hD : abelianizationMap c D ≠ 0)
    (x : FreeAlgebra ℂ (Fin (c + 1))) (hx : localizationEval (abelianizationMap c D) x = 0) :
    x ∈ localizationIdeal D := by
  set π' : FreeAlgebra ℂ (Fin (c + 1)) →ₐ[ℂ] MvPolynomial (Fin (c + 1)) ℂ :=
    FreeAlgebra.lift ℂ fun i => (MvPolynomial.X i - MvPolynomial.C 0 :
      MvPolynomial (Fin (c + 1)) ℂ) with hπ'
  set ev := MvPolynomial.aeval (R := ℂ)
    (localizationPoint (coordinateMap c (abelianizationMap c D))⁻¹)
    with hev
  have hfac : localizationEval (abelianizationMap c D) = ev.comp π' := by
    refine FreeAlgebra.hom_ext (funext fun i => ?_)
    simp [localizationEval, hπ', hev]
  have hshift : π'.comp (shiftVariables c) =
      (MvPolynomial.rename Fin.succ).comp (abelianizationMap c) := by
    refine FreeAlgebra.hom_ext (funext fun i => ?_)
    simp [hπ', shiftVariables, abelianizationMap]
  have hf : ev (π' x) = 0 := by rw [← AlgHom.comp_apply, ← hfac, hx]
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp
    (mem_span_rename_mul_X_sub_one _ hD (π' x) hf)
  have hsurj : Function.Surjective π' := by
    have h : π' = abelianizationMap (c + 1) := by
      refine FreeAlgebra.hom_ext (funext fun i => ?_)
      simp [hπ', abelianizationMap]
    rw [h]
    exact abelianizationMap_surjective _
  obtain ⟨a', rfl⟩ := hsurj a
  set g := shiftVariables c D * FreeAlgebra.ι ℂ 0 - 1 with hg
  have hgmem : g ∈ localizationIdeal D :=
    TwoSidedIdeal.subset_span (Set.mem_union_right _ rfl)
  have hdiff : x - a' * g ∈ commutatorIdeal ℂ (c + 1) := by
    refine mem_commutatorIdeal_of_eq_zero 0 _ ?_
    change π' (x - a' * g) = 0
    have h2 : π' (shiftVariables c D) = MvPolynomial.rename Fin.succ (abelianizationMap c D) := by
      rw [← AlgHom.comp_apply, hshift, AlgHom.comp_apply]
    have h3 : π' (FreeAlgebra.ι ℂ 0) = MvPolynomial.X 0 := by simp [hπ']
    rw [map_sub, map_mul, hg, map_sub, map_mul, h2, h3, map_one, ha]
    simp [hπ']
  have e : x = (x - a' * g) + a' * g := by abel
  rw [e]
  exact (localizationIdeal D).add_mem (commutatorIdeal_le_localizationIdeal D hdiff)
    ((localizationIdeal D).mul_mem_left _ _ hgmem)

end

end B0174
