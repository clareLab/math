module

public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.Tactic.Bound

@[expose] public section

open Module Function
open scoped nonZeroDivisors Pointwise

namespace B0078

noncomputable section

namespace DetClass

variable {A L : Type*} [CommRing A] [Field L] [Algebra A L] [IsFractionRing A L]

section Basic

variable {Ω : Type*} [AddCommGroup Ω] [Module L Ω] [Module A Ω] [IsScalarTower A L Ω]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

variable [IsDomain A]

def detSpan (e : Basis ι L Ω) (P : Submodule A Ω) : Submodule A L :=
  Submodule.span A {x | ∃ v : ι → Ω, (∀ i, v i ∈ P) ∧ e.det v = x}

omit [IsDomain A] [IsFractionRing A L] [IsScalarTower A L Ω] in
lemma det_mem_detSpan (e : Basis ι L Ω) {P : Submodule A Ω} {v : ι → Ω} (hv : ∀ i, v i ∈ P) :
    e.det v ∈ detSpan e P :=
  Submodule.subset_span ⟨v, hv, rfl⟩

lemma det_eq_det_mul (e e' : Basis ι L Ω) (v : ι → Ω) : e'.det v = e'.det e * e.det v := by
  rw [Basis.det_apply, Basis.det_apply, Basis.det_apply, ← Matrix.det_mul,
    Basis.toMatrix_mul_toMatrix]

omit [IsDomain A] [IsFractionRing A L] [IsScalarTower A L Ω] in
lemma detSpan_eq_span_mul (e e' : Basis ι L Ω) (P : Submodule A Ω) :
    detSpan e' P = Submodule.span A {e'.det e} * detSpan e P := by
  rw [detSpan, detSpan, Submodule.span_mul_span]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.singleton_mul, Set.mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨e.det v, ⟨v, hv, rfl⟩, (det_eq_det_mul e e' v).symm⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨v, hv, det_eq_det_mul e e' v⟩

structure IsLat (e : Basis ι L Ω) (P : Submodule A Ω) : Prop where
  bound : ∃ d : A, d ≠ 0 ∧ ∀ p ∈ P, ∀ i, IsLocalization.IsInteger A (algebraMap A L d * e.repr p i)
  spans : ∃ c : A, c ≠ 0 ∧ ∀ i, algebraMap A L c • e i ∈ P

omit [IsFractionRing A L] [IsScalarTower A L Ω] in
lemma isFractional_detSpan {e : Basis ι L Ω} {P : Submodule A Ω} (h : IsLat e P) :
    IsFractional A⁰ (detSpan e P) := by
  obtain ⟨d, hd, hb⟩ := h.bound
  rw [detSpan, FractionalIdeal.isFractional_span_iff]
  refine ⟨d ^ Fintype.card ι, pow_mem (mem_nonZeroDivisors_of_ne_zero hd) _, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  have hb' : ∀ i j, ∃ y : A, algebraMap A L y = algebraMap A L d * e.repr (v j) i :=
    fun i j => hb (v j) (hv j) i
  choose a ha using hb'
  have hM : (algebraMap A L d) • e.toMatrix v = (Matrix.of a).map (algebraMap A L) := by
    ext i j
    simp only [Matrix.smul_apply, Basis.toMatrix_apply, smul_eq_mul, Matrix.map_apply,
      Matrix.of_apply]
    exact (ha i j).symm
  refine ⟨Matrix.det (Matrix.of a), ?_⟩
  rw [RingHom.map_det, RingHom.mapMatrix_apply, ← hM, Matrix.det_smul, Algebra.smul_def, map_pow,
    Basis.det_apply]

lemma det_smul_basis (e : Basis ι L Ω) (c : L) :
    e.det (fun i => c • e i) = c ^ Fintype.card ι := by
  rw [AlternatingMap.map_smul_univ, Basis.det_self, smul_eq_mul, mul_one, Finset.prod_const,
    Finset.card_univ]

omit [IsScalarTower A L Ω] [IsDomain A] in
lemma detSpan_ne_bot {e : Basis ι L Ω} {P : Submodule A Ω} (h : IsLat e P) : detSpan e P ≠ ⊥ := by
  obtain ⟨c, hc, hs⟩ := h.spans
  intro hbot
  have hmem := det_mem_detSpan e (v := fun i => algebraMap A L c • e i) hs
  rw [hbot, Submodule.mem_bot, det_smul_basis] at hmem
  exact pow_ne_zero _ ((map_ne_zero_iff _ (IsFractionRing.injective A L)).mpr hc) hmem

end Basic

section Dedekind

variable {Ω : Type*} [AddCommGroup Ω] [Module L Ω] [Module A Ω] [IsScalarTower A L Ω]
  {ι : Type*} [Fintype ι] [DecidableEq ι] [IsDedekindDomain A]

def frac (e : Basis ι L Ω) (P : Submodule A Ω) (h : IsLat e P) : FractionalIdeal A⁰ L :=
  ⟨detSpan e P, isFractional_detSpan h⟩

omit [IsFractionRing A L] [IsScalarTower A L Ω] in
lemma coe_frac (e : Basis ι L Ω) (P : Submodule A Ω) (h : IsLat e P) :
    (frac e P h : Submodule A L) = detSpan e P := rfl

omit [IsScalarTower A L Ω] in
lemma frac_ne_zero (e : Basis ι L Ω) (P : Submodule A Ω) (h : IsLat e P) : frac e P h ≠ 0 := by
  intro h0
  apply detSpan_ne_bot h
  rw [← coe_frac e P h, FractionalIdeal.coeToSubmodule_eq_bot]
  exact h0

def clsOf (e : Basis ι L Ω) (P : Submodule A Ω) (h : IsLat e P) : ClassGroup A :=
  ClassGroup.mk L (Units.mk0 (frac e P h) (frac_ne_zero e P h))

lemma clsOf_spanSingleton_mul (I : FractionalIdeal A⁰ L) (hI : I ≠ 0) {u : L} (hu : u ≠ 0)
    (h : FractionalIdeal.spanSingleton A⁰ u * I ≠ 0) :
    ClassGroup.mk L (Units.mk0 (FractionalIdeal.spanSingleton A⁰ u * I) h) =
      ClassGroup.mk L (Units.mk0 I hI) := by
  have hs : FractionalIdeal.spanSingleton A⁰ u ≠ 0 := by
    rw [Ne, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hu
  rw [Units.mk0_mul _ _ h, map_mul]
  have h1 : ClassGroup.mk L (Units.mk0 (FractionalIdeal.spanSingleton A⁰ u) hs) = 1 := by
    rw [ClassGroup.mk_eq_one_iff]
    exact ⟨⟨u, by rw [Units.val_mk0, FractionalIdeal.coeToSubmodule_spanSingleton]⟩⟩
  rw [h1, one_mul]

omit [IsScalarTower A L Ω] in
theorem clsOf_eq (e e' : Basis ι L Ω) {P : Submodule A Ω} (h : IsLat e P) (h' : IsLat e' P) :
    clsOf e' P h' = clsOf e P h := by
  have hfr : frac e' P h' = FractionalIdeal.spanSingleton A⁰ (e'.det e) * frac e P h := by
    apply FractionalIdeal.coeToSubmodule_injective
    dsimp only
    rw [coe_frac, FractionalIdeal.coeToSubmodule_mul, FractionalIdeal.coeToSubmodule_spanSingleton,
        coe_frac,
      detSpan_eq_span_mul e e' P]
  unfold clsOf
  have hu : e'.det e ≠ 0 := (e'.isUnit_det e).ne_zero
  have := clsOf_spanSingleton_mul (frac e P h) (frac_ne_zero e P h) hu
    (by rw [← hfr]; exact frac_ne_zero e' P h')
  rw [← this]
  congr 1
  exact Units.ext (by simp [hfr])

omit [IsFractionRing A L] [IsScalarTower A L Ω] [IsDedekindDomain A] in
lemma detSpan_reindex {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (e : Basis ι L Ω) (σ : ι ≃ ι')
    (P : Submodule A Ω) : detSpan (e.reindex σ) P = detSpan e P := by
  unfold detSpan
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, Basis.det_reindex]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v ∘ σ, fun i => hv _, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    refine ⟨v ∘ σ.symm, fun i => hv _, ?_⟩
    rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]

omit [IsFractionRing A L] [IsScalarTower A L Ω] [Fintype ι] [DecidableEq ι]
    [IsDedekindDomain A] in
lemma IsLat.reindex {ι' : Type*} [Fintype ι'] [DecidableEq ι'] {e : Basis ι L Ω} {P : Submodule A Ω}
    (h : IsLat e P) (σ : ι ≃ ι') : IsLat (e.reindex σ) P := by
  obtain ⟨d, hd, hb⟩ := h.bound
  obtain ⟨c, hc, hs⟩ := h.spans
  refine ⟨⟨d, hd, fun p hp i => ?_⟩, ⟨c, hc, fun i => ?_⟩⟩
  · rw [Basis.repr_reindex_apply]; exact hb p hp _
  · rw [Basis.reindex_apply]; exact hs _

omit [IsScalarTower A L Ω] in
lemma clsOf_reindex {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (e : Basis ι L Ω) (σ : ι ≃ ι')
    {P : Submodule A Ω} (h : IsLat e P) : clsOf (e.reindex σ) P (h.reindex σ) = clsOf e P h := by
  unfold clsOf
  congr 1
  exact Units.ext (FractionalIdeal.coeToSubmodule_injective (detSpan_reindex e σ P))

variable {Ω' : Type*} [AddCommGroup Ω'] [Module L Ω'] [Module A Ω'] [IsScalarTower A L Ω']

omit [IsFractionRing A L] [IsScalarTower A L Ω] [Fintype ι] [DecidableEq ι]
    [IsDedekindDomain A] [IsScalarTower A L Ω'] in
lemma IsLat.map {e : Basis ι L Ω} {P : Submodule A Ω} (h : IsLat e P) (φ : Ω ≃ₗ[L] Ω')
    {P' : Submodule A Ω'} (hP : ∀ x, x ∈ P ↔ φ x ∈ P') : IsLat (e.map φ) P' := by
  obtain ⟨d, hd, hb⟩ := h.bound
  obtain ⟨c, hc, hs⟩ := h.spans
  refine ⟨⟨d, hd, fun p hp i => ?_⟩, ⟨c, hc, fun i => ?_⟩⟩
  · rw [Basis.map_repr, LinearEquiv.trans_apply]
    exact hb _ ((hP _).mpr (by rwa [LinearEquiv.apply_symm_apply])) i
  · rw [Basis.map_apply, ← map_smul]
    exact (hP _).mp (hs i)

omit [IsFractionRing A L] [IsScalarTower A L Ω] [IsDedekindDomain A]
    [IsScalarTower A L Ω'] in
lemma detSpan_map (e : Basis ι L Ω) (φ : Ω ≃ₗ[L] Ω') {P : Submodule A Ω} {P' : Submodule A Ω'}
    (hP : ∀ x, x ∈ P ↔ φ x ∈ P') : detSpan (e.map φ) P' = detSpan e P := by
  unfold detSpan
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, Basis.det_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨φ.symm ∘ v, fun i => (hP _).mpr (by simpa using hv i), rfl⟩
  · rintro ⟨v, hv, rfl⟩
    refine ⟨φ ∘ v, fun i => (hP _).mp (hv i), ?_⟩
    congr 1
    funext i
    simp

omit [IsScalarTower A L Ω] [IsScalarTower A L Ω'] in
lemma clsOf_map (e : Basis ι L Ω) (φ : Ω ≃ₗ[L] Ω') {P : Submodule A Ω} {P' : Submodule A Ω'}
    (hP : ∀ x, x ∈ P ↔ φ x ∈ P') (h : IsLat e P) :
    clsOf (e.map φ) P' (h.map φ hP) = clsOf e P h := by
  unfold clsOf
  congr 1
  exact Units.ext (FractionalIdeal.coeToSubmodule_injective (detSpan_map e φ hP))

end Dedekind

section Prod

variable {Ω₁ Ω₃ : Type*} [AddCommGroup Ω₁] [Module L Ω₁] [Module A Ω₁] [IsScalarTower A L Ω₁]
  [AddCommGroup Ω₃] [Module L Ω₃] [Module A Ω₃] [IsScalarTower A L Ω₃]
  {ι₁ ι₃ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₃] [DecidableEq ι₃]

variable [IsDomain A]

lemma det_prod_elim (e₁ : Basis ι₁ L Ω₁) (e₃ : Basis ι₃ L Ω₃) (x : ι₁ → Ω₁) (y : ι₃ → Ω₃) :
    (e₁.prod e₃).det (Sum.elim (fun a => (x a, (0 : Ω₃))) (fun b => ((0 : Ω₁), y b))) =
      e₁.det x * e₃.det y := by
  rw [Basis.det_apply, Basis.det_apply, Basis.det_apply]
  have : (e₁.prod e₃).toMatrix (Sum.elim (fun a => (x a, (0 : Ω₃))) (fun b => ((0 : Ω₁), y b))) =
      Matrix.fromBlocks (e₁.toMatrix x) 0 0 (e₃.toMatrix y) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Basis.toMatrix_apply, Basis.prod_repr_inl, Basis.prod_repr_inr]
  rw [this, Matrix.det_fromBlocks_zero₂₁]

omit [IsFractionRing A L] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₃] [DecidableEq ι₃] in
lemma IsLat.prod {e₁ : Basis ι₁ L Ω₁} {e₃ : Basis ι₃ L Ω₃} {P₁ : Submodule A Ω₁}
    {P₃ : Submodule A Ω₃} (h₁ : IsLat e₁ P₁) (h₃ : IsLat e₃ P₃) :
    IsLat (e₁.prod e₃) (P₁.prod P₃) := by
  obtain ⟨d₁, hd₁, hb₁⟩ := h₁.bound
  obtain ⟨c₁, hc₁, hs₁⟩ := h₁.spans
  obtain ⟨d₃, hd₃, hb₃⟩ := h₃.bound
  obtain ⟨c₃, hc₃, hs₃⟩ := h₃.spans
  refine ⟨⟨d₁ * d₃, mul_ne_zero hd₁ hd₃, fun p hp i => ?_⟩,
    ⟨c₁ * c₃, mul_ne_zero hc₁ hc₃, fun i => ?_⟩⟩
  · rcases i with i | i
    · rw [Basis.prod_repr_inl, map_mul, mul_comm (algebraMap A L d₁), mul_assoc]
      obtain ⟨a, ha⟩ := hb₁ p.1 hp.1 i
      exact ⟨d₃ * a, by rw [map_mul, ha]⟩
    · rw [Basis.prod_repr_inr, map_mul, mul_assoc]
      obtain ⟨a, ha⟩ := hb₃ p.2 hp.2 i
      exact ⟨d₁ * a, by rw [map_mul, ha]⟩
  · rcases i with i | i
    · refine ⟨?_, ?_⟩
      · rw [Prod.smul_fst, Basis.prod_apply_inl_fst, map_mul, mul_comm, mul_smul,
          algebraMap_smul]
        exact P₁.smul_mem _ (hs₁ i)
      · rw [Prod.smul_snd, Basis.prod_apply_inl_snd, smul_zero]; exact P₃.zero_mem
    · refine ⟨?_, ?_⟩
      · rw [Prod.smul_fst, Basis.prod_apply_inr_fst, smul_zero]; exact P₁.zero_mem
      · rw [Prod.smul_snd, Basis.prod_apply_inr_snd, map_mul, mul_smul, algebraMap_smul]
        exact P₃.smul_mem _ (hs₃ i)

omit [IsFractionRing A L] [IsScalarTower A L Ω₁] [IsScalarTower A L Ω₃] [IsDomain A] in
lemma det_piecewise_mem (e₁ : Basis ι₁ L Ω₁) (e₃ : Basis ι₃ L Ω₃) {P₁ : Submodule A Ω₁}
    {P₃ : Submodule A Ω₃} (s : Finset (ι₁ ⊕ ι₃)) (x : ι₁ ⊕ ι₃ → Ω₁) (y : ι₁ ⊕ ι₃ → Ω₃)
    (hx : ∀ j, x j ∈ P₁) (hy : ∀ j, y j ∈ P₃) :
    (e₁.prod e₃).det (s.piecewise (fun j => (x j, (0 : Ω₃))) (fun j => ((0 : Ω₁), y j))) ∈
      detSpan e₁ P₁ * detSpan e₃ P₃ := by
  classical
  set w := s.piecewise (fun j => (x j, (0 : Ω₃))) (fun j => ((0 : Ω₁), y j)) with hw
  by_cases hcard : s.card = Fintype.card ι₁
  · have hβc : Fintype.card ι₃ = Fintype.card {j // j ∉ s} := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_sum, hcard]; omega
    let α : ι₁ ≃ {j // j ∈ s} := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hcard])
    let β : ι₃ ≃ {j // j ∉ s} := Fintype.equivOfCardEq hβc
    let τ : ι₁ ⊕ ι₃ ≃ ι₁ ⊕ ι₃ := (Equiv.sumCongr α β).trans (Equiv.sumCompl fun j => j ∈ s)
    have hτ : w ∘ τ = Sum.elim (fun a => (x (α a), (0 : Ω₃))) (fun b => ((0 : Ω₁), y (β b))) := by
      funext j
      rcases j with a | b
      · show w (τ (Sum.inl a)) = (x (α a), (0 : Ω₃))
        rw [show τ (Sum.inl a) = ((α a : {j // j ∈ s}) : ι₁ ⊕ ι₃) from rfl, hw,
          Finset.piecewise_eq_of_mem _ _ _ (α a).2]
      · show w (τ (Sum.inr b)) = ((0 : Ω₁), y (β b))
        rw [show τ (Sum.inr b) = ((β b : {j // j ∉ s}) : ι₁ ⊕ ι₃) from rfl, hw,
          Finset.piecewise_eq_of_notMem _ _ _ (β b).2]
    have hperm := (e₁.prod e₃).det.map_perm w τ
    rw [hτ, det_prod_elim] at hperm
    have hmem : e₁.det (fun a => x (α a)) * e₃.det (fun b => y (β b)) ∈
        detSpan e₁ P₁ * detSpan e₃ P₃ :=
      Submodule.mul_mem_mul (det_mem_detSpan e₁ fun a => hx _)
        (det_mem_detSpan e₃ fun b => hy _)
    rw [hperm] at hmem
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h1 | h1
    · rwa [h1, one_smul] at hmem
    · rw [h1, Units.neg_smul, one_smul] at hmem
      simpa using Submodule.neg_mem _ hmem
  · have hdep : ¬ LinearIndependent L w := by
      intro hli
      rcases lt_or_gt_of_ne hcard with hlt | hgt
      · have hli' : LinearIndependent L (fun j : {j // j ∉ s} => y j) := by
          have := hli.comp (fun j : {j // j ∉ s} => (j : ι₁ ⊕ ι₃)) Subtype.val_injective
          refine LinearIndependent.of_comp (LinearMap.inr L Ω₁ Ω₃) ?_
          convert this using 1
          funext j
          show LinearMap.inr L Ω₁ Ω₃ (y j) = w j
          rw [hw, Finset.piecewise_eq_of_notMem _ _ _ j.2]
          rfl
        have := Module.Finite.of_basis e₃
        have h1 := hli'.fintype_card_le_finrank
        rw [Module.finrank_eq_card_basis e₃] at h1
        have h2 : Fintype.card {j // j ∉ s} = Fintype.card (ι₁ ⊕ ι₃) - s.card := by
          rw [Fintype.card_subtype_compl, Fintype.card_coe]
        rw [h2, Fintype.card_sum] at h1
        omega
      · have hli' : LinearIndependent L (fun j : {j // j ∈ s} => x j) := by
          have := hli.comp (fun j : {j // j ∈ s} => (j : ι₁ ⊕ ι₃)) Subtype.val_injective
          refine LinearIndependent.of_comp (LinearMap.inl L Ω₁ Ω₃) ?_
          convert this using 1
          funext j
          show LinearMap.inl L Ω₁ Ω₃ (x j) = w j
          rw [hw, Finset.piecewise_eq_of_mem _ _ _ j.2]
          rfl
        have := Module.Finite.of_basis e₁
        have h1 := hli'.fintype_card_le_finrank
        rw [Module.finrank_eq_card_basis e₁, Fintype.card_coe] at h1
        omega
    rw [AlternatingMap.map_linearDependent _ _ hdep]
    exact Submodule.zero_mem _

omit [IsFractionRing A L] [IsScalarTower A L Ω₁] [IsScalarTower A L Ω₃] [IsDomain A] in
theorem detSpan_prod (e₁ : Basis ι₁ L Ω₁) (e₃ : Basis ι₃ L Ω₃) (P₁ : Submodule A Ω₁)
    (P₃ : Submodule A Ω₃) :
    detSpan (e₁.prod e₃) (P₁.prod P₃) = detSpan e₁ P₁ * detSpan e₃ P₃ := by
  classical
  apply le_antisymm
  · rw [detSpan, Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    have hsplit : v = (fun j => ((v j).1, (0 : Ω₃))) + (fun j => ((0 : Ω₁), (v j).2)) := by
      funext j; simp
    rw [hsplit, AlternatingMap.map_add_univ]
    exact Submodule.sum_mem _ fun s _ =>
      det_piecewise_mem e₁ e₃ s (fun j => (v j).1) (fun j => (v j).2) (fun j => (hv j).1)
        (fun j => (hv j).2)
  · have hmul : detSpan e₁ P₁ * detSpan e₃ P₃ = Submodule.span A
        ({x | ∃ v : ι₁ → Ω₁, (∀ i, v i ∈ P₁) ∧ e₁.det v = x} *
          {x | ∃ v : ι₃ → Ω₃, (∀ i, v i ∈ P₃) ∧ e₃.det v = x}) := by
      simp only [detSpan]
      rw [Submodule.span_mul_span]
    rw [hmul, Submodule.span_le]
    rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    dsimp only
    rw [← det_prod_elim]
    refine det_mem_detSpan _ fun j => ?_
    rcases j with a | b
    · exact ⟨hx a, P₃.zero_mem⟩
    · exact ⟨P₁.zero_mem, hy b⟩

end Prod

section ProdClass

variable {Ω₁ Ω₃ : Type*} [AddCommGroup Ω₁] [Module L Ω₁] [Module A Ω₁] [IsScalarTower A L Ω₁]
  [AddCommGroup Ω₃] [Module L Ω₃] [Module A Ω₃] [IsScalarTower A L Ω₃]
  {ι₁ ι₃ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₃] [DecidableEq ι₃] [IsDedekindDomain A]

theorem clsOf_prod (e₁ : Basis ι₁ L Ω₁) (e₃ : Basis ι₃ L Ω₃) {P₁ : Submodule A Ω₁}
    {P₃ : Submodule A Ω₃} (h₁ : IsLat e₁ P₁) (h₃ : IsLat e₃ P₃) :
    clsOf (e₁.prod e₃) (P₁.prod P₃) (h₁.prod h₃) = clsOf e₁ P₁ h₁ * clsOf e₃ P₃ h₃ := by
  unfold clsOf
  rw [← map_mul]
  congr 1
  apply Units.ext
  apply FractionalIdeal.coeToSubmodule_injective
  dsimp only
  rw [Units.val_mul, Units.val_mk0, Units.val_mk0, Units.val_mk0, coe_frac,
    FractionalIdeal.coeToSubmodule_mul, coe_frac, coe_frac, detSpan_prod]

end ProdClass

section SES

variable [IsDedekindDomain A]
variable {Ω₁ Ω₂ Ω₃ : Type*} [AddCommGroup Ω₁] [Module L Ω₁] [Module A Ω₁] [IsScalarTower A L Ω₁]
  [AddCommGroup Ω₂] [Module L Ω₂] [Module A Ω₂] [IsScalarTower A L Ω₂]
  [AddCommGroup Ω₃] [Module L Ω₃] [Module A Ω₃] [IsScalarTower A L Ω₃]
  {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
  [Fintype ι₃] [DecidableEq ι₃]

omit [IsDedekindDomain A] [DecidableEq ι₃] in

lemma IsLat.finite [IsDomain A] [IsNoetherianRing A] {e : Basis ι₃ L Ω₃} {P : Submodule A Ω₃}
    (h : IsLat e P) : Module.Finite A P := by
  obtain ⟨d, hd, hb⟩ := h.bound
  have hb' : ∀ (p : P) (i : ι₃), ∃ y : A, algebraMap A L y = algebraMap A L d * e.repr p i :=
    fun p i => hb p p.2 i
  choose f hf using hb'
  have hsmul (a : A) (p : P) : e.repr ((a • p : P) : Ω₃) = algebraMap A L a • e.repr p := by
    rw [Submodule.coe_smul, ← algebraMap_smul L a (p : Ω₃), map_smul]
  let φ : P →ₗ[A] (ι₃ → A) :=
    { toFun := fun p i => f p i
      map_add' := fun p q => by
        funext i
        apply IsFractionRing.injective A L
        simp only [Pi.add_apply, map_add, hf, Submodule.coe_add, Finsupp.add_apply, mul_add]
      map_smul' := fun a p => by
        funext i
        apply IsFractionRing.injective A L
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, hf, RingHom.id_apply, hsmul,
          Finsupp.smul_apply]
        ring }
  have hφ : Injective φ := by
    intro p q hpq
    apply Subtype.ext
    apply e.repr.injective
    ext i
    have h1 := congrArg (fun g => algebraMap A L (g i)) hpq
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, hf] at h1
    exact mul_left_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective A L)).mpr hd) h1
  exact Module.Finite.of_injective φ hφ

omit [DecidableEq ι₃] in
lemma IsLat.projective {e : Basis ι₃ L Ω₃} {P : Submodule A Ω₃} (h : IsLat e P) :
    Module.Projective A P := by
  have := h.finite
  have : Module.IsTorsionFree A P := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro r p hrp
    by_cases hr : r = 0
    · exact Or.inl hr
    right
    have h1 : algebraMap A L r • (p : Ω₃) = 0 := by
      rw [algebraMap_smul, ← Submodule.coe_smul, hrp, Submodule.coe_zero]
    rcases smul_eq_zero.mp h1 with h2 | h2
    · exact absurd ((map_eq_zero_iff _ (IsFractionRing.injective A L)).mp h2) hr
    · exact Subtype.ext h2
  have := Module.finitePresentation_of_finite A P
  exact Module.Flat.projective_of_finitePresentation

theorem clsOf_ses (i : Ω₁ →ₗ[L] Ω₂) (π : Ω₂ →ₗ[L] Ω₃) (hi : Injective i) (_hπ : Surjective π)
    (hex : Exact i π) {P₁ : Submodule A Ω₁} {P₂ : Submodule A Ω₂} {P₃ : Submodule A Ω₃}
    (h₁₂ : ∀ x, x ∈ P₁ ↔ i x ∈ P₂) (h₂₃ : ∀ y, y ∈ P₃ ↔ ∃ x ∈ P₂, π x = y)
    (e₁ : Basis ι₁ L Ω₁) (e₂ : Basis ι₂ L Ω₂) (e₃ : Basis ι₃ L Ω₃)
    (hl₁ : IsLat e₁ P₁) (hl₂ : IsLat e₂ P₂) (hl₃ : IsLat e₃ P₃) :
    clsOf e₂ P₂ hl₂ = clsOf e₁ P₁ hl₁ * clsOf e₃ P₃ hl₃ := by
  classical
  have := hl₃.projective
  let πA : P₂ →ₗ[A] P₃ :=
    (π.restrictScalars A).restrict fun x hx => (h₂₃ _).mpr ⟨x, hx, rfl⟩
  have hπA : Surjective πA := by
    intro y
    obtain ⟨x, hx, hxy⟩ := (h₂₃ y).mp y.2
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  obtain ⟨s₀, hs₀⟩ := Module.projective_lifting_property πA LinearMap.id hπA
  have hs₀' (y : P₃) : π (s₀ y) = y := congrArg Subtype.val (LinearMap.congr_fun hs₀ y)
  obtain ⟨c₃, hc₃, hs₃⟩ := hl₃.spans
  obtain ⟨d₃, hd₃, hb₃⟩ := hl₃.bound
  have hc₃' : algebraMap A L c₃ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A L)).mpr hc₃
  let f₃ : Basis ι₃ L Ω₃ := e₃.unitsSMul fun _ => Units.mk0 (algebraMap A L c₃) hc₃'
  have hf₃ (j : ι₃) : f₃ j = algebraMap A L c₃ • e₃ j := by
    simp [f₃, Basis.unitsSMul_apply, Units.smul_def]
  have hf₃P (j : ι₃) : f₃ j ∈ P₃ := by rw [hf₃]; exact hs₃ j
  let S : Ω₃ →ₗ[L] Ω₂ := f₃.constr L fun j => (s₀ ⟨f₃ j, hf₃P j⟩ : Ω₂)
  have hS (j : ι₃) : S (f₃ j) = s₀ ⟨f₃ j, hf₃P j⟩ := f₃.constr_basis L _ j
  have hπS : π ∘ₗ S = LinearMap.id := f₃.ext fun j => by
    rw [LinearMap.comp_apply, hS, hs₀', LinearMap.id_apply]
  have hSP (y : P₃) : S y = s₀ y := by
    set D : A := d₃ * c₃ with hDdef
    have hD : algebraMap A L D ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective A L)).mpr (mul_ne_zero hd₃ hc₃)
    have hint : ∀ j, ∃ a : A, algebraMap A L a = algebraMap A L D * f₃.repr y j := by
      intro j
      obtain ⟨a, ha⟩ := hb₃ y y.2 j
      refine ⟨a, ?_⟩
      rw [ha, Basis.repr_unitsSMul]
      simp only [Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0, smul_eq_mul, hDdef,
        map_mul]
      field_simp
    choose a ha using hint
    have hy : (D • y : P₃) = ∑ j, a j • (⟨f₃ j, hf₃P j⟩ : P₃) := by
      apply Subtype.ext
      rw [Submodule.coe_smul, Submodule.coe_sum]
      conv_lhs => rw [← f₃.sum_repr (y : Ω₃)]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Submodule.coe_smul, ← algebraMap_smul L (a j), ha, ← algebraMap_smul L D, smul_smul]
    have h1 : algebraMap A L D • S y = algebraMap A L D • (s₀ y : Ω₂) := by
      have hL : algebraMap A L D • S y = ∑ j, a j • (s₀ ⟨f₃ j, hf₃P j⟩ : Ω₂) := by
        rw [← map_smul, algebraMap_smul, ← Submodule.coe_smul, hy, Submodule.coe_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Submodule.coe_smul, (algebraMap_smul L (a j) (f₃ j)).symm, map_smul, hS,
          algebraMap_smul]
      have hR : algebraMap A L D • (s₀ y : Ω₂) = ∑ j, a j • (s₀ ⟨f₃ j, hf₃P j⟩ : Ω₂) := by
        rw [algebraMap_smul, ← Submodule.coe_smul, ← map_smul, hy, map_sum, Submodule.coe_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, Submodule.coe_smul]
      rw [hL, hR]
    exact smul_right_injective Ω₂ hD h1
  let Ψl : (Ω₁ × Ω₃) →ₗ[L] Ω₂ := i.coprod S
  have hΨinj : Injective Ψl := by
    intro z z' hzz'
    have h1 : π (Ψl z) = π (Ψl z') := by rw [hzz']
    have hπΨ : ∀ w : Ω₁ × Ω₃, π (Ψl w) = w.2 := by
      intro w
      simp only [Ψl, LinearMap.coprod_apply, map_add]
      rw [(hex _).mpr ⟨w.1, rfl⟩, zero_add, ← LinearMap.comp_apply, hπS, LinearMap.id_apply]
    rw [hπΨ, hπΨ] at h1
    have h2 : i z.1 = i z'.1 := by
      have := hzz'
      simp only [Ψl, LinearMap.coprod_apply, h1] at this
      exact add_right_cancel this
    exact Prod.ext (hi h2) h1
  have hΨsurj : Surjective Ψl := by
    intro b
    have hb : π (b - S (π b)) = 0 := by
      rw [map_sub, ← LinearMap.comp_apply π S, hπS, LinearMap.id_apply, sub_self]
    obtain ⟨a, ha⟩ := (hex _).mp hb
    exact ⟨(a, π b), by simp only [Ψl, LinearMap.coprod_apply, ha, sub_add_cancel]⟩
  let Ψ : (Ω₁ × Ω₃) ≃ₗ[L] Ω₂ := LinearEquiv.ofBijective Ψl ⟨hΨinj, hΨsurj⟩
  have hΨ (z : Ω₁ × Ω₃) : Ψ z = i z.1 + S z.2 := rfl
  have hPΨ : ∀ z : Ω₁ × Ω₃, z ∈ P₁.prod P₃ ↔ Ψ z ∈ P₂ := by
    intro z
    constructor
    · rintro ⟨h1, h3⟩
      rw [hΨ]
      refine P₂.add_mem ((h₁₂ _).mp h1) ?_
      rw [show S z.2 = (s₀ ⟨z.2, h3⟩ : Ω₂) from hSP ⟨z.2, h3⟩]
      exact (s₀ _).2
    · intro hz
      rw [hΨ] at hz
      have hπz : π (i z.1 + S z.2) = z.2 := by
        rw [map_add, (hex _).mpr ⟨z.1, rfl⟩, zero_add, ← LinearMap.comp_apply, hπS,
          LinearMap.id_apply]
      have h3 : z.2 ∈ P₃ := (h₂₃ _).mpr ⟨_, hz, hπz⟩
      refine ⟨(h₁₂ _).mpr ?_, h3⟩
      have hS2 : S z.2 ∈ P₂ := by
        rw [show S z.2 = (s₀ ⟨z.2, h3⟩ : Ω₂) from hSP ⟨z.2, h3⟩]
        exact (s₀ _).2
      simpa using P₂.sub_mem hz hS2
  have hcard : Fintype.card (ι₁ ⊕ ι₃) = Fintype.card ι₂ := by
    rw [← Module.finrank_eq_card_basis (e₁.prod e₃), ← Module.finrank_eq_card_basis e₂,
      Ψ.finrank_eq]
  let σ : ι₁ ⊕ ι₃ ≃ ι₂ := Fintype.equivOfCardEq hcard
  have hlP := (hl₁.prod hl₃).map Ψ hPΨ
  rw [← clsOf_prod e₁ e₃ hl₁ hl₃, ← clsOf_map (e₁.prod e₃) Ψ hPΨ (hl₁.prod hl₃),
    ← clsOf_reindex ((e₁.prod e₃).map Ψ) σ hlP]
  exact clsOf_eq _ _ _ _

end SES

end DetClass

end

end B0078
