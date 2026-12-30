module

public import B0193.Arithmetic.AxisNormKernel
public import B0193.Arithmetic.AxisSubmodules
public import B0193.Algebra.NormImage
import B0193.Arithmetic.InertiaRepresentatives
import Mathlib.GroupTheory.QuotientGroup.Basic

public section

namespace B0193

open Submodule
open NumberField

theorem quotient_rank_le_of_equiv {R M A : Type} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup A] [Finite A] (p : ℕ) [hp : Fact p.Prime]
    (U : Submodule R M) (e : (M ⧸ U) ≃+ A) :
    quotientRank p U ≤ quotientRank p (⊥ : Submodule ℤ A) := by
  let V := U ⊔ multiples p R M
  have h : U ≤ V := le_sup_left
  let : Finite (M ⧸ U) := Finite.of_injective _ e.injective
  let : Finite (M ⧸ V) := finite_quotient_of_le h
  let f := (Submodule.factor h).toAddMonoidHom.comp e.symm.toAddMonoidHom
  have sf : Function.Surjective f := (factor_surjective h).comp e.symm.surjective
  let B := (⊥ : Submodule ℤ A) ⊔ multiples p ℤ A
  have hb : B.toAddSubgroup ≤ f.ker := by
    intro x hx
    change x ∈ (⊥ : Submodule ℤ A) ⊔ multiples p ℤ A at hx
    rw [bot_sup_eq, multiples, ideal_span_singleton_smul,
      mem_smul_pointwise_iff_exists] at hx
    obtain ⟨y, _, rfl⟩ := hx
    rw [AddMonoidHom.mem_ker, Nat.cast_smul_eq_nsmul, map_nsmul]
    obtain ⟨z, hz⟩ := V.mkQ_surjective (f y)
    rw [← hz, ← map_nsmul, ← Nat.cast_smul_eq_nsmul R]
    exact (Submodule.Quotient.mk_eq_zero V).mpr
      (mem_sup_right (smul_mem_smul (Ideal.mem_span_singleton_self _) mem_top))
  let a := QuotientAddGroup.lift B.toAddSubgroup f hb
  have sa : Function.Surjective a := by
    intro z
    obtain ⟨y, rfl⟩ := sf z
    exact ⟨B.mkQ y, rfl⟩
  let : Finite (A ⧸ B) := Finite.of_surjective B.mkQ B.mkQ_surjective
  apply (Nat.pow_le_pow_iff_right hp.out.one_lt).mp
  rw [← card_reduction, ← card_reduction]
  exact Nat.card_le_card_of_surjective a sa

private theorem multiples_mem_iff {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (p : ℕ) (x : M) : x ∈ multiples p R M ↔ ∃ z, p • z = x := by
  rw [multiples, ideal_span_singleton_smul, mem_smul_pointwise_iff_exists]
  simp only [mem_top, true_and, Nat.cast_smul_eq_nsmul]

private theorem small_norm_subgroup {p : ℕ} [Fact p.Prime] {Y A : Type}
    [AddCommGroup Y] [Module (Series p 1) Y] [Module.Finite (Series p 1) Y]
    [AddCommGroup A] [Finite A] (n : ℕ) (J : Submodule (Series p 1) Y)
    (V : AddSubgroup Y) (hv : V = (Ideal.span {normElement p n} • J).toAddSubgroup)
    (e : (J ⧸ V.comap J.toAddSubgroup.subtype) ≃+ A)
    (ht : quotientRank p (⊥ : Submodule ℤ A) < (p - 1) * p ^ n) :
    (∀ y, y ∈ V ↔ ∃ x ∈ J, p • x = y) ∧ Nonempty ((J ⧸ multiples p ℤ J) ≃+ A) := by
  let R := Series p 1
  let U := Ideal.span {normElement p n} • (⊤ : Submodule R J)
  have he : V.comap J.toAddSubgroup.subtype = U.toAddSubgroup := by
    apply SetLike.ext
    intro x
    change ↥J at x
    rw [hv]
    change x.val ∈ Ideal.span {normElement p n} • J ↔
      x ∈ Ideal.span {normElement p n} • (⊤ : Submodule R J)
    rw [ideal_span_singleton_smul, mem_smul_pointwise_iff_exists,
      ideal_span_singleton_smul, mem_smul_pointwise_iff_exists]
    constructor
    · rintro ⟨y, hy, eq⟩
      exact ⟨⟨y, hy⟩, mem_top, Subtype.ext eq⟩
    · rintro ⟨y, _, eq⟩
      exact ⟨y.val, y.property, congrArg Subtype.val eq⟩
  rw [he] at e
  have hf : Finite (J ⧸ U) := Finite.of_injective _ e.injective
  have ht' := (quotient_rank_le_of_equiv p U e).trans_lt ht
  have eq := (norm_image p n J).2 hf ht'
  have hu : U.toAddSubgroup = (multiples p ℤ J).toAddSubgroup := by
    apply SetLike.ext
    intro x
    change x ∈ U ↔ x ∈ multiples p ℤ J
    rw [show U = multiples p R J from eq, multiples_mem_iff, multiples_mem_iff]
  refine ⟨?_, ?_⟩
  · have le : V ≤ J.toAddSubgroup := by rw [hv]; exact smul_le_right
    intro y
    have mem (x : J) : x.val ∈ V ↔ ∃ z : J, p • z = x := by
      change x ∈ V.comap J.toAddSubgroup.subtype ↔ _
      rw [he, hu]
      exact multiples_mem_iff (R := ℤ) p x
    constructor
    · intro hy
      obtain ⟨z, hz⟩ := (mem ⟨y, le hy⟩).mp hy
      exact ⟨z.val, z.property, congrArg Subtype.val hz⟩
    · rintro ⟨x, hx, rfl⟩
      exact (mem (p • (⟨x, hx⟩ : J))).mpr ⟨_, rfl⟩
  · rw [hu] at e
    exact ⟨e⟩

theorem small_axis_norm : Statements.SmallAxisNorm := by
  intro p hp K Ω _ _ _ _ _ D _ _ _ _ q cq sq hw n hi E L J V
  have hI : ∃ P : Ideal (integralClosure ℤ Ω), P.IsMaximal ∧
      (axisHom p D n).range ≤ (P.inertia (Ω ≃ₐ[K] Ω)).map q := by
    obtain ⟨w, ⟨P, hm, hw'⟩, hn⟩ := hw
    exact ⟨P, hm, hi P hm (inertia_image_ne_bot q (Ideal.mem_inertia.mpr hw') hn)⟩
  obtain ⟨_, h, fe, fl, f, ⟨hf, ⟨e⟩⟩, _⟩ :=
    axis_norm_kernel p K Ω D q cq n hI (n + 1) (Nat.le_succ n)
  let : NumberField E := NumberField.of_module_finite K E
  let : NumberField L := NumberField.of_module_finite K L
  let : Algebra E L := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have hu := (primary_class_norm p E L).1
  obtain ⟨_, _, _, a, ⟨ha, sa, _, he⟩, _⟩ :=
    axis_norm_growth p K Ω D q cq n hI (n + 1) (Nat.le_succ n)
  have eq : a = f := hu.unique ha hf
  subst a
  refine ⟨h, fe, fl, f, ⟨hf, sa, ?_⟩, fun b hb => hu.unique hb.1 hf⟩
  intro ht
  obtain ⟨μ, _, fg, _, _, W, hW⟩ := axis_submodules p K Ω D q cq sq hw
  let Y := unramifiedModule K Ω p q.ker
  let : Module (Series p 1) Y := μ
  let : Module.Finite (Series p 1) Y := fg
  have hv : V = (Ideal.span {normElement p n} • W n).toAddSubgroup := by
    rw [← ((hW n).2.2 hi).1]
    exact (hW (n + 1)).1.symm
  have hJ : J = (W n).toAddSubgroup := (hW n).1.symm
  have res : (∀ y, y ∈ V ↔ ∃ x ∈ J, p • x = y) ∧
      Nonempty ((J ⧸ multiples p ℤ J) ≃+ Additive f.ker) := by
    change (J ⧸ V.comap J.subtype) ≃+ Additive f.ker at e
    rw [hJ] at e ⊢
    exact small_norm_subgroup n (W n) V hv e ht
  obtain ⟨m, ⟨b⟩⟩ := res
  have kill (x : f.ker) : x ^ p = 1 := by
    change p • Additive.ofMul x = (0 : Additive f.ker)
    obtain ⟨z, hz⟩ := b.surjective (.ofMul x)
    let B := multiples p ℤ J
    obtain ⟨y, rfl⟩ := B.mkQ_surjective z
    rw [← hz, ← map_nsmul, ← map_nsmul]
    have hy : p • y ∈ B := (multiples_mem_iff (R := ℤ) p _).mpr ⟨y, rfl⟩
    rw [show B.mkQ (p • y) = 0 from (Submodule.Quotient.mk_eq_zero B).mpr hy, map_zero]
  exact ⟨m, he.mpr kill, kill, ⟨b⟩⟩

end B0193
