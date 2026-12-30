module

public import B0193.Arithmetic.AbsoluteFrobenius
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.FieldTheory.Galois.Infinite

public section

open NumberField
open scoped Pointwise

namespace B0193

theorem maximal_contraction (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω]
    (P : Ideal (integralClosure ℤ Ω)) [P.IsMaximal] :
    (P.comap (integerEmbedding L Ω)).IsMaximal := by
  let A := integralClosure ℤ Ω
  let : Algebra (𝓞 L) A := (integerEmbedding L Ω).toAlgebra
  let : Algebra.IsIntegral (𝓞 L) A := ⟨fun x =>
    IsIntegral.tower_top (R := ℤ) (Algebra.IsIntegral.isIntegral x)⟩
  exact Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := 𝓞 L) P

theorem contraction_under (K L Ω : Type) [Field K] [Field L] [Field Ω]
    [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
    (P : Ideal (integralClosure ℤ Ω)) :
    (P.comap (integerEmbedding L Ω)).under (𝓞 K) = P.comap (integerEmbedding K Ω) := by
  apply SetLike.ext
  intro x
  have he : integerEmbedding L Ω (algebraMap (𝓞 K) (𝓞 L) x) = integerEmbedding K Ω x :=
    Subtype.ext (IsScalarTower.algebraMap_apply K L Ω x.val).symm
  exact iff_of_eq (congrArg (fun y => y ∈ P) he)

theorem frobenius_restriction : Statements.FrobeniusRestriction := by
  intro K L Ω _ _ _ _ _ _ _ _ _ _ P _ g h hg hh w
  let v := P.comap (integerEmbedding K Ω)
  have : w.IsMaximal := maximal_contraction L Ω P
  have : w.LiesOver v := ⟨(contraction_under K L Ω P).symm⟩
  have hn := Ideal.absNorm_pow_inertiaDeg v w
  rw [Ideal.absNorm_eq_natCard, Ideal.absNorm_eq_natCard] at hn
  let u := g ^ w.inertiaDeg (𝓞 K)
  apply Ideal.mem_inertia.mpr
  intro x
  have ha := (frobenius_powers K Ω P g hg).1 (w.inertiaDeg (𝓞 K)) (u⁻¹ • x)
  change u • (u⁻¹ • x) - (u⁻¹ • x) ^ (Nat.card (𝓞 K ⧸ v) ^ w.inertiaDeg (𝓞 K)) ∈ P at ha
  rw [hn, smul_inv_smul] at ha
  have hb : h.restrictScalars K • (u⁻¹ • x) - (u⁻¹ • x) ^ Nat.card (𝓞 L ⧸ w) ∈ P := hh _
  rw [mul_smul]
  simpa only [sub_sub_sub_cancel_right] using P.sub_mem hb ha

theorem frobenius_conjugation : Statements.FrobeniusConjugation := by
  intro K Ω _ _ _ _ _ E _ _ P _ σ g hg v w a
  let : NumberField E := NumberField.of_module_finite K E
  let τ := σ.restrictNormal E
  let j := integerEmbedding E Ω
  have hm (x : 𝓞 E) : j (τ⁻¹ • x) = σ⁻¹ • j x := by
    have he : τ⁻¹ = (σ⁻¹).restrictNormal E := (map_inv (AlgEquiv.restrictNormalHom E) σ).symm
    rw [he]
    exact Subtype.ext (AlgEquiv.restrictNormal_commutes σ⁻¹ E x.val)
  have hw : w = τ • v := by
    ext x
    change j x ∈ σ • P ↔ x ∈ τ • v
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← hm,
      Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    rfl
  let t := MulSemiringAction.toRingEquiv (E ≃ₐ[K] E) (𝓞 E) τ
  have hn : Nat.card (𝓞 E ⧸ w) = Nat.card (𝓞 E ⧸ v) :=
    (Nat.card_congr (Ideal.quotientEquiv v w t hw).toEquiv).symm
  refine ⟨hw, by rw [Ideal.absNorm_eq_natCard, Ideal.absNorm_eq_natCard, hn], fun x => ?_⟩
  change σ • (g • (σ⁻¹ • x)) - x ^ Nat.card (𝓞 E ⧸ w) ∈ σ • P
  rw [hn, Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, smul_pow', inv_smul_smul]
  exact hg _

end B0193
