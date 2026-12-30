module

public import B0193.Arithmetic.AbsoluteInertia
import Mathlib.RingTheory.Invariant.Profinite
import Mathlib.RingTheory.Frobenius
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

public section

open NumberField
open scoped Pointwise

namespace B0193

attribute [local instance] Ideal.Quotient.field in
theorem absolute_frobenius : Statements.AbsoluteFrobenius := by
  intro K Ω _ _ _ _ _ P _ G
  let A := integralClosure ℤ Ω
  let : Algebra (𝓞 K) A := (integerEmbedding K Ω).toAlgebra
  let : Algebra.IsIntegral (𝓞 K) A := ⟨fun x =>
    IsIntegral.tower_top (R := ℤ) (Algebra.IsIntegral.isIntegral x)⟩
  let : TopologicalSpace A := ⊥
  let : DiscreteTopology A := ⟨rfl⟩
  let : ContinuousSMul G A := continuous_integral_action K Ω
  let : SMulCommClass G (𝓞 K) A := ⟨by
    intro g a x
    change g • (integerEmbedding K Ω a * x) = integerEmbedding K Ω a * (g • x)
    rw [smul_mul', show g • integerEmbedding K Ω a = integerEmbedding K Ω a from
      Subtype.ext (g.commutes a.val)]⟩
  let : Algebra.IsInvariant (𝓞 K) A G := ⟨by
    intro x hx
    have hf : ∀ g : G, g x.val = x.val := fun g => congrArg Subtype.val (hx g)
    obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x.val).mpr hf
    have hi : IsIntegral ℤ y := (isIntegral_algebraMap_iff (B := Ω)).mp
      (hy.symm ▸ (show IsIntegral ℤ x.val from x.property))
    exact ⟨⟨y, hi⟩, Subtype.ext hy⟩⟩
  let v := P.under (𝓞 K)
  have : v.IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal P
  let : Finite (𝓞 K ⧸ v) :=
    Ring.HasFiniteQuotients.finiteQuotient (Ideal.IsMaximal.ne_bot_of_isIntegral_int v)
  let : Fintype (𝓞 K ⧸ v) := Fintype.ofFinite _
  constructor
  · let φ := FiniteField.frobeniusAlgEquivOfAlgebraic (𝓞 K ⧸ v) (A ⧸ P)
    obtain ⟨g, hg⟩ :=
      Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := G) v P φ
    refine ⟨g.val, fun x => ?_⟩
    change g.val • x - x ^ Nat.card (𝓞 K ⧸ v) ∈ P
    rw [Nat.card_eq_fintype_card, ← Ideal.Quotient.eq, map_pow]
    exact DFunLike.congr_fun hg (Ideal.Quotient.mk P x)
  intro g hg
  have h : IsArithFrobAt (𝓞 K) g P := hg
  have hs := IsArithFrobAt.mem_stabilizer h
  refine ⟨hs, fun k => ?_⟩
  have he : g • P = P := MulAction.mem_stabilizer_iff.mp hs
  rw [Ideal.mem_inertia]
  have hi (x : A) : g⁻¹ • (k • x) - x ∈ P ↔ k • x - g • x ∈ P := by
    conv_rhs => rw [← he]
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, inv_smul_smul]
  constructor
  · intro hk x
    rw [mul_smul, hi]
    simpa only [sub_sub_sub_cancel_right] using P.sub_mem (hk x) (hg x)
  · intro hk x
    have hx := hk x
    rw [mul_smul, hi] at hx
    simpa only [sub_add_sub_cancel] using P.add_mem hx (hg x)

theorem frobenius_powers : Statements.FrobeniusPowers := by
  intro K Ω _ _ _ _ _ P _ g hg
  let q := Nat.card (𝓞 K ⧸ P.comap (integerEmbedding K Ω))
  constructor
  · intro r x
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ' g, mul_smul, pow_succ q, pow_mul, ← Ideal.Quotient.eq, map_pow,
        Ideal.Quotient.eq.mpr (hg _), map_pow, Ideal.Quotient.eq.mpr ih]
  · intro σ x
    have he : (σ • P).comap (integerEmbedding K Ω) = P.comap (integerEmbedding K Ω) := by
      ext a
      rw [Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_comap,
        show σ⁻¹ • integerEmbedding K Ω a = integerEmbedding K Ω a from
          Subtype.ext (σ⁻¹.commutes a.val)]
    rw [he, Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, smul_pow', mul_smul,
      mul_smul, inv_smul_smul]
    exact hg _

end B0193
