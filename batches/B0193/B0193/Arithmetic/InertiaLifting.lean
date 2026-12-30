module

public import B0193.Arithmetic.PrimeConjugacy
import Mathlib.RingTheory.Invariant.Profinite

public section

open scoped Pointwise

namespace B0193

theorem inertia_lifting : Statements.InertiaLifting := by
  intro K Ω _ _ _ _ _ H hH P _ g G B
  have hd : (∃ h : H, g * h.val ∈ MulAction.stabilizer G P) ↔
      ∀ x : B, (∀ h : H, h.val • x = x) → (g • x ∈ P ↔ x ∈ P) := by
    constructor
    · rintro ⟨h, hh⟩ x hx
      have he := MulAction.mem_stabilizer_iff.mp hh
      have he' : (g * h.val)⁻¹ • P = P := inv_smul_eq_iff.mpr he.symm
      simpa only [Ideal.mem_inv_pointwise_smul_iff, mul_smul, hx h] using
        (show x ∈ (g * h.val)⁻¹ • P ↔ x ∈ P by rw [he'])
    · intro he
      obtain ⟨h, hh, _⟩ := (prime_conjugacy K Ω H hH P (g⁻¹ • P)).mp (by
        intro x hx
        rw [Ideal.mem_inv_pointwise_smul_iff]
        exact (he x hx).symm)
      refine ⟨h, MulAction.mem_stabilizer_iff.mpr ?_⟩
      rw [mul_smul, ← hh, smul_inv_smul]
  refine ⟨hd, ?_⟩
  constructor
  · rintro ⟨h, hh⟩ x hx
    simpa only [mul_smul, hx h] using Ideal.mem_inertia.mp hh x
  intro hi
  obtain ⟨h, hh⟩ := hd.mpr (by
    intro x hx
    have e := Ideal.Quotient.eq.mpr (hi x hx)
    rw [← Ideal.Quotient.eq_zero_iff_mem, e, Ideal.Quotient.eq_zero_iff_mem])
  let : TopologicalSpace B := ⊥
  let : DiscreteTopology B := ⟨rfl⟩
  let : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  let : ContinuousSMul G B := continuous_integral_action K Ω
  let : ContinuousSMul H B := ⟨show Continuous fun z : H × B => z.1.val • z.2 from
    (continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩
  let A := FixedPoints.subalgebra ℤ B H
  let : SMulCommClass H A B := ⟨by
    intro k b x
    change k • (b.val * x) = b.val * (k • x)
    rw [smul_mul', show k • b.val = b.val from b.property k]⟩
  let : Algebra.IsInvariant A B H := ⟨fun x hx => ⟨⟨x, hx⟩, rfl⟩⟩
  let u : MulAction.stabilizer G P := ⟨g * h.val, hh⟩
  let φ : (B ⧸ P) ≃ₐ[A ⧸ P.under A] (B ⧸ P) :=
    { __ := Ideal.Quotient.stabilizerHom P (P.under ℤ) G u
      commutes' := by
        intro x
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Ideal.Quotient.mk P ((g * h.val) • a.val) = Ideal.Quotient.mk P a.val
        rw [mul_smul, show h.val • a.val = a.val from a.property h]
        exact Ideal.Quotient.eq.mpr (hi a.val a.property) }
  obtain ⟨k, hk⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite
    (G := H) (P.under A) P φ
  refine ⟨h * k.val⁻¹, Ideal.mem_inertia.mpr fun x => ?_⟩
  have he := DFunLike.congr_fun hk (Ideal.Quotient.mk P (k.val.val⁻¹ • x))
  change Ideal.Quotient.mk P (k.val.val • (k.val.val⁻¹ • x)) =
    Ideal.Quotient.mk P ((g * h.val) • (k.val.val⁻¹ • x)) at he
  rw [smul_inv_smul, ← mul_smul, mul_assoc] at he
  exact Ideal.Quotient.eq.mp he.symm

end B0193
