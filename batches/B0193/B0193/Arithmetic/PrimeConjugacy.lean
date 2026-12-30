module

public import B0193.Arithmetic.AbsoluteInertia
import Mathlib.RingTheory.Invariant.Profinite

public section

open scoped Pointwise

namespace B0193

theorem prime_conjugacy : Statements.PrimeConjugacy := by
  intro K Ω _ _ _ _ _ H hH P Q _ _
  let A := integralClosure ℤ Ω
  let : TopologicalSpace A := ⊥
  let : DiscreteTopology A := ⟨rfl⟩
  let : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  let : ContinuousSMul (Ω ≃ₐ[K] Ω) A := continuous_integral_action K Ω
  have ca : Continuous fun z : (Ω ≃ₐ[K] Ω) × A => z.1 • z.2 := continuous_smul
  let : ContinuousSMul H A := by
    have cu : Continuous fun z : H × A => (z.1.val, z.2) :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    exact ⟨ca.comp cu⟩
  constructor
  · intro h
    let B := FixedPoints.subalgebra ℤ A H
    have he : P.under B = Q.under B := by
      exact SetLike.ext fun x => h x.val x.property
    let : SMulCommClass H B A := ⟨by
      intro g b x
      change g • (b.val * x) = b.val * (g • x)
      rw [smul_mul', show g • b.val = b.val from b.property g]⟩
    let : Algebra.IsInvariant B A H := ⟨fun x hx => ⟨⟨x, hx⟩, rfl⟩⟩
    obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite
      (A := B) (G := H) P Q he
    have hg' : Q = g.val • P := by
      rw [hg]
      ext x
      rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
      rfl
    exact ⟨g, hg', by rw [hg', Ideal.inertia_smul]⟩
  · rintro ⟨g, rfl, _⟩ x hx
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, show g.val⁻¹ • x = x from hx g⁻¹]

end B0193
