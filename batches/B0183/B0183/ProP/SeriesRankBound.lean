module

public import B0183.ProP.TruncatedRank
public import Mathlib.Algebra.Algebra.Opposite

@[expose] public section

open B0176 B0176.Series

noncomputable section

namespace B0183

open Filter Series MulOpposite

universe u v w t

variable {k : Type u} [Field k] {D : Type w} [DivisionRing D] [Algebra k D]

theorem truncatedAction_C (m : ℕ) (r : k) :
    truncatedAction m (C (algebraMap k D r)) = scalarEnd Dᵐᵒᵖ (Fin m → Dᵐᵒᵖ) r := by
  apply LinearMap.ext
  intro x
  rw [truncatedAction_apply, scalarEnd_apply, MulOpposite.algebraMap_apply]
  have hc : C (algebraMap k D r) * polynomialOfCoefficients x =
      polynomialOfCoefficients x * C (algebraMap k D r) := by
    refine Series.ext fun w => ?_
    rw [coeff_C_mul, coeff_mul_C, Algebra.commutes]
  rw [hc, ← unop_op (algebraMap k D r), coefficients_mul_C,
    coefficients_polynomialOfCoefficients, op_unop]

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] {p : ℕ} [Fact p.Prime] [CharP k p] {X : Type t}
  {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
  [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  (hp : (p : R) ∈ IsLocalRing.maximalIdeal R) (hG : IsProPGroup p G) (b : FreeProPBasis p G X)
  (φ : R →+* k) (ψ : Series k X →+* Series D Unit)
  (hψ : ∀ r, ψ (C r) = C (algebraMap k D r))
  (hcont : ∀ m : ℕ, ∃ (n : ℕ) (J : Finset X), ∀ f : Series k X,
    (∀ w : List X, w.length < n → (∀ x ∈ w, x ∈ J) → f.coeff w = 0) →
      ∀ w : List Unit, w.length < m → (ψ f).coeff w = 0)

include hψ hcont in
theorem eventually_mul_sub_le_normalizedRank (m : ℕ) :
    ∀ᶠ U in (atBot : Filter (OpenNormalSubgroup G)), ∀ {a c r : ℕ} (F : Mat (Series R X) a c)
      (d : ℕ) (P : Mat (Series D Unit) r a) (Q : Mat (Series D Unit) c r),
      P * ((F.map (Series.mapRingHom φ)).map ψ) * Q = Matrix.diagonal (fun _ => monomial D d) →
      (r : ℝ) * ((m - d : ℕ) : ℝ) ≤
        normalizedRank ((F.map (basisEvaluation (IsLocalRing.maximalIdeal R) hp hG b)).map
          (toLocalization G R)) U * m := by
  obtain ⟨n, J, hn⟩ := hcont m
  let θ := (truncatedAction m).comp ψ
  have hθ : ∀ r, θ (C r) = scalarEnd Dᵐᵒᵖ (Fin m → Dᵐᵒᵖ) r := fun r => by
    rw [RingHom.comp_apply, hψ, truncatedAction_C]
  filter_upwards [eventually_finrank_operatorMatrixMap_le hp hG b φ θ hθ n J
    (fun f hf => truncatedAction_eq_zero (ψ f) (hn f hf))] with U hU
  intro a c r F d P Q h
  have hL := finrank_truncatedAction_le m d P Q h
  have hR := hU F
  rw [Module.finrank_pi, Fintype.card_fin] at hR
  refine le_trans ?_ hR
  rw [← Nat.cast_mul]
  exact Nat.cast_le.mpr hL

include hψ hcont in
theorem eventually_normalizedRank_ge_of_factorization {a c r : ℕ} (F : Mat (Series R X) a c)
    (d : ℕ) (P : Mat (Series D Unit) r a) (Q : Mat (Series D Unit) c r)
    (h : P * ((F.map (Series.mapRingHom φ)).map ψ) * Q =
      Matrix.diagonal (fun _ => monomial D d)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ U in (atBot : Filter (OpenNormalSubgroup G)), (r : ℝ) - ε ≤
      normalizedRank ((F.map (basisEvaluation (IsLocalRing.maximalIdeal R) hp hG b)).map
        (toLocalization G R)) U := by
  obtain ⟨m, hm⟩ := exists_nat_gt ((r : ℝ) * d / ε)
  have hm' : 0 < (m : ℝ) := lt_of_le_of_lt (by positivity) hm
  have hd := (div_lt_iff₀ hε).mp hm
  filter_upwards [eventually_mul_sub_le_normalizedRank hp hG b φ ψ hψ hcont m] with U hU
  apply le_of_mul_le_mul_right _ hm'
  refine le_trans ?_ (hU F d P Q h)
  have hs : (m : ℝ) - d ≤ ((m - d : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show m ≤ m - d + d by omega)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg r))
  linarith

end B0183
