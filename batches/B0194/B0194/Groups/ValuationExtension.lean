module

public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Valuation.Extension
public import Mathlib.RingTheory.Valuation.Algebraic
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public noncomputable section

namespace B0194

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation K Γ) (L : Type*) [Field L] [Algebra K L]

theorem exists_valuation_subring_extension :
    ∃ B : ValuationSubring L, v.HasExtension B.valuation := by
  let A := v.valuationSubring
  have : IsLocalRing A.toSubring := A.isLocalRing
  let f := (algebraMap K L).comp A.toSubring.subtype
  obtain ⟨B, h, hl⟩ := IsLocalRing.exists_factor_valuationRing f
  refine ⟨B, Valuation.HasExtension.ofComapInteger ?_⟩
  rw [B.integer_valuation]
  ext x
  change algebraMap K L x ∈ B.toSubring ↔ x ∈ A
  refine ⟨fun hx => ?_, fun hx => h ⟨x, hx⟩⟩
  by_contra hn
  have hx0 : x ≠ 0 := by rintro rfl; exact hn A.zero_mem
  let y : A := ⟨x⁻¹, (A.mem_or_inv_mem x).resolve_left hn⟩
  have hu : IsUnit (f.codRestrict B.toSubring h y) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨_, hx⟩, Subtype.ext ?_⟩
    change algebraMap K L x⁻¹ * algebraMap K L x = 1
    rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
  obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.mp (hl.1 y hu)
  have he : x⁻¹ * z.val = 1 := congrArg Subtype.val hz
  rw [inv_mul_eq_iff_eq_mul₀ hx0, mul_one] at he
  exact hn (he ▸ z.property)

variable [FiniteDimensional K L]

theorem valuation_factorial_power {Δ : Type*} [LinearOrderedCommGroupWithZero Δ]
    (w : Valuation L Δ) (x : L) :
    ∃ y : K, w x ^ (Module.finrank K L).factorial = w (algebraMap K L y) := by
  obtain ⟨n, a, hn, hd, he⟩ := w.exists_map_pow_eq_map_algebraMap_of_isAlgebraic
    (IsIntegral.of_finite K x).isAlgebraic
  obtain ⟨m, hm⟩ := Nat.dvd_factorial hn (hd.trans (minpoly.natDegree_le x))
  exact ⟨a ^ m, by rw [hm, pow_mul, he, map_pow, map_pow]⟩

theorem exists_scaled_valuation_extension :
    ∃ w : Valuation L Γ, ∀ x : K,
      w (algebraMap K L x) = v x ^ (Module.finrank K L).factorial := by
  obtain ⟨B, hv⟩ := exists_valuation_subring_extension v L
  let u := B.valuation
  let i := algebraMap K L
  let n := (Module.finrank K L).factorial
  choose r hr using valuation_factorial_power (K := K) L u
  have eq (x y : K) : u (i x) = u (i y) ↔ v x = v y :=
    Valuation.HasExtension.val_map_eq_iff v u _ _
  have one (x : K) (y : L) (hy : u y ^ n = u (i x)) : v (r y) = v x :=
    (eq _ _).mp ((hr y).symm.trans hy)
  have hn : n ≠ 0 := Nat.factorial_ne_zero _
  let w : Valuation L Γ := {
    toFun := fun x => v (r x)
    map_zero' := (one 0 0 (by rw [map_zero, zero_pow hn, map_zero, map_zero])).trans
      (map_zero v)
    map_one' := (one 1 1 (by rw [map_one, one_pow, map_one, map_one])).trans (map_one v)
    map_mul' := by
      intro x y
      rw [← map_mul v]
      apply one
      rw [map_mul, mul_pow, map_mul, map_mul]
      exact congrArg₂ (· * ·) (hr x) (hr y)
    map_add_le_max' := by
      intro x y
      rw [le_max_iff, ← Valuation.HasExtension.val_map_le_iff v u,
        ← Valuation.HasExtension.val_map_le_iff v u (r (x + y)) (r y),
        ← hr, ← hr, ← hr]
      exact (le_max_iff.mp (u.map_add x y)).imp
        (fun h => pow_le_pow_left₀ zero_le h _) (fun h => pow_le_pow_left₀ zero_le h _) }
  refine ⟨w, fun x => ?_⟩
  rw [← map_pow]
  exact one _ _ (by rw [map_pow, map_pow])

end B0194
