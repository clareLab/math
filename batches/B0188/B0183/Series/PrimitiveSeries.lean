module

public import B0176.Series.Map
public import B0176.Series.Equivalences
public import B0183.Series.TruncatedAction
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

@[expose] public section

open B0176 B0176.Series

noncomputable section

namespace B0183.Series

open Submodule.IsPrincipal IsLocalRing

universe u v

theorem exists_primitive_series {R : Type u} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [IsLocalRing R] {X : Type v} {f : Series R X} (hf : f ≠ 0) :
    ∃ (s : R) (g : Series R X), s ≠ 0 ∧ f = C s * g ∧
      Series.map (residue R) g ≠ 0 := by
  let I := Ideal.span (Set.range f.coeff)
  let s := generator I
  have hd : ∀ w, s ∣ f.coeff w :=
    fun w => (mem_iff_generator_dvd I).mp (Ideal.subset_span (Set.mem_range_self w))
  choose a ha using hd
  have hs : s ≠ 0 := by
    intro hz
    exact hf (Series.ext fun w => by rw [ha, hz, zero_mul, coeff_zero])
  let g : Series R X := ⟨a⟩
  refine ⟨s, g, hs, Series.ext fun w => by rw [coeff_C_mul]; exact ha w, ?_⟩
  intro hg
  have hle : I ≤ Ideal.span {s} * maximalIdeal R := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨w, rfl⟩
    refine Ideal.mem_span_singleton_mul.mpr ⟨a w, ?_, (ha w).symm⟩
    rw [← residue_eq_zero_iff]
    exact congrArg (fun z => z.coeff w) hg
  obtain ⟨x, hx, he⟩ := Ideal.mem_span_singleton_mul.mp (hle (generator_mem I))
  have hx1 := mul_left_cancel₀ hs (he.trans (mul_one s).symm)
  rw [hx1] at hx
  exact hx isUnit_one

theorem exists_mul_eq_monomial {k : Type u} [Field k] {g : Series k Unit} (hg : g ≠ 0) :
    ∃ (d : ℕ) (u : Series k Unit), g * u = monomial k d := by
  let f := toPowerSeries g
  have hf : f ≠ 0 := fun h => hg (toPowerSeries.injective (h.trans (map_zero _).symm))
  let v := PowerSeries.Unit_of_divided_by_X_pow_order f
  have he : PowerSeries.X ^ f.order.toNat * (v : PowerSeries k) = f := by
    unfold v
    rw [PowerSeries.Unit_of_divided_by_X_pow_order_nonzero hf,
      PowerSeries.X_pow_order_mul_divXPowOrder]
  refine ⟨f.order.toNat, toPowerSeries.symm (↑v⁻¹), toPowerSeries.injective ?_⟩
  rw [map_mul, RingEquiv.apply_symm_apply]
  have hpow : toPowerSeries (monomial k f.order.toNat) = PowerSeries.X ^ f.order.toNat := by
    refine PowerSeries.ext fun n => ?_
    simp [toPowerSeries, monomial, PowerSeries.coeff_X_pow]
  rw [hpow]
  change f * _ = _
  exact (congrArg (· * (↑v⁻¹ : PowerSeries k)) he.symm).trans (by rw [mul_assoc]; simp)

end B0183.Series
