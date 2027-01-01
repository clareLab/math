module

public import B0198.Arithmetic.RayResidues

public section

namespace B0198.Arithmetic

open NumberField
open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K] {m I J : IntegralIdeal K}

theorem rayData_mul_of_positive {a x : 𝓞 K} (ha : a - 1 ∈ m.val)
    (hs : ∀ σ : K →+* ℝ, 0 < σ a.val) : rayData m (a * x) = rayData m x := by
  rw [rayData_eq_iff, map_mul, Ideal.Quotient.eq.mpr ha, map_one, one_mul]
  refine ⟨rfl, fun σ => ?_⟩
  change 0 < σ (a.val * x.val) ↔ _
  rw [map_mul, mul_pos_iff_of_pos_left (hs σ)]

theorem rayEquivalent_iff_data {x w : 𝓞 K} (hi : I.val = Ideal.span {x})
    (hj : J.val = Ideal.span {w}) (hc : IsCoprime J.val m.val) :
    rayEquivalent m I J ↔ ∃ u : UnitResidue m,
      rayData m x = rayData m (w * (residueUnit u).val) := by
  have hn {a : 𝓞 K} {A : IntegralIdeal K} (he : A.val = Ideal.span {a}) : a ≠ 0 :=
    fun h => nonZeroDivisors.coe_ne_zero A (he.trans (Ideal.span_singleton_eq_bot.mpr h))
  have hw := hn hj
  constructor
  · rintro ⟨a, b, _, _, ha, hb, hs, he⟩
    rw [hi, hj, Ideal.span_singleton_mul_span_singleton,
      Ideal.span_singleton_mul_span_singleton] at he
    obtain ⟨v, hv⟩ := Ideal.span_singleton_eq_span_singleton.mp he.symm
    let u : UnitResidue m := ⟨rayData m v.val, v, rfl⟩
    refine ⟨u, ?_⟩
    rw [mul_assoc] at hv
    have hc' : IsCoprime (Ideal.span {w}) m.val := hj ▸ hc
    calc
      rayData m x = rayData m (a * x) :=
        (rayData_mul_of_positive ha (fun σ => (hs σ).1)).symm
      _ = rayData m (b * (w * v.val)) := by rw [hv]
      _ = rayData m (w * v.val) := rayData_mul_of_positive hb (fun σ => (hs σ).2)
      _ = _ := (rayData_mul_iff hw v.ne_zero (residueUnit u).ne_zero hc').mpr
        (residueUnit_spec u).symm
  · rintro ⟨u, hu⟩
    obtain ⟨he, hs⟩ := (rayData_eq_iff _ _ _).mp hu.symm
    have hj' : J.val = Ideal.span {w * (residueUnit u).val} := by
      rw [Ideal.span_singleton_mul_right_unit (residueUnit u).isUnit, hj]
    exact (rayEquivalent_of_residue (hn hj') (hn hi) hj' hi hc he hs).symm

theorem rayData_unique {w : 𝓞 K} (hw : w ≠ 0) (hc : IsCoprime (Ideal.span {w}) m.val) :
    Function.Injective (fun u : UnitResidue m => rayData m (w * (residueUnit u).val)) := by
  intro u v h
  apply Subtype.ext
  rw [← residueUnit_spec, ← residueUnit_spec]
  exact (rayData_mul_iff hw (residueUnit u).ne_zero (residueUnit v).ne_zero hc).mp h

theorem mem_residue_product {L : IntegralIdeal K} (hl : IsCoprime L.val m.val)
    {b : 𝓞 K} (hb : b ∈ L.val) (x : 𝓞 K) :
    x - b ∈ (m * L).val ↔
      x ∈ L.val ∧ Ideal.Quotient.mk m.val x = Ideal.Quotient.mk m.val b := by
  rw [Submonoid.coe_mul, Ideal.mul_eq_inf_of_isCoprime hl.symm, Ideal.mem_inf,
    Ideal.Quotient.eq, and_comm]
  exact and_congr_left fun _ => ⟨fun h => by simpa using L.val.add_mem h hb,
    fun h => L.val.sub_mem h hb⟩

end B0198.Arithmetic
