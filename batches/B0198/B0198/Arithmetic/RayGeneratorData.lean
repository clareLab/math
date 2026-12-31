module

public import B0198.Arithmetic.GeneratorUnits
public import B0198.Arithmetic.PrincipalRay

public section

namespace B0198.Arithmetic

open NumberField mixedEmbedding Finset
open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]
variable {m J L : IntegralIdeal K} {w : 𝓞 K} {X : ℝ}

theorem generator_of_ne_zero {x : 𝓞 K} (hx : x ∈ L.val) (hn : x ≠ 0) :
    ∃ I : IntegralIdeal K, (I * L).val = Ideal.span {x} := by
  have hd : L ∣ principalIdeal x hn :=
    nonZeroDivisors_dvd_iff_dvd_coe.mpr (Ideal.dvd_span_singleton.mpr hx)
  obtain ⟨I, hi⟩ := hd
  refine ⟨I, ?_⟩
  rw [mul_comm, ← hi]
  rfl

theorem mem_rayGenerators (hj : IsCoprime J.val m.val) (hl : IsCoprime L.val m.val)
    (hw : (J * L).val = Ideal.span {w}) (hx : 0 ≤ X) (x : 𝓞 K) (hn : x ≠ 0)
    (hX : mixedEmbedding.norm (mixedEmbedding K x.val) / idealNorm L ≤ X) :
    x ∈ rayGenerators m J L X ↔
      ∃ u : UnitResidue m, x - w * (residueUnit u).val ∈ (m * L).val ∧
        signSet (mixedEmbedding K x.val) =
          signSet (mixedEmbedding K (w * (residueUnit u).val).val) := by
  have hc : IsCoprime (J * L).val m.val := hj.mul_left hl
  have hd {A : IntegralIdeal K} {y : 𝓞 K} (h : (A * L).val = Ideal.span {y}) :
      y ∈ L.val := by
    apply Ideal.dvd_span_singleton.mp
    rw [← h, Submonoid.coe_mul]
    exact dvd_mul_left _ _
  constructor
  · rintro ⟨I, hi, he⟩
    obtain ⟨u, hu⟩ := (rayEquivalent_iff_data he hw hc).mp
      ((rayEquivalent.mul_cancel L).mpr (mem_filter.mp hi).2.2)
    exact ⟨u, (mem_residue_product hl (L.val.mul_mem_right _ (hd hw)) _).mpr
      ⟨hd he, (congrArg Prod.fst hu)⟩, congrArg Prod.snd hu⟩
  · rintro ⟨u, hu, hs⟩
    obtain ⟨h, he⟩ := (mem_residue_product hl (L.val.mul_mem_right _ (hd hw)) _).mp hu
    obtain ⟨I, hi⟩ := generator_of_ne_zero h hn
    rw [generator_norm hi, mul_div_cancel_right₀ _ (idealNorm_pos L).ne'] at hX
    exact ⟨I, mem_filter.mpr ⟨(mem_idealsUpTo hx I).mpr hX, trivial,
      (rayEquivalent.mul_cancel L).mp ((rayEquivalent_iff_data hi hw hc).mpr
        ⟨u, Prod.ext he hs⟩)⟩, hi⟩

theorem rayGenerator_unique (hj : IsCoprime J.val m.val) (hl : IsCoprime L.val m.val)
    (hw : (J * L).val = Ideal.span {w}) (x : 𝓞 K)
    (u v : UnitResidue m) (hu : x - w * (residueUnit u).val ∈ (m * L).val)
    (hu' : signSet (mixedEmbedding K x.val) =
      signSet (mixedEmbedding K (w * (residueUnit u).val).val))
    (hv : x - w * (residueUnit v).val ∈ (m * L).val)
    (hv' : signSet (mixedEmbedding K x.val) =
      signSet (mixedEmbedding K (w * (residueUnit v).val).val)) :
    u = v := by
  have hn : w ≠ 0 := fun h =>
    nonZeroDivisors.coe_ne_zero (J * L) (hw.trans (Ideal.span_singleton_eq_bot.mpr h))
  have hc : IsCoprime (Ideal.span {w}) m.val := hw ▸
    (show IsCoprime (J * L).val m.val from hj.mul_left hl)
  apply rayData_unique hn hc
  apply Prod.ext
  · exact (Ideal.Quotient.eq.mpr (Ideal.mul_le_left hu)).symm.trans
      (Ideal.Quotient.eq.mpr (Ideal.mul_le_left hv))
  · exact hu'.symm.trans hv'

end B0198.Arithmetic
