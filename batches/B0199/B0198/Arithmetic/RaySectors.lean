module

public import B0198.Arithmetic.ConeGenerators

@[expose] public section

namespace B0198.Arithmetic

open NumberField mixedEmbedding fundamentalCone
open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K] {m J L : IntegralIdeal K}
variable {w : 𝓞 K} {Y : ℝ}

theorem generator_norm {I : IntegralIdeal K} {x : 𝓞 K}
    (h : (I * L).val = Ideal.span {x}) :
    mixedEmbedding.norm (mixedEmbedding K x.val) = idealNorm I * idealNorm L := by
  rw [← idealNorm_mul, idealNorm, h, Ideal.absNorm_span_singleton, Nat.cast_natAbs,
    ← Rat.cast_intCast, Int.cast_abs, Algebra.coe_norm_int, norm_eq_norm]

theorem generator_exists {x : 𝓞 K} (hx : x ∈ L.val)
    (hc : mixedEmbedding K x.val ∈ fundamentalCone K) :
    ∃ I : IntegralIdeal K, (I * L).val = Ideal.span {x} := by
  have hn : x ≠ 0 := by
    intro he
    have := norm_pos_of_mem hc
    simp [he] at this
  let A : IntegralIdeal K := ⟨Ideal.span {x}, mem_nonZeroDivisors_of_ne_zero
    (mt Ideal.span_singleton_eq_bot.mp hn)⟩
  have hd : L ∣ A := nonZeroDivisors_dvd_iff_dvd_coe.mpr (Ideal.dvd_span_singleton.mpr hx)
  obtain ⟨I, hi⟩ := hd
  refine ⟨I, ?_⟩
  rw [mul_comm, ← hi]

noncomputable def raySector (L : IntegralIdeal K) (w : 𝓞 K) (Y : ℝ) (u : UnitResidue m) :=
  let b := w * (residueUnit u).val
  sectorPoints (m * L) b (signSet (mixedEmbedding K b.val)) (Y * idealNorm L)

theorem mem_raySector (hl : IsCoprime L.val m.val) (hw : w ∈ L.val)
    (u : UnitResidue m) (x : 𝓞 K) :
    x ∈ raySector L w Y u ↔ x ∈ L.val ∧ mixedEmbedding K x.val ∈ fundamentalCone K ∧
      mixedEmbedding.norm (mixedEmbedding K x.val) ≤ Y * idealNorm L ∧
      rayData m x = rayData m (w * (residueUnit u).val) := by
  have hb := L.val.mul_mem_right (residueUnit u).val hw
  simp only [raySector, sectorPoints, Set.mem_ofPred_eq, mem_residue_product hl hb,
    rayData, Prod.mk.injEq]
  tauto

theorem mem_coneGenerators_iff (hj : IsCoprime J.val m.val) (hl : IsCoprime L.val m.val)
    (hw : (J * L).val = Ideal.span {w}) (hy : 0 ≤ Y) (x : 𝓞 K) :
    x ∈ coneGenerators m J L Y ↔ ∃ u : UnitResidue m, x ∈ raySector L w Y u := by
  have hc : IsCoprime (J * L).val m.val := hj.mul_left hl
  have hd {A : IntegralIdeal K} {y : 𝓞 K} (h : (A * L).val = Ideal.span {y}) :
      y ∈ L.val := by
    apply Ideal.dvd_span_singleton.mp
    rw [← h, Submonoid.coe_mul]
    exact dvd_mul_left _ _
  simp only [mem_raySector hl (hd hw)]
  constructor
  · rintro ⟨hx, I, hi, he⟩
    obtain ⟨hi', _, hr⟩ := Finset.mem_filter.mp hi
    obtain ⟨u, hu⟩ := (rayEquivalent_iff_data he hw hc).mp
      ((rayEquivalent.mul_cancel L).mpr hr)
    refine ⟨u, hd he, hx, ?_, hu⟩
    rw [generator_norm he]
    exact mul_le_mul_of_nonneg_right ((mem_idealsUpTo hy I).mp hi') (idealNorm_pos L).le
  · rintro ⟨u, hx, hc', hn, he⟩
    obtain ⟨I, hi⟩ := generator_exists hx hc'
    refine ⟨hc', I, Finset.mem_filter.mpr ⟨(mem_idealsUpTo hy I).mpr ?_, trivial, ?_⟩, hi⟩
    · rw [generator_norm hi] at hn
      exact (mul_le_mul_iff_of_pos_right (idealNorm_pos L)).mp hn
    · exact (rayEquivalent.mul_cancel L).mp ((rayEquivalent_iff_data hi hw hc).mpr ⟨u, he⟩)

end B0198.Arithmetic
