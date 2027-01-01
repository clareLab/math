module

public import B0198.Arithmetic.SectorDiscrepancy

public section

namespace B0198.Arithmetic

open NumberField NumberField.Units Finset Filter
open scoped Classical Topology

theorem rayCount_discrepancy (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 < C ∧ ∀ (m J L : IntegralIdeal K), IsCoprime J.val m.val →
      ClassGroup.mk0 J * ClassGroup.mk0 L = 1 →
      ∀ Y : ℝ, 1 ≤ Y → idealNorm (m * L) ≤ Y ^ (1 / (Module.finrank ℚ K : ℝ)) →
      |rayCount m J (fun _ => True) Y / Y - rayCoefficient m| ≤
        C * idealNorm (m * L) / Y ^ (1 / (Module.finrank ℚ K : ℝ)) * rayCoefficient m := by
  obtain ⟨C, hc, h⟩ := generatorSector_discrepancy K
  refine ⟨C, hc, fun m J L hj hL => ?_⟩
  have := finite_generatorResidues m J L
  let _ := Fintype.ofFinite (generatorResidues m J L)
  let a := ∑ _ : generatorResidues m J L, generatorCoefficient m L
  let w := (torsionOrder K : ℝ)
  have hw : 0 < w := Nat.cast_pos.mpr (torsionOrder_pos K)
  let f (Y : ℝ) := rayCount m J (fun _ => True) Y / Y
  let M := idealNorm (m * L)
  let d := 1 / (Module.finrank ℚ K : ℝ)
  have hd : 0 < d := one_div_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos)
  have he (Y : ℝ) (hy : 1 ≤ Y) (hm : M ≤ Y ^ d) :
      |f Y * w - a| ≤ C * M / Y ^ d * a := by
    let g (u : generatorResidues m J L) := (Nat.card (generatorSector u Y) : ℝ) / Y
    have hg : f Y * w = ∑ u, g u := by
      unfold f g w
      rw [← sum_div, ← rayCount_eq_generator_sum hj hL (zero_le_one.trans hy), div_mul_eq_mul_div]
    rw [hg]
    unfold a
    rw [← sum_sub_distrib, mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => h m J L u Y hy hm)
  have ht := tendsto_rpow_atTop hd
  have hl : Tendsto f atTop (𝓝 (rayCoefficient m)) := rayCount_limit m J hj
  have ha : rayCoefficient m * w = a := by
    have hz : Tendsto (fun Y : ℝ => C * M / Y ^ d * a) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := C * M)).div_atTop ht).mul_const a
    apply sub_eq_zero.mp
    apply abs_nonpos_iff.mp
    apply le_of_tendsto_of_tendsto ((hl.mul_const w).sub_const a).abs hz
    filter_upwards [eventually_ge_atTop (1 : ℝ), ht.eventually (eventually_ge_atTop M)]
      with Y hy hm
    exact he Y hy hm
  intro Y hy hm
  have hb := he Y hy hm
  rw [← ha, ← sub_mul, abs_mul, abs_of_pos hw, ← mul_assoc] at hb
  exact (mul_le_mul_iff_of_pos_right hw).mp hb

theorem bounded_inverse_class (K : Type*) [Field K] [NumberField K] :
    ∃ D : ℝ, 0 < D ∧ ∀ J : IntegralIdeal K, ∃ L : IntegralIdeal K,
      idealNorm L ≤ D ∧ ClassGroup.mk0 J * ClassGroup.mk0 L = 1 := by
  choose I hI using (ClassGroup.mk0_surjective (R := 𝓞 K))
  let f (c : ClassGroup (𝓞 K)) := idealNorm (I c)
  have hp (c) : 0 ≤ f c := (idealNorm_pos (I c)).le
  refine ⟨(∑ c, f c) + 1, add_pos_of_nonneg_of_pos (sum_nonneg fun c _ => hp c) one_pos,
    fun J => ⟨I (ClassGroup.mk0 J)⁻¹, ?_, by rw [hI, mul_inv_cancel]⟩⟩
  exact (single_le_sum (f := f) (fun c _ => hp c) (mem_univ _)).trans
    (le_add_of_nonneg_right zero_le_one)

end B0198.Arithmetic
