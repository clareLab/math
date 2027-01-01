module

public import B0198.Arithmetic.RayPeriodization
public import B0198.Arithmetic.RayFiniteness

@[expose] public section

namespace B0198.Arithmetic

open MeasureTheory Bornology Finset NumberField NumberField.Units Units.dirichletUnitTheorem
open mixedEmbedding
open scoped Classical

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem integral_deviation {E : Type*} [MeasurableSpace E] {μ : Measure E} {s : Set E}
    (hs : μ s ≠ ⊤) {f : E → F} (hf : IntegrableOn f s μ)
    (z : F) (C : ℝ) (h : ∀ t, ‖f t - z‖ ≤ C) :
    ‖(∫ t in s, f t ∂μ) - μ.real s • z‖ ≤ μ.real s * C := by
  have hh := integral_mono (hf.sub (integrableOn_const hs)).norm (integrableOn_const hs) h
  have hu := (norm_integral_le_integral_norm _).trans hh
  change ‖∫ x in s, f x - z ∂μ‖ ≤ ∫ _ in s, C ∂μ at hu
  rwa [integral_sub hf (integrableOn_const hs), setIntegral_const, setIntegral_const,
    smul_eq_mul] at hu

variable {K : Type*} [Field K] [NumberField K]
variable {m J : IntegralIdeal K} {Y A : ℝ}

noncomputable def rayMass (m : IntegralIdeal K) (B : logSpace K → ℝ) : ℝ :=
  volume.real (latticeCell (unitLattice K)) * Nat.card (UnitResidue m) /
    (residueCovolume m * ((∫ t, B t) * (torsionOrder K : ℝ)))

theorem residueCovolume_pos (m : IntegralIdeal K) : 0 < residueCovolume m := by
  unfold residueCovolume
  rw [← covolume_residue_lattice (1 : IntegralIdeal K) m]
  exact div_pos (ZLattice.covolume_pos _ _) (idealNorm_pos _)

theorem rayMass_pos (m : IntegralIdeal K) {B : logSpace K → ℝ} (hb : 0 < ∫ t, B t) :
    0 < rayMass m B := by
  have := unitResidue_finite m
  have : Nonempty (UnitResidue m) := ⟨⟨_, 1, rfl⟩⟩
  have hp : 0 < volume.real (latticeCell (unitLattice K)) := by
    rw [latticeCell, ← ZLattice.covolume_eq_measure_fundamentalDomain _ _
      (ZLattice.isAddFundamentalDomain _ volume)]
    exact ZLattice.covolume_pos _ _
  exact div_pos (mul_pos hp (Nat.cast_pos.mpr Nat.card_pos))
    (mul_pos (residueCovolume_pos _) (mul_pos hb (Nat.cast_pos.mpr (torsionOrder_pos K))))

theorem rayMean (hj : IsCoprime J.val m.val) (hy : 0 < Y) (ha : 0 < A)
    (W : ℝ → F) {B : logSpace K → ℝ} (hb : IsBounded (Function.support B))
    (hi : Integrable B) (hp : 0 < ∫ t, B t) (h0 : W 0 = 0)
    (hW : ∀ x, A < x → W x = 0)
    (hs : ∀ s, IsBounded (Function.support (signedWeight B W s))) (z : F) (C : ℝ)
    (he : ∀ (L : IntegralIdeal K) (t : logSpace K) (s : RealSigns K) (x : mixedSpace K),
      ‖(residueCovolume m / Y) • latticeSum (rayLattice m L t hy) (signedWeight B W s) x - z‖ ≤ C) :
    ‖(∑ I ∈ rayIdealSublevel m J (A * Y), W (idealNorm I / Y)) -
      (rayMass m B * Y) • z‖ ≤ rayMass m B * Y * C := by
  have := unitResidue_finite m
  let := Fintype.ofFinite (UnitResidue m)
  obtain ⟨L, hl, hL⟩ := exists_inverse_class hj
  obtain ⟨w, _, hw⟩ := ClassGroup.mk0_eq_mk0_inv_iff.mp
    (eq_inv_iff_mul_eq_one.mpr hL)
  let f := generatorSum m J L (A * Y) (fun u => W (u / Y)) B
  let V := residueCovolume m / Y
  let n : ℝ := Fintype.card (UnitResidue m)
  let D := latticeCell (unitLattice K)
  have ht (t : logSpace K) : ‖V • f t - n • z‖ ≤ n * C := by
    unfold f
    rw [rayPeriodization hj hl hw hy ha _ _ h0 hW hs, Finset.smul_sum,
      show n • z = ∑ _ : UnitResidue m, z by
        rw [sum_const, card_univ]; exact Nat.cast_smul_eq_nsmul ℝ _ _, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => C) fun u _ => ?_).trans ?_)
    · exact he L t _ _
    · rw [sum_const, nsmul_eq_mul, card_univ]
  obtain ⟨hf, hu⟩ := generatorAverage (m := m) hL (A * Y) (fun u => W (u / Y)) hb hi
  have hh := integral_deviation (s := D) (latticeCell_bounded _).measure_lt_top.ne
    (hf.smul V) _ _ ht
  let c := (∫ t, B t) * (torsionOrder K : ℝ)
  have hv : 0 < V * c := mul_pos (div_pos (residueCovolume_pos m) hy)
    (mul_pos hp (Nat.cast_pos.mpr (torsionOrder_pos K)))
  have ha' : V * c * (rayMass m B * Y) = volume.real D * n := by
    have := residueCovolume_pos m
    have ht' : 0 < (torsionOrder K : ℝ) := Nat.cast_pos.mpr (torsionOrder_pos K)
    unfold V c rayMass D n
    rw [Nat.card_eq_fintype_card]
    field_simp
  apply (mul_le_mul_iff_right₀ hv).mp
  rw [← Real.norm_of_nonneg hv.le, ← _root_.norm_smul, smul_sub, ← mul_smul, ha',
    Real.norm_of_nonneg hv.le, ← mul_assoc (V * c) _ C, ha']
  unfold D at hh
  simp only [Pi.smul_apply] at hh
  rw [integral_smul, hu, ← mul_smul, ← mul_smul, ← mul_assoc _ n C] at hh
  exact hh

end B0198.Arithmetic
