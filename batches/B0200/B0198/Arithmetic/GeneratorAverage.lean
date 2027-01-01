module

public import B0198.Arithmetic.UnitAverage

@[expose] public section

namespace B0198.Arithmetic

open MeasureTheory Bornology Finset NumberField NumberField.Units Units.dirichletUnitTheorem
open mixedEmbedding
open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]
variable {m J L : IntegralIdeal K} {Y : ℝ}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

noncomputable def generatorSum (m J L : IntegralIdeal K) (Y : ℝ) (W : ℝ → F)
    (B : logSpace K → ℝ) (t : logSpace K) :=
  ∑ᶠ x ∈ rayGenerators m J L Y, B (t + logMap (mixedEmbedding K x.val)) •
    W (mixedEmbedding.norm (mixedEmbedding K x.val) / idealNorm L)

omit [CompleteSpace F] in
theorem generatorSum_eq (g : rayIdealSublevel m J Y → 𝓞 K)
    (hg : ∀ I, (I.val * L).val = Ideal.span {g I}) (W : ℝ → F)
    (B : logSpace K → ℝ) (t : logSpace K) :
    generatorSum m J L Y W B t =
      ∑ᶠ z : (rayIdealSublevel m J Y × torsion K) × unitLattice K,
        B (t + z.2.val + logMap (mixedEmbedding K (g z.1.1).val)) •
          W (idealNorm z.1.1.val) := by
  let A := ↥(rayIdealSublevel m J Y)
  let e : (A × torsion K) × unitLattice K ≃ A × (𝓞 K)ˣ :=
    (Equiv.prodAssoc A _ _).trans (Equiv.prodCongr (Equiv.refl A) (unitDecomposition K))
  let f (z : A × (𝓞 K)ˣ) := g z.1 * z.2.val
  have he : Set.BijOn (f ∘ e) Set.univ (rayGenerators m J L Y) :=
    (rayGenerator_bijective g hg).comp e.bijective.bijOn_univ
  unfold generatorSum
  symm
  rw [← finsum_mem_univ]
  apply finsum_mem_eq_of_bijOn _ he
  rintro ⟨⟨I, ζ⟩, w⟩ _
  let u := logUnit w * ζ.val
  let x := mixedEmbedding K (g I).val
  have hm : mixedEmbedding K (g I * u.val).val = u • x := by
    rw [mul_comm]
    exact (unit_smul_eq_iff_mul_eq.mpr rfl).symm
  have hn : mixedEmbedding.norm x = idealNorm I.val * idealNorm L := generator_norm (hg I)
  have h0 : mixedEmbedding.norm x ≠ 0 :=
    hn.symm ▸ (mul_pos (idealNorm_pos _) (idealNorm_pos _)).ne'
  change B (t + w.val + logMap x) • W (idealNorm I.val) =
    B (t + logMap (mixedEmbedding K (g I * u.val).val)) •
      W (mixedEmbedding.norm (mixedEmbedding K (g I * u.val).val) / idealNorm L)
  rw [hm, logMap_unit_smul _ h0, norm_unit_smul, hn, mul_div_cancel_right₀ _ (idealNorm_pos L).ne',
    logUnit_torsion, add_assoc]

theorem generatorAverage (hL : ClassGroup.mk0 J * ClassGroup.mk0 L = 1)
    (Y : ℝ) (W : ℝ → F) {B : logSpace K → ℝ} (hb : IsBounded (Function.support B))
    (hi : Integrable B) :
    IntegrableOn (generatorSum m J L Y W B) (latticeCell (unitLattice K)) volume ∧
    (∫ t in latticeCell (unitLattice K), generatorSum m J L Y W B t) =
      ((∫ t, B t) * (torsionOrder K : ℝ)) •
        ∑ I ∈ rayIdealSublevel m J Y, W (idealNorm I) := by
  choose g hg using (exists_ray_generator (m := m) (Y := Y) hL)
  let A := ↥(rayIdealSublevel m J Y)
  let s (i : A × torsion K) := logMap (mixedEmbedding K (g i.1).val)
  let z (i : A × torsion K) := W (idealNorm i.1.val)
  let := Fintype.ofFinite (torsion K)
  have hu := unit_average hb hi s z
  have he := funext (generatorSum_eq g hg W B)
  rw [he]
  refine ⟨hu.1, hu.2.trans ?_⟩
  rw [Fintype.sum_prod_type, mul_smul, ← Finset.sum_coe_sort (rayIdealSublevel m J Y)]
  unfold z
  simp only [Finset.sum_const, card_univ, torsionOrder, Nat.card_eq_fintype_card,
    Nat.cast_smul_eq_nsmul, Finset.smul_sum]
  rfl

end B0198.Arithmetic
