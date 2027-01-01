module

public import B0198.Arithmetic.AffineIdealSum
public import B0198.Arithmetic.RayGeneratorData

@[expose] public section

namespace B0198.Arithmetic

open NumberField mixedEmbedding Units.dirichletUnitTheorem Bornology Finset
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]
variable {m J L : IntegralIdeal K} {w : 𝓞 K} {Y A : ℝ}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

noncomputable def signedWeight (B : logSpace K → ℝ) (W : ℝ → F)
    (s : RealSigns K) (x : mixedSpace K) : F :=
  if signSet x = s then B (logMap x) • W (mixedEmbedding.norm x) else 0

noncomputable def rayTranslate (L : IntegralIdeal K) (t : logSpace K) (hy : 0 < Y)
    (b : 𝓞 K) := rayDilation L t hy (mixedEmbedding K b.val)

noncomputable def rayLattice (m L : IntegralIdeal K) (t : logSpace K) (hy : 0 < Y) :=
  dilatedLattice (m * L) (rayScale L Y t) (rayScale_pos L t hy)

theorem rayPeriodization [Fintype (UnitResidue m)]
    (hj : IsCoprime J.val m.val) (hl : IsCoprime L.val m.val)
    (hw : (J * L).val = Ideal.span {w}) (hy : 0 < Y) (ha : 0 < A)
    (W : ℝ → F) (B : logSpace K → ℝ) (h0 : W 0 = 0)
    (hW : ∀ x, A < x → W x = 0)
    (hb : ∀ s, IsBounded (Function.support (signedWeight B W s))) (t : logSpace K) :
    generatorSum m J L (A * Y) (fun x => W (x / Y)) B t =
      ∑ u : UnitResidue m, let b := w * (residueUnit u).val
        latticeSum (rayLattice m L t hy)
          (signedWeight B W (signSet (mixedEmbedding K b.val))) (rayTranslate L t hy b) := by
  let b (u : UnitResidue m) := w * (residueUnit u).val
  let s (u : UnitResidue m) := signSet (mixedEmbedding K (b u).val)
  let D := rayDilation L t hy
  let g (x : 𝓞 K) := mixedEmbedding K x.val
  let r (x : 𝓞 K) := mixedEmbedding.norm (g x) / idealNorm L
  let f (u : UnitResidue m) (x : 𝓞 K) :=
    Set.indicator {z | z - b u ∈ (m * L).val} (fun z => signedWeight B W (s u) (D (g z))) x
  have he (u : UnitResidue m) : latticeSum (rayLattice m L t hy)
      (signedWeight B W (s u)) (rayTranslate L t hy (b u)) = ∑ᶠ x, f u x := by
    have hh := affineIdealSum (m * L) _ (rayScale_pos L t hy) (b u) (signedWeight B W (s u))
    rw [finsum_mem_def] at hh
    exact hh
  have hf (u : UnitResidue m) (_ : u ∈ univ) : (f u).HasFiniteSupport := by
    apply (finite_dilated_support (rayScale L Y t) (rayScale_pos L t hy) (hb (s u))).subset
    intro x h hn
    change signedWeight B W (s u) (D (g x)) = 0 at hn
    exact h (by simp [f, Set.indicator, hn])
  change _ = ∑ u : UnitResidue m, latticeSum (rayLattice m L t hy)
    (signedWeight B W (s u)) (rayTranslate L t hy (b u))
  rw [sum_congr rfl (fun u _ => he u), sum_finsum_comm _ f hf, generatorSum, finsum_mem_def]
  apply finsum_congr
  intro x
  let z := B (t + logMap (g x)) • W (r x / Y)
  let P (u : UnitResidue m) := x - b u ∈ (m * L).val ∧ signSet (g x) = s u
  have hv (u : UnitResidue m) : f u x = if P u then z else 0 := by
    have hh : B (logMap (D (g x))) • W (mixedEmbedding.norm (D (g x))) = z := by
      unfold D z r
      rw [rayDilation_norm]
      by_cases hx : mixedEmbedding.norm (g x) = 0
      · simp [hx, h0]
      rw [rayDilation_logMap _ _ _ hx]
    unfold f
    rw [Set.indicator, signedWeight, show signSet (D (g x)) = _ from rayDilation_sign L hy t _]
    simp only [Set.mem_ofPred_eq, hh, P, ite_and]
  rw [sum_congr rfl (fun u _ => hv u)]
  change (if x ∈ rayGenerators m J L (A * Y) then z else 0) = _
  by_cases hz : z = 0
  · simp [hz]
  have hx : x ≠ 0 := by
    intro h
    exact hz (by simp [z, r, g, h, h0])
  have hr : r x ≤ A * Y := by
    by_contra! h
    exact hz (by simp [z, hW _ ((lt_div_iff₀ hy).mpr h)])
  have ht : x ∈ rayGenerators m J L (A * Y) ↔ ∃ u, P u :=
    mem_rayGenerators hj hl hw (mul_pos ha hy).le x hx hr
  by_cases h : x ∈ rayGenerators m J L (A * Y)
  · obtain ⟨u, hu⟩ := ht.mp h
    rw [ite_eq_left h, sum_eq_single_of_mem u (mem_univ _), ite_eq_left hu]
    exact fun v _ hn => ite_eq_right fun hv =>
      hn (rayGenerator_unique hj hl hw _ v u hv.1 hv.2 hu.1 hu.2)
  · rw [ite_eq_right h]
    exact (sum_eq_zero fun u _ => ite_eq_right fun hu => h (ht.mpr ⟨u, hu⟩)).symm

end B0198.Arithmetic
