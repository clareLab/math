module

public import B0198.Arithmetic.SharpWeight
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Basic

public section

namespace B0198.Arithmetic

open MeasureTheory Bornology NumberField mixedEmbedding Units.dirichletUnitTheorem
open NumberField.Units Finset
open scoped Classical ContDiff Pointwise Topology

variable {K : Type*} [Field K] [NumberField K]

theorem logCell_neighborhood (K : Type*) [Field K] [NumberField K] :
    ∃ x : logSpace K, logCell K ∈ 𝓝 x := by
  let b := (basisUnitLattice K).ofZLatticeBasis ℝ
  let x := b.equivFunL.symm (fun _ => 1 / 2)
  have he (i) : b.equivFunL x i = 1 / 2 := congrFun (b.equivFunL.apply_symm_apply _) i
  have h (i) : ∀ᶠ y in 𝓝 x, b.equivFunL y i ∈ Set.Ico (0 : ℝ) 1 := by
    have hc : Continuous fun y => b.equivFunL y i := by fun_prop
    exact hc.continuousAt.eventually (Ico_mem_nhds (by dsimp only; rw [he]; norm_num)
      (by dsimp only; rw [he]; norm_num))
  refine ⟨x, ?_⟩
  apply Filter.mem_of_superset (Filter.eventually_all.mpr h)
  intro y hy
  exact fun i => hy i

theorem exists_logWeight (K : Type*) [Field K] [NumberField K] :
    ∃ B : logSpace K → ℝ, ContDiff ℝ ∞ B ∧ Function.support B ⊆ logCell K ∧
      Integrable B ∧ 0 < (∫ t, B t) := by
  obtain ⟨x, hx⟩ := logCell_neighborhood K
  obtain ⟨B, hs, hc, h, hr, he⟩ := exists_contDiff_tsupport_subset (n := ⊤) hx
  refine ⟨B, h, subset_closure.trans hs, h.continuous.integrable_of_hasCompactSupport hc,
    h.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hc ?_
      (show B x ≠ 0 by rw [he]; exact one_ne_zero)⟩
  · exact fun y => (hr ⟨y, rfl⟩).1

theorem signedWeight_bounded {W : ℝ → ℂ} {B : logSpace K → ℝ} {A : ℝ}
    (hB : Function.support B ⊆ logCell K)
    (h0 : W 0 = 0) (ha : 1 ≤ A) (hw : ∀ x, A < x → W x = 0) (s : RealSigns K) :
    IsBounded (Function.support (signedWeight B W s)) := by
  refine ((signedSector_bounded s).smul₀ A).subset ?_
  intro x hx
  have he : signSet x = s := by
    by_contra hn
    exact hx (by simp [signedWeight, hn])
  have hn : mixedEmbedding.norm x ≠ 0 := by
    intro h
    exact hx (by simp [signedWeight, he, h, h0])
  have hl : mixedEmbedding.norm x ≤ A := by
    by_contra! h
    exact hx (by simp [signedWeight, he, hw _ h])
  have hb : logMap x ∈ Function.support B :=
    fun h => hx (by simp [signedWeight, he, h])
  exact (mem_smul_signedSector (one_pos.trans_le ha) s x).mpr
    ⟨⟨hB hb, hn⟩, hl.trans (le_self_pow₀ ha Module.finrank_pos.ne'), he⟩

end B0198.Arithmetic
