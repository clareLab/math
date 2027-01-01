module

public import B0198.Arithmetic.RealOrthants
public import B0198.Arithmetic.CubeFaces
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

namespace B0198.Arithmetic

open NumberField InfinitePlace mixedEmbedding fundamentalCone Units.dirichletUnitTheorem
open Set
open scoped Classical Pointwise

variable {K : Type*} [Field K] [NumberField K]

noncomputable def radialMap (x : realSpace K) : realSpace K :=
  x w₀ • expMapBasis (fun w => if w = w₀ then 0 else x w)

theorem radialMap_smooth : ContDiff ℝ 1 (radialMap (K := K)) := by
  have he : ContDiff ℝ 1 (expMapBasis : realSpace K → realSpace K) := by
    apply contDiff_pi.mpr
    intro w
    simp only [expMapBasis_apply, expMap_apply]
    change ContDiff ℝ 1 (fun x => Real.exp
      ((↑w.mult)⁻¹ * ((completeBasis K).equivFunL.symm x) w))
    fun_prop
  have hs : ContDiff ℝ 1 (fun x : realSpace K => fun w => if w = w₀ then 0 else x w) := by
    apply contDiff_pi.mpr
    intro w
    by_cases h : w = w₀ <;> simp only [h, ite_true, ite_false] <;> fun_prop
  exact (show ContDiff ℝ 1 (fun x : realSpace K => x w₀) by fun_prop).smul (he.comp hs)

theorem frontier_radial {z : mixedSpace K} (hz : z ∈ frontier (normLeOne K)) :
    ∃ x ∈ Icc (0 : realSpace K) 1, radialMap x = normAtAllPlaces z ∧
      ∃ i, x i = 0 ∨ x i = 1 := by
  have hc : normAtAllPlaces z ∈ compactSet K := closure_normLeOne_subset K hz.1
  rw [compactSet_eq_union] at hc
  rcases hc with ⟨y, hy, he⟩ | he
  · have hn : y ∉ interior (paramSet K) :=
      fun h => hz.2 (subset_interior_normLeOne K ⟨y, h, he⟩)
    rw [closure_paramSet, mem_univ_pi] at hy
    let x := fun w => if w = w₀ then Real.exp (y w₀) else y w
    have hw : y w₀ ≤ 0 := by simpa using hy w₀
    have ha (w) (h : w ≠ w₀) : y w ∈ Icc (0 : ℝ) 1 := by simpa [h] using hy w
    have hx (w) : x w ∈ Icc (0 : ℝ) 1 := by
      unfold x
      split
      · exact ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr hw⟩
      · exact ha _ ‹_›
    refine ⟨x, ⟨fun i => (hx i).1, fun i => (hx i).2⟩, ?_, ?_⟩
    · rw [← he, expMapBasis_apply'' y, radialMap]
      simp [x]
      apply congrArg expMapBasis
      funext w
      split_ifs <;> rfl
    · by_contra! h
      apply hn
      rw [interior_paramSet, mem_univ_pi]
      intro w
      split_ifs with h'
      · subst w
        exact lt_of_le_of_ne hw (fun h₀ => (h w₀).2 (by simp [x, h₀]))
      · have hb : x w = y w := ite_eq_right h'
        exact ⟨lt_of_le_of_ne (ha w h').1 (fun a => (h w).1 (hb.trans a.symm)),
          lt_of_le_of_ne (ha w h').2 (fun a => (h w).2 (hb.trans a))⟩
  · change normAtAllPlaces z = 0 at he
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [radialMap, he], w₀, Or.inl rfl⟩

end B0198.Arithmetic
