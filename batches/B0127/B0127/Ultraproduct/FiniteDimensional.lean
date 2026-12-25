module

public import B0060.Basic.TensorFD
public import B0127.Ultraproduct.FaithfulTrace
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.RingTheory.Artinian.Module

@[expose] public section

namespace B0127

open Statements B0060.Statements B0060 Filter Topology
open scoped ComplexOrder

universe u

theorem isNullAlong_of_eq_zero {ι : Type u} {U : Ultrafilter ι} {d : ι → ℕ}
    {x : (i : ι) → Mat (d i)} (h : ∀ i, x i = 0) : IsNullAlong U d x :=
  isNullAlong_zero.congr (Eventually.of_forall fun i => (h i).symm)

theorem qaModel_of_injective {𝒜 : Type u} [CStarAlgebra 𝒜] [Nontrivial 𝒜] {n : ℕ}
    (hn : 0 < n) (ρ : 𝒜 →⋆ₐ[ℂ] Mat n) (hρ : Function.Injective ρ) : qaModel 𝒜 := by
  refine qaModel_iff.mpr ⟨inferInstance, ⟨PUnit.{u + 1}, pure PUnit.unit, fun _ => n,
    fun a _ => ρ a, fun _ => hn, fun a => ⟨‖ρ a‖, fun _ => le_rfl⟩,
    isNullAlong_of_eq_zero fun _ => ?_, fun a b => isNullAlong_of_eq_zero fun _ => ?_,
    fun c a => isNullAlong_of_eq_zero fun _ => ?_,
    fun a b => isNullAlong_of_eq_zero fun _ => ?_,
    fun a => isNullAlong_of_eq_zero fun _ => ?_⟩, fun a ha => ?_⟩
  · simp
  · simp
  · simp
  · simp
  · exact sub_eq_zero.mpr (map_star ρ a)
  · have h1 := (isNullAlong_iff _).mp ha
    have h2 : hsNormSq (ρ a) = 0 :=
      tendsto_nhds_unique (tendsto_pure_nhds (fun _ : PUnit.{u + 1} => hsNormSq (ρ a)) _) h1
    rw [hsNormSq_eq_zero_iff hn.ne'] at h2
    exact (map_eq_zero_iff ρ hρ).mp h2

section FaithfulState

variable {𝒜 : Type u} [CStarAlgebra 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜]

noncomputable def gnsVecLinear (g : 𝒜 →ₚ[ℂ] ℂ) : 𝒜 →ₗ[ℂ] g.GNS where
  toFun := gnsVec g
  map_add' a b := by simp [gnsVec, UniformSpace.Completion.coe_add]
  map_smul' c a := by simp [gnsVec, UniformSpace.Completion.coe_smul]

theorem mem_ker_gnsVecLinear (g : 𝒜 →ₚ[ℂ] ℂ) (a : 𝒜) :
    a ∈ LinearMap.ker (gnsVecLinear g) ↔ g (star a * a) = 0 := by
  rw [LinearMap.mem_ker, ← norm_gnsVec_sq]
  change gnsVec g a = 0 ↔ ((‖gnsVec g a‖ : ℂ)) ^ 2 = 0
  constructor
  · intro h
    rw [h, norm_zero, Complex.ofReal_zero, zero_pow two_ne_zero]
  · intro h
    have h1 : ‖gnsVec g a‖ = 0 := by exact_mod_cast pow_eq_zero_iff (two_ne_zero) |>.mp h
    exact norm_eq_zero.mp h1

theorem exists_faithful_state [Nontrivial 𝒜] [FiniteDimensional ℂ 𝒜] :
    ∃ g : 𝒜 →ₚ[ℂ] ℂ, g 1 = 1 ∧ ∀ a, g (star a * a) = 0 → a = 0 := by
  classical
  let K : (𝒜 →ₚ[ℂ] ℂ) → Submodule ℂ 𝒜 := fun g => LinearMap.ker (gnsVecLinear g)
  let S : Set (Submodule ℂ 𝒜) :=
    {N | ∃ F : Finset (𝒜 →ₚ[ℂ] ℂ), (∀ g ∈ F, g 1 = 1) ∧ N = ⨅ g ∈ F, K g}
  obtain ⟨N, ⟨F, hF1, rfl⟩, hmin⟩ :=
    IsArtinian.set_has_minimal S ⟨⊤, ∅, by simp, by simp⟩
  have hbot : ∀ a, (∀ g ∈ F, g (star a * a) = 0) → a = 0 := by
    intro a ha
    by_contra hne
    obtain ⟨g, hg1, hga⟩ := exists_norming_state a hne
    refine hmin (⨅ h ∈ insert g F, K h) ⟨insert g F, ?_, rfl⟩ ?_
    · intro h hh
      rcases Finset.mem_insert.mp hh with rfl | hh
      · exact hg1
      · exact hF1 h hh
    · rw [Finset.iInf_insert]
      refine lt_of_le_of_ne inf_le_right fun heq => ?_
      have haN : a ∈ ⨅ h ∈ F, K h := by
        simp only [Submodule.mem_iInf]
        exact fun h hh => (mem_ker_gnsVecLinear h a).mpr (ha h hh)
      rw [← heq] at haN
      exact hga ((mem_ker_gnsVecLinear g a).mp (Submodule.mem_inf.mp haN).1)
  have hne : F.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    exact one_ne_zero (hbot 1 (by simp))
  have hcard : (0 : ℝ) < F.card := by exact_mod_cast hne.card_pos
  let c : ℂ := ((F.card : ℝ)⁻¹ : ℝ)
  have hc : 0 < c := Complex.zero_lt_real.mpr (inv_pos.mpr hcard)
  let L : 𝒜 →ₗ[ℂ] ℂ := ∑ g ∈ F, c • g.toLinearMap
  have hL : ∀ a, L a = ∑ g ∈ F, c * g a := fun a => by
    simp [L, LinearMap.sum_apply]
  refine ⟨PositiveLinearMap.mk₀ L fun x hx => ?_, ?_, fun a ha => ?_⟩
  · rw [hL]
    exact Finset.sum_nonneg fun g _ => mul_nonneg hc.le (g.map_nonneg hx)
  · change L 1 = 1
    rw [hL]
    rw [Finset.sum_congr rfl fun g hg => by rw [hF1 g hg, mul_one], Finset.sum_const,
      nsmul_eq_mul]
    simp only [c]
    push_cast
    exact mul_inv_cancel₀ (by exact_mod_cast hcard.ne')
  · change L (star a * a) = 0 at ha
    rw [hL] at ha
    have hnn : ∀ g ∈ F, 0 ≤ c * g (star a * a) := fun g _ =>
      mul_nonneg hc.le (g.map_nonneg (star_mul_self_nonneg a))
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp ha
    refine hbot a fun g hg => ?_
    have := h0 g hg
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hc.ne'
    · exact h

end FaithfulState

theorem finDimModel.qaModel {𝒜 : Type u} [CStarAlgebra 𝒜] (h : finDimModel 𝒜) :
    qaModel 𝒜 := by
  obtain ⟨hnt, hfd⟩ := h
  let _ := CStarAlgebra.spectralOrder 𝒜
  let _ := CStarAlgebra.spectralOrderedRing 𝒜
  obtain ⟨g, hg1, hg⟩ := exists_faithful_state (𝒜 := 𝒜)
  have := finiteDimensional_gns g
  let π := g.gnsStarAlgHom
  have hπ : Function.Injective π := by
    refine (injective_iff_map_eq_zero π).mpr fun a ha => hg a ?_
    have h1 := gns_apply_gnsVec (f := g) a 1
    rw [ha, mul_one] at h1
    have h2 := norm_gnsVec_sq (f := g) a
    rw [← h1, zero_apply, norm_zero, Complex.ofReal_zero,
      zero_pow two_ne_zero] at h2
    exact h2.symm
  let n := Module.finrank ℂ g.GNS
  have hnt' : Nontrivial g.GNS := by
    by_contra hs
    rw [not_nontrivial_iff_subsingleton] at hs
    have h10 : π 1 = π 0 := ContinuousLinearMap.ext fun x => Subsingleton.elim _ _
    exact one_ne_zero (hπ h10)
  have hn : 0 < n := Module.finrank_pos
  let e := (stdOrthonormalBasis ℂ g.GNS).repr
  let ρ : 𝒜 →⋆ₐ[ℂ] Mat n :=
    (CStarMatrix.ofMatrixStarAlgEquiv (n := Fin n) (A := ℂ)).toStarAlgHom.comp
      ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)).symm.toStarAlgHom.comp
        (e.conjStarAlgEquiv.toStarAlgHom.comp π))
  have hρ : Function.Injective ρ := by
    intro a b hab
    apply hπ
    simpa [ρ] using hab
  exact qaModel_of_injective hn ρ hρ

end B0127
