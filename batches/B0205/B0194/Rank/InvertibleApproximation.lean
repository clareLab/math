module

public import B0194.Rank.UnitaryModels
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public noncomputable section

namespace B0194

open Filter Topology Matrix

variable {k G I : Type*} [Field k] [Group G] {n : ℕ}

theorem exists_isUnit_rank_sub_le (A B : Mat k n n) :
    ∃ U : Mat k n n, IsUnit U ∧ (U - A).rank ≤ (1 - B * A).rank := by
  let T := (1 - B * A).toLin'
  let W := LinearMap.ker T
  let f := A.toLin'.domRestrict W
  have he (x : W) : B *ᵥ (f x) = x.val := by
    have hz : (1 - B * A) *ᵥ x.val = 0 := x.property
    rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, sub_eq_zero] at hz
    exact hz.symm
  have hi : Function.Injective f := by
    intro x y h
    exact Subtype.ext ((he x).symm.trans ((congrArg (B *ᵥ ·) h).trans (he y)))
  let e := LinearEquiv.ofInjective f hi
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq e
  let U := LinearMap.toMatrix' g.toLinearMap
  have hu : U.toLin' = g.toLinearMap := Matrix.toLin'_toMatrix' _
  refine ⟨U, ?_, ?_⟩
  · rw [← Matrix.isUnit_toLin'_iff, hu]
    exact ⟨⟨g.toLinearMap, g.symm.toLinearMap, LinearMap.ext fun _ => g.apply_symm_apply _,
      LinearMap.ext fun _ => g.symm_apply_apply _⟩, rfl⟩
  · have hl : W ≤ LinearMap.ker (U - A).toLin' := by
      intro x hx
      rw [LinearMap.mem_ker, map_sub, hu, LinearMap.sub_apply, sub_eq_zero]
      exact (hg ⟨x, hx⟩).symm
    rw [Matrix.rank, Matrix.rank, ← toLin'_apply', ← toLin'_apply']
    have h₁ := (U - A).toLin'.finrank_range_add_finrank_ker
    have h₂ := T.finrank_range_add_finrank_ker
    change Module.finrank k _ ≤ Module.finrank k (LinearMap.range T)
    unfold W at hl
    exact Nat.le_of_add_le_add_right ((Nat.add_le_add_left (Submodule.finrank_mono hl) _).trans
      (h₁.trans h₂.symm).le)

variable {ω : Ultrafilter I} {d : I → ℕ} {σ ρ : ∀ i, G → Mat k (d i) (d i)}

theorem IsMatrixModel.exists_invertible (h : IsMatrixModel ω d σ) :
    ∃ ρ : ∀ i, G → Mat k (d i) (d i), (∀ i g, IsUnit (ρ i g)) ∧ (∀ i, ρ i 1 = 1) ∧
      ∀ g, Tendsto (fun i => ((ρ i g - σ i g).rank : ℝ) / d i) ω (𝓝 0) := by
  choose ρ hu hr using fun i g => exists_isUnit_rank_sub_le (σ i g) (σ i g⁻¹)
  refine ⟨ρ, hu, ?_, fun g => ?_⟩
  · intro i
    have hh := hr i 1
    rw [inv_one, h.2.1, one_mul, sub_self, rank_zero] at hh
    have hz := Nat.eq_zero_of_le_zero hh
    rw [Matrix.rank, ← toLin'_apply', Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at hz
    exact sub_eq_zero.mp (Matrix.toLin'.injective (hz.trans (map_zero _).symm))
  · have hh := h.2.2 g⁻¹ g
    simp only [inv_mul_cancel, h.2.1] at hh
    exact squeeze_zero (fun _ => by positivity) (fun i =>
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (hr i g)) (by positivity)) hh

end B0194
