module

public import B0204.Excess

@[expose] public section

noncomputable section

namespace B0204

open B0198.Arithmetic B0198.Twists NumberField

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
  (A : AbelianRealization F L)

theorem weilAdjoint_unique (hP : Polarisation A)
    {f f₁ f₂ : Module.End ℚ_[2] (Space (2 * A.dimension))} (h₁ : IsWeilAdjoint A f f₁)
    (h₂ : IsWeilAdjoint A f f₂) : f₁ = f₂ :=
  LinearMap.ext fun y => sub_eq_zero.mp (weil_eq_zero_right A hP fun x => by
    rw [map_sub, ← h₁, ← h₂, sub_self])

theorem weilAdjoint_symm (hP : Polarisation A)
    {f f' : Module.End ℚ_[2] (Space (2 * A.dimension))} (h : IsWeilAdjoint A f f') :
    IsWeilAdjoint A f' f := fun x y => by
  rw [weil_antisymm A hP, ← h, weil_antisymm A hP (f y), neg_neg]

theorem weilAdjoint_mul {f f' g g' : Module.End ℚ_[2] (Space (2 * A.dimension))}
    (hf : IsWeilAdjoint A f f') (hg : IsWeilAdjoint A g g') :
    IsWeilAdjoint A (f * g) (g' * f') := fun x y => by
  rw [mul_apply_eq_comp, hf, hg, mul_apply_eq_comp]

theorem weilAdjoint_sub {f f' g g' : Module.End ℚ_[2] (Space (2 * A.dimension))}
    (hf : IsWeilAdjoint A f f') (hg : IsWeilAdjoint A g g') :
    IsWeilAdjoint A (f - g) (f' - g') := fun x y => by
  simp only [LinearMap.sub_apply, map_sub, LinearMap.sub_apply, hf x y, hg x y]

theorem weilAdjoint_add {f f' g g' : Module.End ℚ_[2] (Space (2 * A.dimension))}
    (hf : IsWeilAdjoint A f f') (hg : IsWeilAdjoint A g g') :
    IsWeilAdjoint A (f + g) (f' + g') := fun x y => by
  simp only [LinearMap.add_apply, map_add, LinearMap.add_apply, hf x y, hg x y]

theorem weilAdjoint_smul (q : ℚ_[2]) {f f' : Module.End ℚ_[2] (Space (2 * A.dimension))}
    (hf : IsWeilAdjoint A f f') : IsWeilAdjoint A (q • f) (q • f') := fun x y => by
  simp only [LinearMap.smul_apply, map_smul, LinearMap.smul_apply, hf x y]

theorem weilAdjoint_zero : IsWeilAdjoint A 0 0 := fun x y => by simp

theorem exists_weilAdjoint (hP : Polarisation A)
    {f : Module.End ℚ_[2] (Space (2 * A.dimension))} (hf : f ∈ endSpan A) :
    ∃ f' ∈ endSpan A, IsWeilAdjoint A f f' := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨u, rfl⟩ := hf
    exact ⟨A.endAction (A.rosati u), endAction_mem A _, hP.2.2.2.2 u⟩
  | zero => exact ⟨0, zero_mem _, weilAdjoint_zero A⟩
  | add f g _ _ hf hg =>
    obtain ⟨f', hf'R, hf'⟩ := hf
    obtain ⟨g', hg'R, hg'⟩ := hg
    exact ⟨f' + g', add_mem hf'R hg'R, weilAdjoint_add A hf' hg'⟩
  | smul q f _ hf =>
    obtain ⟨f', hf'R, hf'⟩ := hf
    exact ⟨q • f', Submodule.smul_mem _ q hf'R, weilAdjoint_smul A q hf'⟩

theorem mem_endSpan_of_weilAdjoint (hP : Polarisation A)
    {f f' : Module.End ℚ_[2] (Space (2 * A.dimension))} (hf : f ∈ endSpan A)
    (h : IsWeilAdjoint A f f') : f' ∈ endSpan A := by
  obtain ⟨g, hg, hfg⟩ := exists_weilAdjoint A hP hf
  rw [weilAdjoint_unique A hP h hfg]
  exact hg

end B0204
