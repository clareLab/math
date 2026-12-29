module

public import B0183.Series.MatrixEvaluation
public import Mathlib.Algebra.Module.Lattice.Full
public import Mathlib.Data.Set.Finite.List

@[expose] public section

open B0176 B0176.Series

noncomputable section

namespace B0183.Series

open Matrix Submodule

universe u v w

variable {R : Type u} [CommRing R] [IsDomain R]
  {K : Type v} [Field K] [Algebra R K] [IsFractionRing R K] {X : Type w} [Finite X]
  {m : ℕ} (φ : Series R X →+* Mat K m m)
  (hφ : ∀ s, φ (C s) = algebraMap R K s • 1)
  (l : ℕ) (hl : ∀ f : Series R X, (∀ w : List X, w.length < l → f.coeff w = 0) → φ f = 0)

include hφ hl in
omit [IsDomain R] in
theorem exists_invariant_lattice :
    ∃ M : Submodule R (Fin m → K), M.IsFullLattice K ∧
      ∀ f : Series R X, ∀ z ∈ M, φ f *ᵥ z ∈ M := by
  classical
  let W := {w : List X // w.length < l}
  have : Finite W := (List.finite_length_lt (α := X) l).to_subtype
  let _ := Fintype.ofFinite W
  let δ : W → Series R X := fun w => ⟨fun v => if w.val = v then 1 else 0⟩
  let e := Pi.basisFun K (Fin m)
  let a := fun p : W × Fin m => φ (δ p.1) *ᵥ e p.2
  let M := span R (Set.range a)
  have he : ∀ f : Series R X, ∀ j, φ f *ᵥ e j ∈ M := by
    intro f j
    have h : φ f = φ (∑ w : W, C (f.coeff w.val) * δ w) := by
      rw [← sub_eq_zero, ← map_sub]
      refine hl _ fun w hw => ?_
      rw [coeff_sub, coeff_sum, Finset.sum_eq_single_of_mem (⟨w, hw⟩ : W) (Finset.mem_univ _)]
      · simp [coeff_C_mul, δ]
      · intro t _ ht
        have hn : t.val ≠ w := fun h => ht (Subtype.ext h)
        simp [coeff_C_mul, δ, hn]
    rw [h, map_sum, Matrix.sum_mulVec]
    refine Submodule.sum_mem _ fun w _ => ?_
    rw [map_mul, hφ, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec,
      algebraMap_smul]
    exact M.smul_mem _ (subset_span (Set.mem_range_self (f := a) (w, j)))
  have hb : ∀ j, e j ∈ M := by
    intro j
    simpa using he 1 j
  have hM : IsLattice K M := IsLattice.of_fg K (fg_span (Set.finite_range a))
  have hi : IsFullLattice K M := by
    refine ⟨?_⟩
    exact top_unique (e.span_eq.symm.le.trans (span_mono (Set.range_subset_iff.mpr hb)))
  refine ⟨M, hi, fun f z hz => ?_⟩
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨w, j⟩, rfl⟩ := hx
    change φ f *ᵥ (φ (δ w) *ᵥ e j) ∈ M
    rw [Matrix.mulVec_mulVec, ← map_mul]
    exact he _ _
  | zero => rw [Matrix.mulVec_zero]; exact M.zero_mem
  | add x y _ _ hx hy => rw [Matrix.mulVec_add]; exact M.add_mem hx hy
  | smul r x _ hx =>
    rw [← algebraMap_smul K r x, Matrix.mulVec_smul, algebraMap_smul]
    exact M.smul_mem r hx

end B0183.Series
