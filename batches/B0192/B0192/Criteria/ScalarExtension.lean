module

public import B0192.Propositions
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section

namespace B0192

universe u

variable {R S T D E I J : Type u} [Ring R] [Ring S] [Ring T] [DivisionRing D] [DivisionRing E]

noncomputable def freeInclusion (φ : R →+* S) : (I →₀ R) →ₛₗ[φ] (I →₀ S) where
  toFun x := x.mapRange φ (map_zero φ)
  map_add' x y := by rw [Finsupp.mapRange_add (map_add φ)]
  map_smul' a x := by
    ext i
    simp [smul_eq_mul]

theorem freeInclusion_single (φ : R →+* S) (i : I) (r : R) :
    freeInclusion φ (Finsupp.single i r) = Finsupp.single i (φ r) := by
  change (Finsupp.single i r).mapRange φ (map_zero φ) = _
  rw [Finsupp.mapRange_single]

theorem freeInclusion_comp (φ : R →+* S) (ψ : S →+* T) (x : I →₀ R) :
    freeInclusion ψ (freeInclusion φ x) = freeInclusion (ψ.comp φ) x := by
  ext i
  rfl

theorem freeScalarExtension_single (φ : R →+* S) (g : (I →₀ R) →ₗ[R] (J →₀ R)) (i : I)
    (s : S) : freeScalarExtension φ g (Finsupp.single i s) =
      s • freeInclusion φ (g (Finsupp.single i 1)) := by
  change Finsupp.linearCombination S (fun j => freeInclusion φ (g (Finsupp.single j 1)))
    (Finsupp.single i s) = _
  rw [Finsupp.linearCombination_single]

theorem freeScalarExtension_apply (φ : R →+* S) (g : (I →₀ R) →ₗ[R] (J →₀ R)) (x : I →₀ R) :
    freeScalarExtension φ g (freeInclusion φ x) = freeInclusion φ (g x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add g, map_add]
  | single i r =>
    have he : g (Finsupp.single i r) = r • g (Finsupp.single i 1) := by
      rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [freeInclusion_single, freeScalarExtension_single, he, map_smulₛₗ]

theorem freeScalarExtension_comp (φ : R →+* S) (ψ : S →+* T)
    (g : (I →₀ R) →ₗ[R] (J →₀ R)) :
    freeScalarExtension ψ (freeScalarExtension φ g) = freeScalarExtension (ψ.comp φ) g := by
  apply LinearMap.ext
  intro x
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single i t =>
    rw [freeScalarExtension_single, freeScalarExtension_single, one_smul,
      freeInclusion_comp, freeScalarExtension_single]

theorem span_ker_le_freeScalarExtension (φ : R →+* S) (g : (I →₀ R) →ₗ[R] (J →₀ R)) :
    Submodule.span S (freeInclusion φ '' (g.ker : Set _)) ≤ (freeScalarExtension φ g).ker := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x, hx, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, freeScalarExtension_apply,
    LinearMap.mem_ker.mp hx, map_zero]

theorem freeScalarExtension_range (φ : R →+* S) (g : (I →₀ R) →ₗ[R] (J →₀ R)) :
    (freeScalarExtension φ g).range = Submodule.span S (freeInclusion φ '' (g.range : Set _)) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    induction x using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact zero_mem _
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | single i s =>
      rw [freeScalarExtension_single]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨_, rfl⟩, rfl⟩)
  apply Submodule.span_le.mpr
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  exact ⟨_, freeScalarExtension_apply φ g x⟩

theorem freeInclusion_mem_span_iff (ψ : D →+* E) (V : Set (I →₀ D)) (x : I →₀ D) :
    freeInclusion ψ x ∈ Submodule.span E (freeInclusion ψ '' V) ↔ x ∈ Submodule.span D V := by
  constructor
  · intro hx
    by_contra hn
    obtain ⟨l, hl, he⟩ := LinearMap.exists_extend_of_notMem
      (0 : Submodule.span D V →ₗ[D] D) hn 1
    let m := Finsupp.linearCombination E fun i => ψ (l (Finsupp.single i 1))
    have hm (y) : m (freeInclusion ψ y) = ψ (l y) := by
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => rw [map_add, map_add, ha, hb, map_add l, map_add]
      | single i r =>
        have h : l (Finsupp.single i r) = r * l (Finsupp.single i 1) := by
          rw [← smul_eq_mul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [freeInclusion_single, Finsupp.linearCombination_single, smul_eq_mul, h, map_mul]
    have hv : Submodule.span E (freeInclusion ψ '' V) ≤ m.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨y, hy, rfl⟩
      have hy' : l y = 0 := LinearMap.congr_fun hl ⟨y, Submodule.subset_span hy⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, hm, hy', map_zero]
    have hh := LinearMap.mem_ker.mp (hv hx)
    rw [hm, he, map_one] at hh
    exact one_ne_zero hh
  intro hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul a y _ hy => rw [map_smulₛₗ]; exact Submodule.smul_mem _ _ hy

theorem HasRightFlatDimensionLEOne.of_comp (φ : R →+* D) (ψ : D →+* E)
    (h : HasRightFlatDimensionLEOne (ψ.comp φ)) : HasRightFlatDimensionLEOne φ := by
  intro I J L g f hg
  refine le_antisymm ?_ (span_ker_le_freeScalarExtension φ g)
  intro x hx
  apply (freeInclusion_mem_span_iff ψ (freeInclusion φ '' (g.ker : Set _)) x).mp
  simp only [Set.image_image, freeInclusion_comp]
  rw [← show (freeScalarExtension (ψ.comp φ) g).ker = Submodule.span E
    (freeInclusion (ψ.comp φ) '' (g.ker : Set _)) from h I J L g f hg,
    ← freeScalarExtension_comp, LinearMap.mem_ker, freeScalarExtension_apply,
    LinearMap.mem_ker.mp hx, map_zero]

end B0192
