module

public import B0060.Basic.TensorGNS

@[expose] public section

namespace B0060

open scoped TensorProduct InnerProductSpace ComplexOrder
open UniformSpace

universe u v

variable {ℬ : Type u} {𝒟 : Type v} [CStarAlgebra ℬ] [CStarAlgebra 𝒟] [PartialOrder ℬ]
  [StarOrderedRing ℬ] [PartialOrder 𝒟] [StarOrderedRing 𝒟]

variable (f : ℬ →ₚ[ℂ] ℂ) (g : 𝒟 →ₚ[ℂ] ℂ)

noncomputable def copiesSpan : Submodule ℂ (TensH f g →L[ℂ] TensH f g) :=
  Submodule.span ℂ (Set.range fun p : ℬ × 𝒟 => leftCopy f g p.1 * rightCopy f g p.2)

variable {f g}

theorem prod_mem_copiesSpan (b : ℬ) (d : 𝒟) :
    leftCopy f g b * rightCopy f g d ∈ copiesSpan f g :=
  Submodule.subset_span ⟨(b, d), rfl⟩

theorem prod_mul_prod (b b' : ℬ) (d d' : 𝒟) :
    leftCopy f g b * rightCopy f g d * (leftCopy f g b' * rightCopy f g d') =
      leftCopy f g (b * b') * rightCopy f g (d * d') := by
  have hc : rightCopy f g d * leftCopy f g b' = leftCopy f g b' * rightCopy f g d :=
    (leftCopy_commute b' d).eq.symm
  calc leftCopy f g b * rightCopy f g d * (leftCopy f g b' * rightCopy f g d') =
        leftCopy f g b * (rightCopy f g d * leftCopy f g b') * rightCopy f g d' := by
        simp only [mul_assoc]
    _ = leftCopy f g b * (leftCopy f g b' * rightCopy f g d) * rightCopy f g d' := by rw [hc]
    _ = leftCopy f g (b * b') * rightCopy f g (d * d') := by simp only [map_mul, mul_assoc]

theorem mul_mem_copiesSpan {X Y : TensH f g →L[ℂ] TensH f g} (hX : X ∈ copiesSpan f g)
    (hY : Y ∈ copiesSpan f g) : X * Y ∈ copiesSpan f g := by
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨b, d⟩, rfl⟩ := hx
    induction hY using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨b', d'⟩, rfl⟩ := hy
      rw [prod_mul_prod]
      exact prod_mem_copiesSpan _ _
    | zero =>
      rw [mul_zero]
      exact zero_mem _
    | add y z _ _ hy hz =>
      rw [mul_add]
      exact add_mem hy hz
    | smul c y _ hy =>
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ c hy
  | zero =>
    rw [zero_mul]
    exact zero_mem _
  | add x z _ _ hx hz =>
    rw [add_mul]
    exact add_mem hx hz
  | smul c x _ hx =>
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ c hx

theorem star_mem_copiesSpan {X : TensH f g →L[ℂ] TensH f g} (hX : X ∈ copiesSpan f g) :
    star X ∈ copiesSpan f g := by
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨b, d⟩, rfl⟩ := hx
    rw [star_mul, ← map_star, ← map_star, ← (leftCopy_commute (star b) (star d)).eq]
    exact prod_mem_copiesSpan _ _
  | zero =>
    rw [star_zero]
    exact zero_mem _
  | add x z _ _ hx hz =>
    rw [star_add]
    exact add_mem hx hz
  | smul c x _ hx =>
    rw [star_smul]
    exact Submodule.smul_mem _ _ hx

theorem one_mem_copiesSpan : (1 : TensH f g →L[ℂ] TensH f g) ∈ copiesSpan f g := by
  have h : (1 : TensH f g →L[ℂ] TensH f g) = leftCopy f g 1 * rightCopy f g 1 := by
    rw [map_one, map_one, mul_one]
  rw [h]
  exact prod_mem_copiesSpan 1 1

variable (f g)

noncomputable def copiesSub : StarSubalgebra ℂ (TensH f g →L[ℂ] TensH f g) where
  carrier := copiesSpan f g
  mul_mem' := mul_mem_copiesSpan
  one_mem' := one_mem_copiesSpan
  add_mem' := add_mem
  zero_mem' := zero_mem _
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r one_mem_copiesSpan
  star_mem' := star_mem_copiesSpan

noncomputable def copiesAlg : StarSubalgebra ℂ (TensH f g →L[ℂ] TensH f g) :=
  (copiesSub f g).topologicalClosure

instance : IsClosed (copiesAlg f g : Set (TensH f g →L[ℂ] TensH f g)) :=
  StarSubalgebra.isClosed_topologicalClosure _

noncomputable instance : CStarAlgebra (copiesAlg f g) :=
  StarSubalgebra.cstarAlgebra (copiesAlg f g)

variable {f g}

theorem copiesSpan_le_copiesAlg {X : TensH f g →L[ℂ] TensH f g} (hX : X ∈ copiesSpan f g) :
    X ∈ copiesAlg f g :=
  (copiesSub f g).le_topologicalClosure hX

theorem leftCopy_mem (b : ℬ) : leftCopy f g b ∈ copiesAlg f g := by
  have h : leftCopy f g b = leftCopy f g b * rightCopy f g 1 := by rw [map_one, mul_one]
  rw [h]
  exact copiesSpan_le_copiesAlg (prod_mem_copiesSpan b 1)

theorem rightCopy_mem (d : 𝒟) : rightCopy f g d ∈ copiesAlg f g := by
  have h : rightCopy f g d = leftCopy f g 1 * rightCopy f g d := by rw [map_one, one_mul]
  rw [h]
  exact copiesSpan_le_copiesAlg (prod_mem_copiesSpan 1 d)

variable (f g)

noncomputable def leftHom : ℬ →⋆ₐ[ℂ] copiesAlg f g :=
  (leftCopy f g).codRestrict (copiesAlg f g) leftCopy_mem

noncomputable def rightHom : 𝒟 →⋆ₐ[ℂ] copiesAlg f g :=
  (rightCopy f g).codRestrict (copiesAlg f g) rightCopy_mem

variable {f g}

theorem leftHom_commute (b : ℬ) (d : 𝒟) : Commute (leftHom f g b) (rightHom f g d) :=
  Subtype.ext (leftCopy_commute b d)

theorem rightHom_ne_zero (hf : f 1 = 1) (d : 𝒟) (hd : g (star d * d) ≠ 0) :
    rightHom f g d ≠ 0 := fun h =>
  rightCopy_ne_zero hf d hd (congrArg Subtype.val h)

theorem copiesAlg_nontrivial (hf : f 1 = 1) (hg : g 1 = 1) : Nontrivial (copiesAlg f g) := by
  refine ⟨⟨1, 0, fun h => ?_⟩⟩
  have h1 : (1 : TensH f g →L[ℂ] TensH f g) = 0 := congrArg Subtype.val h
  have h2 := congrArg (fun T => ‖T (cyclicVec f g)‖) h1
  simp [norm_cyclicVec hf hg] at h2

end B0060
