module

public import B0198.Arithmetic.LogDilation

public section

namespace B0198.Arithmetic

open NumberField mixedEmbedding Units.dirichletUnitTheorem Bornology
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]
variable (I : IntegralIdeal K) (d : InfinitePlace K → ℝ) (hd : ∀ w, 0 < d w)

theorem idealCoset_bijective (b : 𝓞 K) :
    Set.BijOn (fun x : 𝓞 K => placeDilation d hd (mixedEmbedding K (x - b).val))
      {x | x - b ∈ I.val} (dilatedLattice I d hd) := by
  refine ⟨fun x hx => (mem_dilatedLattice I d hd _).mpr ⟨x - b, hx, rfl⟩, ?_, ?_⟩
  · intro x _ y _ h
    exact sub_left_inj.mp (RingOfIntegers.coe_injective
      ((mixedEmbedding K).injective ((placeDilation d hd).injective h)))
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := (mem_dilatedLattice I d hd y).mp hy
    refine ⟨x + b, ?_, ?_⟩
    · exact show x + b - b ∈ I.val by simpa
    · simp

theorem affineIdealSum {F : Type*} [NormedAddCommGroup F] (b : 𝓞 K) (f : mixedSpace K → F) :
    latticeSum (dilatedLattice I d hd) f (placeDilation d hd (mixedEmbedding K b.val)) =
    ∑ᶠ x ∈ {x : 𝓞 K | x - b ∈ I.val}, f (placeDilation d hd (mixedEmbedding K x.val)) := by
  let L := dilatedLattice I d hd
  let a := placeDilation d hd (mixedEmbedding K b.val)
  have he : latticeSum L f a = ∑ᶠ y ∈ (L : Set (mixedSpace K)), f (a + y) :=
    finsum_set_coe_eq_finsum_mem (f := fun y => f (a + y)) (L : Set (mixedSpace K))
  rw [he]
  symm
  apply finsum_mem_eq_of_bijOn _ (idealCoset_bijective I d hd b)
  intro x _
  apply congrArg f
  change _ = _ + placeDilation d hd (mixedEmbedding K (x.val - b.val))
  rw [map_sub, map_sub, add_sub_cancel]

theorem finite_dilated_support {F : Type*} [Zero F] {f : mixedSpace K → F}
    (hf : IsBounded (Function.support f)) :
    (Function.support (fun x : 𝓞 K => f (placeDilation d hd (mixedEmbedding K x.val)))).Finite := by
  let L := dilatedLattice (1 : IntegralIdeal K) d hd
  let g (x : 𝓞 K) : L := ⟨placeDilation d hd (mixedEmbedding K x.val),
    (mem_dilatedLattice _ _ _ _).mpr ⟨x, by simp, rfl⟩⟩
  have hi : Function.Injective g := fun x y h => RingOfIntegers.coe_injective
    ((mixedEmbedding K).injective ((placeDilation d hd).injective (congrArg Subtype.val h)))
  refine Set.Finite.of_finite_image (f := g) ((latticePoints_finite L 0 hf).subset ?_) hi.injOn
  rintro _ ⟨x, hx, rfl⟩
  change 0 + (g x).val ∈ Function.support f
  rw [zero_add]
  exact hx

end B0198.Arithmetic
