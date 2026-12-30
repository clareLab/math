module

public import B0192.CrossedProduct.CosetNorm
public import B0192.CrossedProduct.RegularElement

public section

namespace B0192

open MonoidAlgebra

variable {G H R ι : Type*} [Group G] [Group H] [Ring R]

omit [Group G] in
theorem support_sum_single {s : Finset ι} (a : ι → R) {g : ι → G} (hg : Set.InjOn g s)
    (ha : ∀ i ∈ s, a i ≠ 0) [DecidableEq G] :
    (∑ i ∈ s, single (g i) (a i)).coeff.support = s.image g := by
  classical
  ext x
  rw [Finsupp.mem_support_iff, coeff_sum, Finsupp.finsetSum_apply]
  constructor
  · intro hn
    by_contra hx
    apply hn
    refine Finset.sum_eq_zero fun i hi => ?_
    exact Finsupp.single_eq_of_ne' fun he => hx (Finset.mem_image.mpr ⟨i, hi, he⟩)
  · intro hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.sum_eq_single_of_mem i hi]
    · simpa only [coeff_single, Finsupp.single_eq_same] using ha i hi
    · intro j hj hji
      exact Finsupp.single_eq_of_ne' fun he => hji (hg hj hi he)

variable [NoZeroDivisors R]

theorem injective_coset_boundary (π : G →* H) (hh : IsLocallyIndicable H)
    (C : Subgroup G) [Finite C] {s : Finset ι} (hs : s.Nonempty)
    (g : ι → G) (hg : Set.InjOn (π ∘ g) s) (a : ι → R) (ha : ∀ i ∈ s, a i ≠ 0) :
    Function.Injective fun z : (G ⧸ C) →₀ R =>
      ofCoeff (cosetNorm C z) * ∑ i ∈ s, single (g i) (a i) := by
  classical
  let β := ∑ i ∈ s, single (g i) (a i)
  have he : β.coeff.support = s.image g :=
    support_sum_single a (fun _ hx _ hy h => hg hx hy (congrArg π h)) ha
  have hn : β ≠ 0 := by
    intro h
    have hu := hs.image g
    rw [← he, h, coeff_zero, Finsupp.support_zero] at hu
    exact Finset.not_nonempty_empty hu
  have hi : Set.InjOn π β.coeff.support := by
    rw [he, Finset.coe_image]
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ h
    exact congrArg g (hg hi hj h)
  intro x y h
  have hx := ofCoeff_injective (injective_mul_of_injOn_support π hh hn hi h)
  ext z
  obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective z
  simpa only [cosetNorm_apply] using DFunLike.congr_fun hx w

end B0192
