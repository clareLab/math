module

public import B0189.Incidence.Length
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace B0189.Length

open CategoryTheory CategoryTheory.Limits

variable {C : Type} [SmallCategory C] [Abelian C] {X Y Z : C} (l : Length C)

theorem val_cokernel (f : X ⟶ Y) [Mono f] : l.val Y = l.val X + l.val (cokernel f) := by
  let S := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
  have he : S.Exact := S.exact_of_g_is_cokernel (cokernelIsCokernel f)
  exact l.add S {
    exact := he
    mono_f := inferInstanceAs (Mono f)
    epi_g := inferInstanceAs (Epi (cokernel.π f)) }

theorem val_kernel (f : X ⟶ Y) [Epi f] : l.val X = l.val (kernel f) + l.val Y := by
  let S := ShortComplex.mk (kernel.ι f) f (kernel.condition f)
  have he : S.Exact := S.exact_of_f_is_kernel (kernelIsKernel f)
  exact l.add S {
    exact := he
    mono_f := inferInstanceAs (Mono (kernel.ι f))
    epi_g := inferInstanceAs (Epi f) }

theorem le_of_mono (f : X ⟶ Y) [Mono f] : l.val X ≤ l.val Y :=
  (le_add_of_nonneg_right (l.nonneg _)).trans_eq (l.val_cokernel f).symm

theorem le_of_epi (f : X ⟶ Y) [Epi f] : l.val Y ≤ l.val X :=
  (le_add_of_nonneg_left (l.nonneg _)).trans_eq (l.val_kernel f).symm

theorem image_le_source (f : X ⟶ Y) : l.val (image f) ≤ l.val X :=
  l.le_of_epi (factorThruImage f)

theorem image_le_target (f : X ⟶ Y) : l.val (image f) ≤ l.val Y :=
  l.le_of_mono (image.ι f)

theorem image_comp_le (f : X ⟶ Y) (g : Y ⟶ Z) : l.val (image (f ≫ g)) ≤ l.val Y := by
  have := mono_of_mono_fac (image.preComp_ι f g)
  exact (l.le_of_mono (image.preComp f g)).trans (l.image_le_source g)

theorem iso_of_mono (f : X ⟶ Y) [Mono f] (he : l.val Y ≤ l.val X) : IsIso f := by
  have hh := l.val_cokernel f
  have hz : IsZero (cokernel f) := (l.faithful _).mp (by linarith [l.nonneg (cokernel f)])
  have : Epi f := by
    constructor
    intro W a b h
    have hc : f ≫ (a - b) = 0 := by rw [Preadditive.comp_sub, h, sub_self]
    have hd := cokernel.π_desc f (a - b) hc
    rw [hz.eq_of_tgt (cokernel.π f) 0, zero_comp] at hd
    exact sub_eq_zero.mp hd.symm
  exact isIso_of_mono_of_epi f

theorem iso_of_epi (f : X ⟶ Y) [Epi f] (he : l.val X ≤ l.val Y) : IsIso f := by
  have hh := l.val_kernel f
  have hz : IsZero (kernel f) := (l.faithful _).mp (by linarith [l.nonneg (kernel f)])
  have : Mono f := by
    constructor
    intro W a b h
    have hc : (a - b) ≫ f = 0 := by rw [Preadditive.sub_comp, h, sub_self]
    have hd := kernel.lift_ι f (a - b) hc
    rw [hz.eq_of_src (kernel.ι f) 0, comp_zero] at hd
    exact sub_eq_zero.mp hd.symm
  exact isIso_of_mono_of_epi f

end B0189.Length
