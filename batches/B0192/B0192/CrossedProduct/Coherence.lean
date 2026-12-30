module

public import B0192.Propositions
public import Mathlib.Algebra.MonoidAlgebra.Opposite
public import Mathlib.RingTheory.FiniteType

public section

namespace B0192

open MonoidAlgebra

theorem isLeftCoherent_of_isNoetherianRing (R : Type*) [Ring R] [IsNoetherianRing R] :
    IsLeftCoherent R := by
  intro I h
  have : Module.Finite R I := Module.Finite.of_fg h
  exact Module.finitePresentation_of_finite _ _

variable {G H : Type*} [Group G] [Group H]

theorem isNoetherianRing_of_finite_cosets (k : Type*) [CommRing k]
    (f : H →* G) [IsNoetherianRing (MonoidAlgebra k H)]
    (s : Finset G) (hs : ∀ x : G, ∃ t ∈ s, ∃ h : H, f h * t = x) :
    IsNoetherianRing (MonoidAlgebra k G) := by
  classical
  let R := MonoidAlgebra k H
  let S := MonoidAlgebra k G
  let φ := MonoidAlgebra.mapDomainRingHom k f
  let _ : Module R S := Module.compHom S φ
  have : IsScalarTower R S S := ⟨fun a b c => mul_assoc (φ a) b c⟩
  let U := s.image (fun g => single g (1 : k))
  have hf : Module.Finite R S := by
    refine ⟨U, eq_top_iff.mpr fun x hx => ?_⟩
    clear hx
    change x ∈ Submodule.span R (U : Set S)
    induction x using MonoidAlgebra.induction_linear with
    | zero => exact zero_mem _
    | add _ _ h h' => exact add_mem h h'
    | single g a =>
      obtain ⟨t, ht, h, rfl⟩ := hs g
      have hh : single t (1 : k) ∈ Submodule.span R (U : Set S) :=
        Submodule.subset_span (Finset.mem_image_of_mem _ ht)
      have he := Submodule.smul_mem _ (single h a : R) hh
      change φ (single h a) * single t 1 ∈ Submodule.span R (U : Set S) at he
      have hh' : φ (single h a) * single t 1 = single (f h * t) a := by
        change mapDomain f (single h a) * (single t 1 : MonoidAlgebra k G) = _
        rw [mapDomain_single, single_mul_single, mul_one]
      rw [hh'] at he
      exact he
  exact IsNoetherianRing.of_finite R S

theorem isCoherent_of_finite_cosets (k : Type*) [CommRing k] (f : H →* G)
    [IsNoetherianRing (MonoidAlgebra k H)] [IsNoetherianRing (MonoidAlgebra kᵐᵒᵖ H)]
    (s : Finset G) (hs : ∀ x : G, ∃ t ∈ s, ∃ h : H, f h * t = x) :
    IsCoherent (MonoidAlgebra k G) := by
  classical
  have := isNoetherianRing_of_finite_cosets k f s hs
  refine ⟨isLeftCoherent_of_isNoetherianRing _, ?_⟩
  let e : G →* Gᵐᵒᵖ :=
    { toFun := fun g => MulOpposite.op g⁻¹
      map_one' := by simp
      map_mul' := fun x y => by simp }
  have ho : IsNoetherianRing (MonoidAlgebra kᵐᵒᵖ Gᵐᵒᵖ) := by
    apply isNoetherianRing_of_finite_cosets _ (e.comp f) (s.image e)
    intro x
    obtain ⟨t, ht, h, hh⟩ := hs x.unop⁻¹
    refine ⟨e t, Finset.mem_image_of_mem _ ht, h, ?_⟩
    rw [MonoidHom.comp_apply, ← map_mul, hh]
    simp [e]
  have : IsNoetherianRing (MonoidAlgebra k G)ᵐᵒᵖ :=
    isNoetherianRing_of_ringEquiv _ MonoidAlgebra.opRingEquiv.symm
  exact isLeftCoherent_of_isNoetherianRing _

universe v

theorem isCoherent_groupAlgebra_of_finite_cosets (k : Type v) [Field k]
    {A : Type*} [CommGroup A] [IsMulFG A] (f : A →* G)
    (s : Finset G) (hs : ∀ x : G, ∃ t ∈ s, ∃ a : A, f a * t = x) :
    IsCoherent (MonoidAlgebra k G) := by
  have hn (F : Type v) [Field F] : IsNoetherianRing (MonoidAlgebra F A) := by
    have : Algebra.FiniteType F (MonoidAlgebra F A) :=
      MonoidAlgebra.finiteType_iff_group_fg.mpr inferInstance
    exact Algebra.FiniteType.isNoetherianRing F _
  have := hn k
  have := hn kᵐᵒᵖ
  exact isCoherent_of_finite_cosets k f s hs

theorem isCoherent_groupAlgebra_of_finite (k : Type*) [Field k] [Finite G] :
    IsCoherent (MonoidAlgebra k G) := by
  let _ := Fintype.ofFinite G
  exact isCoherent_groupAlgebra_of_finite_cosets k (1 : Unit →* G) Finset.univ
    fun x => ⟨x, Finset.mem_univ _, (), one_mul _⟩

end B0192
