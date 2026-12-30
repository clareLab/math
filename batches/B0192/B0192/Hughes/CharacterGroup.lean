module

public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.Group.TypeTags.Hom
public import Mathlib.Order.Filter.Finite
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain

@[expose] public section

namespace B0192

open Filter

theorem isMulFG_of_injective_commGroup {A B : Type*} [CommGroup A] [CommGroup B]
    [IsMulFG B] (f : A →* B) (hf : Function.Injective f) : IsMulFG A := by
  let : Module.Finite ℤ (Additive B) := Module.Finite.iff_addGroup_fg.mpr inferInstance
  apply isAddFG_additive_iff.mp
  apply Module.Finite.iff_addGroup_fg.mp
  exact Module.Finite.of_injective (MonoidHom.toAdditive f).toIntLinearMap
    (fun _ _ h => congrArg Additive.ofMul (hf (congrArg Additive.toMul h)))

variable {H I : Type*} [Group H]

theorem isMulFG_characterGroup [IsMulFG H] (A : Subgroup (H →* Multiplicative ℤ)) :
    IsMulFG A := by
  obtain ⟨s, hs⟩ := Group.exists_of_isMulFG H
  have : IsAddFG ℤ := Module.Finite.iff_addGroup_fg.mp inferInstance
  let f : A →* (s → Multiplicative ℤ) :=
    MonoidHom.mk' (fun a x => a.val x.val) (fun _ _ => rfl)
  apply isMulFG_of_injective_commGroup f
  intro a b hab
  exact Subtype.ext (MonoidHom.eq_of_eqOn_dense hs (fun x hx =>
    congrFun hab (⟨x, hx⟩ : s)))

def eventualKernel (l : Filter I) (χ : I → H →* Multiplicative ℤ) : Subgroup H where
  carrier := {x | ∀ᶠ i in l, χ i x = 1}
  one_mem' := Eventually.of_forall fun _ => map_one _
  mul_mem' := by
    intro x y hx hy
    exact (Eventually.and hx hy).mono fun i hi => by rw [map_mul, hi.1, hi.2, one_mul]
  inv_mem' := by
    intro x hx
    exact Eventually.mono hx fun i hi => by rw [map_inv, hi, inv_one]

theorem eventually_kernel_le [IsMulFG H] (l : Filter I) (χ : I → H →* Multiplicative ℤ) :
    ∀ᶠ i in l, eventualKernel l χ ≤ (χ i).ker := by
  let f : H →* (I → Multiplicative ℤ) :=
    MonoidHom.mk' (fun x i => χ i x) (fun x y => funext fun i => map_mul _ _ _)
  let A := (eventualKernel l χ).map f.rangeRestrict
  have : IsMulFG A := isMulFG_of_injective_commGroup A.subtype A.subtype_injective
  obtain ⟨s, hs⟩ := Subgroup.exists_of_isMulFG A
  let p (i : I) : f.range →* Multiplicative ℤ :=
    MonoidHom.mk' (fun x => x.val i) (fun _ _ => rfl)
  have he : ∀ᶠ i in l, ∀ x : s, p i x.val = 1 := by
    refine eventually_all.mpr fun x => ?_
    have hx : x.val ∈ A := hs ▸ Subgroup.subset_closure x.property
    obtain ⟨y, hy, hxy⟩ := hx
    rw [← hxy]
    exact hy
  filter_upwards [he] with i hi
  have h : A ≤ (p i).ker := hs ▸ (Subgroup.closure_le _).mpr fun x hx => hi ⟨x, hx⟩
  exact fun x hx => h (show f.rangeRestrict x ∈ A from ⟨x, hx, rfl⟩)

theorem exists_finite_kernel_intersection [IsMulFG H] (l : Filter I)
    (χ : I → H →* Multiplicative ℤ) :
    ∃ s : Finset (H →* Multiplicative ℤ), ∀ x : H,
      x ∈ eventualKernel l χ ↔ ∀ a ∈ s, a x = 1 := by
  let A : Subgroup (H →* Multiplicative ℤ) :=
    { carrier := {a | eventualKernel l χ ≤ a.ker}
      one_mem' := fun _ _ => rfl
      mul_mem' := fun {a b} ha hb x hx => by
        change a x * b x = 1
        rw [show a x = 1 from ha hx, show b x = 1 from hb hx, one_mul]
      inv_mem' := fun {a} ha x hx => by
        change (a x)⁻¹ = 1
        rw [show a x = 1 from ha hx, inv_one] }
  have := isMulFG_characterGroup A
  obtain ⟨s, hs⟩ := Subgroup.exists_of_isMulFG A
  refine ⟨s, fun x => ⟨fun hx a ha => ?_, fun h => ?_⟩⟩
  · have ha' : a ∈ A := hs ▸ Subgroup.subset_closure ha
    exact (show eventualKernel l χ ≤ a.ker from ha') hx
  · let ev : (H →* Multiplicative ℤ) →* Multiplicative ℤ :=
      MonoidHom.mk' (fun a => a x) (fun _ _ => rfl)
    have he : A ≤ ev.ker := hs ▸ (Subgroup.closure_le _).mpr h
    exact (eventually_kernel_le l χ).mono fun i hi => he (show χ i ∈ A from hi)

end B0192
