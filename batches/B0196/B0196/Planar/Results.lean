module

public import B0196.Planar.Faithful
public import B0196.Wreath.Linear
public import B0196.Wreath.LocalEmbedding
public import Mathlib.GroupTheory.Perm.Fin

@[expose] public section

namespace B0196

open B0190.Statements Statements

universe v w

noncomputable section

namespace Planar

variable (G : Letter → Type*) [∀ s, Group (G s)]

def wreathEquiv [Subsingleton (G .x)] [Subsingleton (G .z)] :
    restrictedWreath (G .y) ≃* pictureProduct wreathLetterPresentation G .planar [.x, .z] :=
  (MonoidHom.ofInjective (f := wreathHom G) wreathHom_injective).trans
    (MulEquiv.subgroupCongr range_wreathHom)

end Planar

theorem isLocallyEmbeddable_of_injective {H K : Type*} [Group H] [Group K] (f : H →* K)
    (hf : Function.Injective f) (hK : IsLocallyEmbeddableInFiniteGroups K) :
    IsLocallyEmbeddableInFiniteGroups H := by
  classical
  intro F
  obtain ⟨Q, _, _, g, g1, gm, gi⟩ := hK (F.image f)
  refine ⟨Q, inferInstance, inferInstance, g ∘ f, by simp [g1], fun x hx y hy => ?_, ?_⟩
  · simp only [Function.comp_apply, map_mul]
    exact gm _ (Finset.mem_image_of_mem f hx) _ (Finset.mem_image_of_mem f hy)
  · intro x hx y hy h
    exact hf (gi (Finset.mem_image_of_mem f hx) (Finset.mem_image_of_mem f hy) h)

theorem isLocallyEmbeddable_congr {H K : Type*} [Group H] [Group K] (e : H ≃* K) :
    IsLocallyEmbeddableInFiniteGroups H ↔ IsLocallyEmbeddableInFiniteGroups K :=
  ⟨isLocallyEmbeddable_of_injective e.symm.toMonoidHom e.symm.injective,
    isLocallyEmbeddable_of_injective e.toMonoidHom e.injective⟩

theorem isLocallyEmbeddable_of_finite (A : Type) [Group A] [Finite A] :
    IsLocallyEmbeddableInFiniteGroups A :=
  fun _ => ⟨A, inferInstance, inferInstance, id, rfl, fun _ _ _ _ => rfl, Set.injOn_id _⟩

instance letterGroups_subsingleton_x (A : Type*) : Subsingleton (letterGroups A .x) :=
  inferInstanceAs (Subsingleton PUnit)

instance letterGroups_subsingleton_z (A : Type*) : Subsingleton (letterGroups A .z) :=
  inferInstanceAs (Subsingleton PUnit)

def letterGroupsEquiv (A : Type*) [Group A] :
    pictureProduct wreathLetterPresentation (letterGroups A) .planar [.x, .z] ≃*
      restrictedWreath A :=
  (Planar.wreathEquiv (letterGroups A)).symm

theorem planar_wreath_products : PlanarWreathProducts.{v, w} := by
  refine ⟨fun A _ => ?_, ⟨(Planar.wreathEquiv (fun _ => PUnit.{v + 1})).symm.trans
    restrictedWreath.equivOfSubsingleton⟩⟩
  have e := letterGroupsEquiv A
  refine ⟨⟨e⟩, ?_, ?_, ?_⟩
  · rw [residuallyFinite_congr e, restrictedWreath_residuallyFinite_iff]
  · rw [isLocallyEmbeddable_congr e, restrictedWreath.isLocallyEmbeddable_iff]
  · intro hA k _ d ρ hρ
    exact restrictedWreath_not_linear hA k d (ρ.comp e.symm.toMonoidHom)
      (hρ.comp e.symm.injective)

def FiniteLetterGroupsNotResiduallyFinite : Prop :=
  (∀ (A : Type) [Group A] [Finite A], (∃ a b : A, a * b ≠ b * a) →
    (∀ s, Finite (letterGroups A s)) ∧
    Group.ResiduallyFinite
      (pictureProduct wreathLetterPresentation (fun _ => PUnit.{1}) .planar [.x, .z]) ∧
    IsLocallyEmbeddableInFiniteGroups
      (pictureProduct wreathLetterPresentation (letterGroups A) .planar [.x, .z]) ∧
    ¬ Group.ResiduallyFinite
      (pictureProduct wreathLetterPresentation (letterGroups A) .planar [.x, .z])) ∧
  ¬ Group.ResiduallyFinite (pictureProduct wreathLetterPresentation
      (letterGroups (Equiv.Perm (Fin 3))) .planar [.x, .z])

theorem finite_letterGroups_not_residuallyFinite : FiniteLetterGroupsNotResiduallyFinite := by
  have main : ∀ (A : Type) [Group A] [Finite A], (∃ a b : A, a * b ≠ b * a) →
      (∀ s, Finite (letterGroups A s)) ∧
      Group.ResiduallyFinite
        (pictureProduct wreathLetterPresentation (fun _ => PUnit.{1}) .planar [.x, .z]) ∧
      IsLocallyEmbeddableInFiniteGroups
        (pictureProduct wreathLetterPresentation (letterGroups A) .planar [.x, .z]) ∧
      ¬ Group.ResiduallyFinite
        (pictureProduct wreathLetterPresentation (letterGroups A) .planar [.x, .z]) := by
    intro A _ _ hA
    have e := letterGroupsEquiv A
    refine ⟨fun s => ?_, ?_, ?_, ?_⟩
    · cases s
      · exact inferInstanceAs (Finite PUnit)
      · exact inferInstanceAs (Finite A)
      · exact inferInstanceAs (Finite PUnit)
    · rw [residuallyFinite_congr (Planar.wreathEquiv (fun _ => PUnit.{1})).symm,
        restrictedWreath_residuallyFinite_iff]
      exact ⟨inferInstance, fun _ _ => rfl⟩
    · rw [isLocallyEmbeddable_congr e, restrictedWreath.isLocallyEmbeddable_iff]
      exact isLocallyEmbeddable_of_finite A
    · rw [residuallyFinite_congr e, restrictedWreath_residuallyFinite_iff]
      rintro ⟨-, hc⟩
      obtain ⟨a, b, hab⟩ := hA
      exact hab (hc a b)
  refine ⟨main, (main (Equiv.Perm (Fin 3))
    ⟨Equiv.swap 0 1, Equiv.swap 1 2, fun h =>
      absurd (congrArg (fun σ : Equiv.Perm (Fin 3) => σ 0) h) (by decide)⟩).2.2.2⟩

end

end B0196
