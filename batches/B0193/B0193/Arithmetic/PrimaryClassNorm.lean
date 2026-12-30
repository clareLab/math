module

public import B0193.Arithmetic.ClassNormTower

@[expose] public section

namespace B0193

open NumberField
open scoped nonZeroDivisors

noncomputable def primaryNorm (p : ℕ) (K L : Type) [Field K] [Field L]
    [NumberField K] [NumberField L] [Algebra K L] :
    PrimaryClasses p L →* PrimaryClasses p K :=
  primaryMap p (normOnClasses (𝓞 K) (𝓞 L))

theorem primary_class_norm : Statements.PrimaryClassNorm := by
  intro p _ K L _ _ _ _ _
  let f := primaryNorm p K L
  let N := normOnClasses (𝓞 K) (𝓞 L)
  have hn := normOnClasses_spec (𝓞 K) (𝓞 L)
  have he (g : PrimaryClasses p L →* PrimaryClasses p K)
      (hg : ∀ I : (Ideal (𝓞 L))⁰, ∀ J : (Ideal (𝓞 K))⁰,
        Ideal.relNorm (𝓞 K) I.val = J.val →
        ∀ x : PrimaryClasses p L, x.val = ClassGroup.mk0 I → (g x).val = ClassGroup.mk0 J) :
      g = f := by
    apply MonoidHom.ext
    intro x
    obtain ⟨I, hi⟩ := ClassGroup.mk0_surjective x.val
    apply Subtype.ext
    change (g x).val = N x.val
    exact (hg I (idealNorm (𝓞 K) (𝓞 L) I) rfl x hi.symm).trans
      ((hn I (idealNorm (𝓞 K) (𝓞 L) I) rfl).symm.trans (congrArg N hi))
  constructor
  · refine ⟨f, ?_, he⟩
    intro I J hij x hx
    change N x.val = _
    rw [hx]
    exact hn I J hij
  · intro g hg y
    rw [he g hg]
    refine ⟨primaryMap p (ClassGroup.extendedHom (𝓞 K) (𝓞 L)) y, ?_⟩
    apply Subtype.ext
    change N (ClassGroup.extendedHom (𝓞 K) (𝓞 L) y.val) = y.val ^ Module.finrank K L
    rw [(class_norm (𝓞 K) (𝓞 L)).2 N hn]
    rw [IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L]

end B0193
