module

public import B0193.Statements.Main
import Mathlib.GroupTheory.Index

public section

namespace B0193

open Submodule

theorem projection_kernel : Statements.ProjectionKernel := by
  intro R M _ _ _ J I U f
  let V := I • J
  have hv : V ≤ J := smul_le_right
  have hm : U.map J.subtype = V := by
    unfold U V
    rw [map_smul'', Submodule.map_top, range_subtype]
  have h (x : J) : x.val ∈ V ↔ x ∈ U := by
    change J.subtype x ∈ V ↔ _
    rw [← hm]
    constructor
    · rintro ⟨z, hz, he⟩
      exact J.subtype_injective he ▸ hz
    · exact fun hx => ⟨x, hx, rfl⟩
  let g : J →ₗ[R] LinearMap.ker f :=
    (V.mkQ.comp J.subtype).codRestrict _ (fun x => by
      rw [LinearMap.mem_ker]
      exact (Submodule.Quotient.mk_eq_zero J).mpr x.property)
  have hg (x : J) : g x = 0 ↔ x ∈ U := by
    rw [← Subtype.val_inj]
    exact (Submodule.Quotient.mk_eq_zero V).trans (h x)
  let a := U.liftQ g (fun x hx => (hg x).mpr hx)
  have hi : Function.Injective a := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro x hx
    obtain ⟨z, rfl⟩ := U.mkQ_surjective x
    exact (Submodule.Quotient.mk_eq_zero U).mpr ((hg z).mp hx)
  have hs : Function.Surjective a := by
    rintro ⟨w, hw⟩
    obtain ⟨z, rfl⟩ := V.mkQ_surjective w
    have hz : z ∈ J := (Submodule.Quotient.mk_eq_zero J).mp hw
    exact ⟨U.mkQ ⟨z, hz⟩, rfl⟩
  exact ⟨factor_surjective hv, LinearEquiv.ofBijective a ⟨hi, hs⟩, fun _ => rfl⟩

theorem card_quotient_smul {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (J : Submodule R M) (I : Ideal R) [Finite (M ⧸ (I • J))] :
    let U := I • (⊤ : Submodule R J)
    Finite (J ⧸ U) ∧ Nat.card (J ⧸ U) * Nat.card (M ⧸ J) = Nat.card (M ⧸ (I • J)) := by
  intro U
  let f := Submodule.factor (show I • J ≤ J from smul_le_right)
  obtain ⟨hf, e, _⟩ := projection_kernel R M J I
  have h : Finite (LinearMap.ker f) := inferInstance
  refine ⟨Finite.of_injective e e.injective, ?_⟩
  rw [Nat.card_congr e.toEquiv]
  exact AddSubgroup.card_ker_mul_card_of_surjective (f := f.toAddMonoidHom) hf

end B0193
