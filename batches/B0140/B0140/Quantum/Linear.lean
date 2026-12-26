module

public import B0140.Quantum.Subgroup
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import B0140.Statements.Main

@[expose] public section

namespace B0140

open B0047

variable {β : Type} [Fintype β] [DecidableEq β]

def restrictMap (F : Type) [Field F] (Z : β → Prop) : (β → F) →ₗ[F] ({i // Z i} → F) :=
  LinearMap.pi fun i => LinearMap.proj i.1

omit [Fintype β] [DecidableEq β] in
theorem mem_ker_restrictMap {F W : Type} [Field F] [AddCommGroup W] [Module F W]
    (E : W →ₗ[F] (β → F)) (Z : β → Prop) (w : W) :
    w ∈ LinearMap.ker (restrictMap F Z ∘ₗ E) ↔ ∀ i, Z i → E w i = 0 := by
  rw [LinearMap.mem_ker, LinearMap.comp_apply, funext_iff]
  simp [restrictMap]

theorem finToZMod_eq_zero_iff {n : ℕ} (a : Fin (n + 1)) : ((a : ℕ) : ZMod (n + 1)) = 0 ↔ a = 0 := by
  have h0 : finToZMod n 0 = 0 := by simp [finToZMod]
  constructor
  · intro h
    exact finToZMod_bijective.1 (h.trans h0.symm)
  · rintro rfl
    exact h0

variable {n : ℕ} [Fact (n + 1).Prime]

theorem natCard_eq_pow_finrank_zmod (W : Type) [AddCommGroup W] [Module (ZMod (n + 1)) W]
    [FiniteDimensional (ZMod (n + 1)) W] :
    Nat.card W = (n + 1) ^ Module.finrank (ZMod (n + 1)) W := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod (n + 1)), Nat.card_eq_fintype_card, ZMod.card]

omit [Fintype β] [DecidableEq β] in
theorem natCard_range {W : Type} [AddCommGroup W] [Module (ZMod (n + 1)) W]
    [FiniteDimensional (ZMod (n + 1)) W] (E : W →ₗ[ZMod (n + 1)] (β → ZMod (n + 1)))
    (hE : Function.Injective E) :
    Nat.card (LinearMap.range E).toAddSubgroup = (n + 1) ^ Module.finrank (ZMod (n + 1)) W := by
  change Nat.card (LinearMap.range E) = _
  rw [natCard_eq_pow_finrank_zmod (n := n), LinearMap.finrank_range_of_inj hE]

open scoped Classical in
theorem card_filter_range_vanish {W : Type} [AddCommGroup W] [Module (ZMod (n + 1)) W]
    [FiniteDimensional (ZMod (n + 1)) W] (E : W →ₗ[ZMod (n + 1)] (β → ZMod (n + 1)))
    (hE : Function.Injective E) (Z : β → Prop) :
    (Finset.univ.filter fun x : β → Fin (n + 1) =>
      subgroupCode (LinearMap.range E).toAddSubgroup x ∧ ∀ i, Z i → x i = 0).card =
      (n + 1) ^ Module.finrank (ZMod (n + 1))
        (LinearMap.ker (restrictMap (ZMod (n + 1)) Z ∘ₗ E)) := by
  let e : (β → Fin (n + 1)) ≃ (β → ZMod (n + 1)) :=
    Equiv.piCongrRight fun _ => Equiv.ofBijective _ finToZMod_bijective
  have h1 : (Finset.univ.filter fun x : β → Fin (n + 1) =>
      subgroupCode (LinearMap.range E).toAddSubgroup x ∧ ∀ i, Z i → x i = 0).card =
      Nat.card {c : β → ZMod (n + 1) // c ∈ LinearMap.range E ∧ ∀ i, Z i → c i = 0} := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (e.subtypeEquiv fun x => and_congr Iff.rfl (forall_congr' fun i =>
      imp_congr_right fun _ => (finToZMod_eq_zero_iff (x i)).symm))
  let f : LinearMap.ker (restrictMap (ZMod (n + 1)) Z ∘ₗ E) →
      {c : β → ZMod (n + 1) // c ∈ LinearMap.range E ∧ ∀ i, Z i → c i = 0} :=
    fun w => ⟨E w.1, ⟨w.1, rfl⟩, (mem_ker_restrictMap E Z w.1).mp w.2⟩
  have hf : Function.Bijective f := by
    refine ⟨fun a b hab => Subtype.ext (hE (congrArg Subtype.val hab)), fun c => ?_⟩
    obtain ⟨w, hw⟩ := c.2.1
    refine ⟨⟨w, (mem_ker_restrictMap E Z w).mpr fun i hi => ?_⟩, Subtype.ext hw⟩
    rw [hw]
    exact c.2.2 i hi
  rw [h1, ← Nat.card_congr (Equiv.ofBijective f hf), natCard_eq_pow_finrank_zmod (n := n)]

end B0140
