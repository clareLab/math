module

public import B0198.RamifiedCharacters.Defs
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi

public section

namespace B0198.RamifiedCharacters

theorem cocycle_restriction_bound : Statements.RestrictionBound := by
  classical
  intro G V _ _ _ _ _ _ ρ T K S hk hs H hf
  let A := binaryCocycles ρ T
  let f : A → (S → V) × H := fun z =>
    ⟨fun s => z.val s, fun k => z.val k,
      z.property.1.comp continuous_subtype_val,
      fun k l => by
        change z.val (k.val * l.val) = z.val k + z.val l
        rw [z.property.2.1, hk],
      fun k => z.property.2.2.1 k, fun k h => z.property.2.2.2 k h⟩
  have inj : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    funext g
    obtain ⟨r, hr, k, rfl⟩ := hs g
    have eq1 : x.val r = y.val r := congrFun (congrArg Prod.fst he) ⟨r, hr⟩
    have eq2 : x.val k = y.val k :=
      congrFun (congrArg (fun p : (S → V) × H => p.2.val) he) k
    rw [x.property.2.1, y.property.2.1, eq1, eq2]
  refine ⟨Finite.of_injective f inj, ?_⟩
  simpa [Nat.card_prod, Nat.card_fun] using Nat.card_le_card_of_injective f inj

end B0198.RamifiedCharacters
