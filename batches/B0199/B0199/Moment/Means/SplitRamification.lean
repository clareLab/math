module

public import B0198.RamifiedCharacters.Arithmetic.SimultaneousInertia
public import B0198.RamifiedCharacters.Arithmetic.SplitPrimeTransfer
import Mathlib.FieldTheory.Galois.IsGaloisGroup

public section

namespace B0199.Moment.Means

open B0198.RamifiedCharacters

open B0198.Arithmetic NumberField IntermediateField
open scoped Pointwise

theorem split_ramification_index {F L : Type} [Field F] [NumberField F] [Field L]
    [Algebra F L] (K : IntermediateField F L) [NumberField K] [IsGalois F K]
    (p : PrimeIdeal F) (q : PrimeIdeal K) [q.asIdeal.LiesOver p.asIdeal]
    (split : ∀ σ : Gal(K/F), σ • q.asIdeal = q.asIdeal → σ = 1) :
    q.asIdeal.ramificationIdx (𝓞 F) = 1 := by
  have eq : q.asIdeal.inertia Gal(K/F) = ⊥ := by
    apply bot_unique
    intro g hg
    exact split g (MulAction.mem_stabilizer_iff.mp (Ideal.inertia_le_stabilizer _ hg))
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx p.asIdeal q.asIdeal Gal(K/F),
    ← Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(K/F)) p.asIdeal q.asIdeal, eq]
  simp

end B0199.Moment.Means
