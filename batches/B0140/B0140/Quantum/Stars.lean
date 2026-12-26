module

public import B0140.Quantum.Blocks

@[expose] public section

namespace B0140

open B0047

variable {V : Type} [Fintype V] [DecidableEq V]

theorem card_filter_fst_mem (a : V → ℕ) (U : Finset V) :
    (Finset.univ.filter fun s : (Σ x, Fin (a x)) => s.1 ∈ U).card = ∑ x ∈ U, a x := by
  have h : (Finset.univ.filter fun s : (Σ x, Fin (a x)) => s.1 ∈ U) =
      U.sigma fun _ => Finset.univ := by
    ext s
    simp
  rw [h, Finset.card_sigma]
  simp

theorem card_filter_fst_not_mem (a : V → ℕ) (U : Finset V) :
    (Finset.univ.filter fun s : (Σ x, Fin (a x)) => s.1 ∉ U).card = ∑ x ∈ Uᶜ, a x :=
  (card_filter_iff fun _ => Finset.mem_compl.symm).trans (card_filter_fst_mem a Uᶜ)

theorem exists_registers {ι : Type} [Fintype ι] [DecidableEq ι] (n : ℕ) [Fact (n + 1).Prime]
    (a : ι → V → ℕ) (m : ι → ℕ) (hm : ∀ j, m j ≤ ∑ x, a j x)
    (hp : ∀ j, ∑ x, a j x ≤ n + 1) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (place : κ → V)
      (C : AddSubgroup (κ → ZMod (n + 1))), ∀ U,
        siteEntropy place (subgroupState C) U =
          ∑ j, (((min (∑ x ∈ U, a j x) (m j) : ℕ) : ℝ) +
            (min (∑ x ∈ Uᶜ, a j x) (m j) : ℕ) - m j) := by
  have hc : ∀ j, Fintype.card (Σ x, Fin (a j x)) = ∑ x, a j x := fun j => by
    rw [Fintype.card_sigma]
    simp
  let α : ∀ j, (Σ x, Fin (a j x)) → ZMod (n + 1) := fun j s =>
    finToZMod n (Fin.castLE ((hc j).trans_le (hp j)) (Fintype.equivFin _ s))
  have hα : ∀ j, Function.Injective (α j) := fun j =>
    finToZMod_bijective.1.comp ((Fin.castLE_injective _).comp (Fintype.equivFin _).injective)
  refine ⟨Σ j, Σ x, Fin (a j x), inferInstance, inferInstance, fun s => s.2.1,
    evaluationCodes m α, fun U => ?_⟩
  rw [siteEntropy_evaluationCodes m α hα (fun j => (hm j).trans_eq (hc j).symm)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [card_filter_fst_mem, card_filter_fst_not_mem]

end B0140
