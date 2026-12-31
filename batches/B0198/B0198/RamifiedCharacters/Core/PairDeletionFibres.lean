module

public import B0198.RamifiedCharacters.Core.PairDeletion
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic

@[expose] public section

noncomputable section

namespace B0198.Moment

variable {β : Type} [DecidableEq β]

def triplesAfterDeletion (𝒰 : Finset (Finset β)) : Finset (Finset β × β × β) :=
  ((𝒰.sigma fun U => U ×ˢ U).filter (fun x => x.2.1 ≠ x.2.2)).image
    (fun x => ((x.1.erase x.2.1).erase x.2.2, x.2.1, x.2.2))

theorem mem_triplesAfterDeletion_iff (𝒰 : Finset (Finset β)) (U : Finset β) (p q : β) :
    (U, p, q) ∈ triplesAfterDeletion 𝒰 ↔ p ∉ U ∧ q ∉ U ∧ p ≠ q ∧ insert p (insert q U) ∈ 𝒰 := by
  constructor
  · intro h
    obtain ⟨⟨V, p₀, q₀⟩, hx, e⟩ := Finset.mem_image.1 h
    obtain ⟨hx1, hne⟩ := Finset.mem_filter.1 hx
    obtain ⟨hV, hpq⟩ := Finset.mem_sigma.1 hx1
    obtain ⟨hp, hq⟩ := Finset.mem_product.1 hpq
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e2
    subst e1
    refine ⟨fun h' => ?_, fun h' => (Finset.mem_erase.1 h').1 rfl, hne, ?_⟩
    · exact (Finset.mem_erase.1 (Finset.mem_erase.1 h').2).1 rfl
    · rw [insert_insert_erase_erase hp hq hne]
      exact hV
  · rintro ⟨hp, hq, hpq, hU⟩
    refine Finset.mem_image.2 ⟨⟨insert p (insert q U), p, q⟩, Finset.mem_filter.2
      ⟨Finset.mem_sigma.2 ⟨hU, Finset.mem_product.2 ⟨Finset.mem_insert_self p _,
        Finset.mem_insert_of_mem (Finset.mem_insert_self q U)⟩⟩, hpq⟩, ?_⟩
    rw [erase_erase_insert_insert hp hq hpq]

theorem abs_sum_pairs_le (𝒰 : Finset (Finset β)) (G : Finset β → β → β → ℝ) :
    |∑ U ∈ 𝒰, ∑ p ∈ U, ∑ q ∈ U.erase p, G U p q| ≤
      ∑ U ∈ (triplesAfterDeletion 𝒰).image Prod.fst,
        |∑ p ∈ 𝒰.biUnion id, ∑ q ∈ 𝒰.biUnion id,
          if p ∉ U ∧ q ∉ U ∧ p ≠ q ∧ insert p (insert q U) ∈ 𝒰 then
            G (insert p (insert q U)) p q else 0| := by
  rw [sum_pairs_eq_sum_pairDeletion]
  change |∑ x ∈ triplesAfterDeletion 𝒰, G (insert x.2.1 (insert x.2.2 x.1)) x.2.1 x.2.2| ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst)
    (t := (triplesAfterDeletion 𝒰).image Prod.fst)
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun U _ => le_of_eq ?_)
  congr 1
  rw [← Finset.sum_product', ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun x => (x.2.1, x.2.2)) (fun y => (U, y.1, y.2)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
    have hx' : (U, x.2.1, x.2.2) ∈ triplesAfterDeletion 𝒰 := by
      rw [← hx2]
      exact hx1
    obtain ⟨hp, hq, hpq, hU⟩ := (mem_triplesAfterDeletion_iff 𝒰 U x.2.1 x.2.2).1 hx'
    refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨?_, ?_⟩, hp, hq, hpq, hU⟩
    · exact Finset.mem_biUnion.2 ⟨_, hU, Finset.mem_insert_self _ _⟩
    · exact Finset.mem_biUnion.2 ⟨_, hU, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
  · intro y hy
    obtain ⟨-, hp, hq, hpq, hU⟩ := Finset.mem_filter.1 hy
    exact Finset.mem_filter.2 ⟨(mem_triplesAfterDeletion_iff 𝒰 U y.1 y.2).2 ⟨hp, hq, hpq, hU⟩, rfl⟩
  · intro x hx
    obtain ⟨-, hx2⟩ := Finset.mem_filter.1 hx
    exact Prod.ext hx2.symm rfl
  · intro y _
    rfl
  · intro x hx
    obtain ⟨-, hx2⟩ := Finset.mem_filter.1 hx
    rw [hx2]

end B0198.Moment
