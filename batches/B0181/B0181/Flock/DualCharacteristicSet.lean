module

public import B0178.Flock.Duality
public import B0181.Flock.FiniteField

@[expose] public section

open B0178

namespace B0181

variable {α : Type} [Fintype α] [DecidableEq α] {M : Matroid α}

theorem mem_flockCharacteristicSet_dual (hE : M.E = Set.univ) {p : ℕ}
    (h : p ∈ flockCharacteristicSet M) : p ∈ flockCharacteristicSet M✶ := by
  obtain ⟨hp, K, _, _, _, r, V, hV, hM⟩ := h
  have : Fact p.Prime := ⟨hp⟩
  have : PerfectField K := IsAlgClosed.perfectField _
  have : PerfectRing K p := PerfectField.toPerfectRing p
  obtain ⟨W, hW, hw, hB⟩ := exists_flock_dual (M := M) (p := p) hE hV hM
  let σ := frobeniusEquiv K p
  obtain ⟨ν, c, hν, hc, h⟩ := (exists_isFlock_iff_matrixCriterion M✶ σ).mp ⟨_, W, hW, hw, hB⟩
  have h' : SatisfiesMatrixCriterion M✶ ν (σ ^ (1 : ℤ)) c := by rwa [zpow_one]
  obtain ⟨L, _, _, _, τ, b, -, hb, hf⟩ := exists_finite_matrixCriterion (p := p)
    (σ := σ) (fun _ => rfl) 1 hc h'
  exact mem_flockCharacteristicSet_of_finite_matrixCriterion hν hb hf

theorem flockCharacteristicSet_dual (hE : M.E = Set.univ) :
    flockCharacteristicSet M✶ = flockCharacteristicSet M := by
  apply Set.Subset.antisymm _ (fun _ => mem_flockCharacteristicSet_dual hE)
  intro p hp
  have h := mem_flockCharacteristicSet_dual (M := M✶) (by rwa [Matroid.dual_ground]) hp
  rwa [Matroid.dual_dual] at h

theorem algebraicCharacteristicSet_dual_diff_zero_subset_flock (hE : M.E = Set.univ) :
    algebraicCharacteristicSet M✶ \ {0} ⊆ flockCharacteristicSet M := by
  rw [← flockCharacteristicSet_dual hE]
  exact algebraicCharacteristicSet_diff_zero_subset_flockCharacteristicSet _

theorem hasCharacteristicSets_dual (hE : M.E = Set.univ) {l s t f : Set ℕ} :
    HasCharacteristicSets M✶ l t s f ↔ HasCharacteristicSets M l s t f := by
  rw [HasCharacteristicSets, HasCharacteristicSets, Matroid.dual_dual,
    linearCharacteristicSet_dual hE, flockCharacteristicSet_dual hE]
  tauto

end B0181
