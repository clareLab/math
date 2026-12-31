module

public import B0198.RamifiedCharacters.Core.SpanningOrbits
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

public section

namespace B0198.Moment

theorem exists_small_spanning_subset {Γ M ι : Type} [Group Γ] [AddCommGroup M] [MulAction Γ M]
    [Finite M] (m : ι → M) (J : Set ι)
    (hJ : AddSubgroup.closure {x | ∃ i ∈ J, ∃ σ : Γ, x = σ • m i} = ⊤) :
    ∃ I : Finset ι, (I : Set ι) ⊆ J ∧ I.card ≤ Nat.card (Set M) ∧
      AddSubgroup.closure {x | ∃ i ∈ (I : Set ι), ∃ σ : Γ, x = σ • m i} = ⊤ := by
  classical
  have : Finite (AddSubgroup M) :=
    Finite.of_injective (fun H : AddSubgroup M => (H : Set M)) SetLike.coe_injective
  have : Fintype (AddSubgroup M) := Fintype.ofFinite _
  have hex : ∀ H : {H : AddSubgroup M // H ≠ ⊤}, ∃ i ∈ J, ∃ σ : Γ, σ • m i ∉ H.1 := by
    intro H
    by_contra hc
    refine H.2 (top_le_iff.1 ?_)
    calc (⊤ : AddSubgroup M) = AddSubgroup.closure {x | ∃ i ∈ J, ∃ σ : Γ, x = σ • m i} := hJ.symm
      _ ≤ H.1 := by
        rw [AddSubgroup.closure_le]
        rintro x ⟨i, hi, σ, rfl⟩
        exact Classical.byContradiction fun h => hc ⟨i, hi, σ, h⟩
  choose f hfJ hf using hex
  refine ⟨Finset.univ.image f, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨H, -, rfl⟩ := Finset.mem_image.1 hi
    exact hfJ H
  · calc (Finset.univ.image f).card ≤ (Finset.univ : Finset {H : AddSubgroup M // H ≠ ⊤}).card :=
          Finset.card_image_le
      _ ≤ Fintype.card (AddSubgroup M) := by
          rw [Finset.card_univ]
          exact Fintype.card_subtype_le _
      _ = Nat.card (AddSubgroup M) := Nat.card_eq_fintype_card.symm
      _ ≤ Nat.card (Set M) := Nat.card_le_card_of_injective _ SetLike.coe_injective
  · by_contra hc
    obtain ⟨σ, hσ⟩ := hf ⟨_, hc⟩
    apply hσ
    apply AddSubgroup.subset_closure
    exact ⟨f ⟨_, hc⟩, Finset.mem_coe.2 (Finset.mem_image_of_mem f (Finset.mem_univ _)), σ, rfl⟩

theorem card_addMonoidHom_pos {M : Type} [AddCommGroup M] [Finite M] :
    0 < Nat.card (M →+ ZMod 2) := by
  have : Finite (M →+ ZMod 2) :=
    Finite.of_injective (fun l : M →+ ZMod 2 => (l : M → ZMod 2)) DFunLike.coe_injective
  exact Nat.card_pos

theorem card_matching_le_two {Γ M ι : Type} [Group Γ] [AddCommGroup M] [MulAction Γ M]
    [Finite M] [Finite ι] (m : ι → M) (far : ι → ι → Prop) (J₁ J₂ : Set ι)
    (h₁ : AddSubgroup.closure {x | ∃ i ∈ J₁, ∃ σ : Γ, x = σ • m i} = ⊤)
    (h₂ : AddSubgroup.closure {x | ∃ i ∈ J₂, ∃ σ : Γ, x = σ • m i} = ⊤)
    (hfar : ∀ j, (∀ i ∈ J₁, far i j) ∨ ∀ i ∈ J₂, far i j)
    (A : Set (ι → (M →+ ZMod 2)))
    (hA : ∀ l ∈ A, ∀ i j, far i j → ∀ σ : Γ, l j (σ • m i) = l i (σ⁻¹ • m j)) :
    A.ncard ≤ Nat.card (M →+ ZMod 2) ^ (2 * Nat.card (Set M)) := by
  classical
  obtain ⟨I₁, hI₁, hc₁, hs₁⟩ := exists_small_spanning_subset m J₁ h₁
  obtain ⟨I₂, hI₂, hc₂, hs₂⟩ := exists_small_spanning_subset m J₂ h₂
  have hcov : ∀ j, j ∈ ((I₁ ∪ I₂ : Finset ι) : Set ι) ∨ ∃ I ⊆ ((I₁ ∪ I₂ : Finset ι) : Set ι),
      AddSubgroup.closure {x | ∃ i ∈ I, ∃ σ : Γ, x = σ • m i} = ⊤ ∧ ∀ i ∈ I, far i j := by
    intro j
    rcases hfar j with hj | hj
    · refine Or.inr ⟨I₁, ?_, hs₁, fun i hi => hj i (hI₁ hi)⟩
      rw [Finset.coe_union]
      exact Set.subset_union_left
    · refine Or.inr ⟨I₂, ?_, hs₂, fun i hi => hj i (hI₂ hi)⟩
      rw [Finset.coe_union]
      exact Set.subset_union_right
  have h := card_spanning_orbits_le m far _ hcov A hA
  rw [Nat.card_fun, Nat.card_coe_set_eq, Set.ncard_coe_finset] at h
  refine h.trans (Nat.pow_le_pow_right card_addMonoidHom_pos ?_)
  have := Finset.card_union_le I₁ I₂
  omega

theorem card_matching_le_one {Γ M ι : Type} [Group Γ] [AddCommGroup M] [MulAction Γ M]
    [Finite M] [Finite ι] (m : ι → M) (far : ι → ι → Prop) (J : Set ι)
    (hJ : AddSubgroup.closure {x | ∃ i ∈ J, ∃ σ : Γ, x = σ • m i} = ⊤) (W : ℕ)
    (hW : ∀ i ∈ J, {j | ¬ far i j}.ncard ≤ W)
    (A : Set (ι → (M →+ ZMod 2)))
    (hA : ∀ l ∈ A, ∀ i j, far i j → ∀ σ : Γ, l j (σ • m i) = l i (σ⁻¹ • m j)) :
    A.ncard ≤ Nat.card (M →+ ZMod 2) ^ (Nat.card (Set M) * (W + 1)) := by
  classical
  obtain ⟨I, hIJ, hcard, hs⟩ := exists_small_spanning_subset m J hJ
  let near : Finset ι := I.biUnion fun i => (Set.toFinite {j | ¬ far i j}).toFinset
  have hcov : ∀ j, j ∈ ((I ∪ near : Finset ι) : Set ι) ∨ ∃ I' ⊆ ((I ∪ near : Finset ι) : Set ι),
      AddSubgroup.closure {x | ∃ i ∈ I', ∃ σ : Γ, x = σ • m i} = ⊤ ∧ ∀ i ∈ I', far i j := by
    intro j
    by_cases hj : ∀ i ∈ I, far i j
    · refine Or.inr ⟨I, ?_, hs, hj⟩
      rw [Finset.coe_union]
      exact Set.subset_union_left
    · obtain ⟨i, hi, hij⟩ : ∃ i ∈ I, ¬ far i j := Classical.byContradiction fun h =>
        hj fun i hi => Classical.byContradiction fun h' => h ⟨i, hi, h'⟩
      refine Or.inl (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨i, hi, (Set.toFinite _).mem_toFinset.2 hij⟩)))
  have h := card_spanning_orbits_le m far _ hcov A hA
  rw [Nat.card_fun, Nat.card_coe_set_eq, Set.ncard_coe_finset] at h
  refine h.trans (Nat.pow_le_pow_right card_addMonoidHom_pos ?_)
  have hnear : near.card ≤ I.card * W := by
    calc near.card ≤ ∑ i ∈ I, ((Set.toFinite {j | ¬ far i j}).toFinset).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ I, W := Finset.sum_le_sum fun i hi => by
          rw [← Set.ncard_eq_toFinset_card]
          exact hW i (hIJ hi)
      _ = I.card * W := by rw [Finset.sum_const, smul_eq_mul]
  calc (I ∪ near).card ≤ I.card + near.card := Finset.card_union_le _ _
    _ ≤ I.card * (W + 1) := by rw [mul_add, mul_one]; omega
    _ ≤ Nat.card (Set M) * (W + 1) := Nat.mul_le_mul_right _ hcard

end B0198.Moment
