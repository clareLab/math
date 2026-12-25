module

public import B0117.Cocycle
public import B0117.TwoBlockLabelling
public import B0117.PartitionRank

@[expose] public section

namespace B0117

open B0055

open Finset B0055.Statements

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {d : ℕ}

theorem perm_apply_mem_of_fix {A : Finset (Fin d)} {σ : Equiv.Perm (Fin d)}
    (hσ : ∀ i, i ∉ A → σ i = i) {i : Fin d} (hi : i ∈ A) : σ i ∈ A := by
  by_contra h
  have h1 : σ (σ i) = σ i := hσ _ h
  exact h (by rw [σ.injective h1]; exact hi)

theorem swap_mul_mul_swap_fix {A : Finset (Fin d)} {a i : Fin d} (ha : a ∈ A) (hi : i ∈ A)
    {σ : Equiv.Perm (Fin d)} (hσ : ∀ k, k ∉ A → σ k = k) :
    ∀ k, k ∉ A.erase a → (Equiv.swap a (σ i) * σ * Equiv.swap a i) k = k := by
  intro k hk
  by_cases hka : k = a
  · subst hka
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  · have hkA : k ∉ A := fun h => hk (mem_erase.2 ⟨hka, h⟩)
    have hki : k ≠ i := fun h => hkA (h ▸ hi)
    have hkσ : k ≠ σ i := fun h => hkA (h ▸ perm_apply_mem_of_fix hσ hi)
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hka hki, hσ k hkA,
      Equiv.swap_apply_of_ne_of_ne hka hkσ]

omit [AddCommGroup V] [Module K V] in
theorem sum_swap_comp_perm {A : Finset (Fin d)} {a : Fin d} (ha : a ∈ A)
    {f : (Fin d → V) → K} (hf : IsSymmetricOn (A.erase a) f) {σ : Equiv.Perm (Fin d)}
    (hσ : ∀ k, k ∉ A → σ k = k) (h : Fin d → V) :
    ∑ i ∈ A, f ((h ∘ σ) ∘ Equiv.swap a i) = ∑ i ∈ A, f (h ∘ Equiv.swap a i) := by
  have key : ∀ i ∈ A, f ((h ∘ σ) ∘ Equiv.swap a i) = f (h ∘ Equiv.swap a (σ i)) := by
    intro i hi
    have hu : σ * Equiv.swap a i =
        Equiv.swap a (σ i) * (Equiv.swap a (σ i) * σ * Equiv.swap a i) := by
      rw [← mul_assoc, ← mul_assoc, Equiv.swap_mul_self, one_mul]
    calc f ((h ∘ σ) ∘ Equiv.swap a i) = f (h ∘ ⇑(σ * Equiv.swap a i)) := by
          rw [comp_perm_mul]
      _ = f ((h ∘ Equiv.swap a (σ i)) ∘ ⇑(Equiv.swap a (σ i) * σ * Equiv.swap a i)) := by
          rw [hu, comp_perm_mul]
      _ = f (h ∘ Equiv.swap a (σ i)) := hf _ (swap_mul_mul_swap_fix ha hi hσ) _
  rw [Finset.sum_congr rfl key]
  exact Finset.sum_nbij' (fun i => σ i) (fun i => σ.symm i)
    (fun i hi => perm_apply_mem_of_fix hσ hi)
    (fun i hi => perm_apply_mem_of_fix (σ := σ.symm) (fun k hk => by
      rw [Equiv.symm_apply_eq]; exact (hσ k hk).symm) hi)
    (fun i _ => σ.symm_apply_apply i) (fun i _ => σ.apply_symm_apply i) (fun i _ => rfl)

theorem decompOn_sub_swap {A : Finset (Fin d)} {a b i : Fin d} (hab : a ≠ b) (hbA : b ∈ A)
    (hiA : i ∈ A) (α : (Fin d → V) →ₘₗ[K] K) (hα : IsSymmetricOn (A.erase a) ⇑α) {r : ℕ}
    (hr : PartitionRankLE (fun h => α h - α (h ∘ Equiv.swap a b)) r) :
    DecompOn Set.univ univ (fun h => α h - α (h ∘ Equiv.swap a i)) r := by
  by_cases hia : i = a
  · subst hia
    exact (DecompOn.zero.mono (Nat.zero_le r)).congr fun h _ => by
      rw [Equiv.swap_self, Equiv.coe_refl, Function.comp_id, sub_self]
  have hg : ∀ k, k ∉ A.erase a → Equiv.swap b i k = k := by
    intro k hk
    have hkb : k ≠ b := fun h => hk (mem_erase.2 ⟨h ▸ Ne.symm hab, h ▸ hbA⟩)
    have hki : k ≠ i := fun h => hk (mem_erase.2 ⟨h ▸ hia, h ▸ hiA⟩)
    exact Equiv.swap_apply_of_ne_of_ne hkb hki
  have e : Equiv.swap a i = Equiv.swap b i * Equiv.swap a b * Equiv.swap b i := by
    rw [Equiv.swap_mul_swap_mul_swap hab (Ne.symm hia), Equiv.swap_comm]
  have D := (decompOn_of_partitionRankLE hr Set.univ).perm (Equiv.swap b i)
  rw [map_univ_perm] at D
  refine D.congr fun h _ => ?_
  show α (h ∘ Equiv.swap b i) - α ((h ∘ Equiv.swap b i) ∘ Equiv.swap a b) = _
  rw [hα _ hg h, e, comp_perm_mul, comp_perm_mul, hα _ hg]

theorem exists_symmetric_of_card_ne_zero {A : Finset (Fin d)} {a b : Fin d} (haA : a ∈ A)
    (hbA : b ∈ A) (hab : a ≠ b) (hc : (A.card : K) ≠ 0) (α : (Fin d → V) →ₘₗ[K] K)
    (hα : IsSymmetricOn (A.erase a) ⇑α) {r : ℕ}
    (hr : PartitionRankLE (fun h => α h - α (h ∘ Equiv.swap a b)) r) :
    ∃ α' : (Fin d → V) →ₘₗ[K] K, IsSymmetricOn A ⇑α' ∧
      PartitionRankLE (fun h => α h - α' h) (d * r) := by
  have hd : 2 ≤ d := by
    have h1 := a.isLt
    have h2 := b.isLt
    have h3 := Fin.val_injective.ne hab
    omega
  have hfm : IsMultilinearOn univ
      (fun h : Fin d → V => (A.card : K)⁻¹ * ∑ i ∈ A, α (h ∘ Equiv.swap a i)) := by
    refine (IsMultilinearOn.sum A fun i _ => ?_).const_mul _
    have := (isMultilinearOn_univ α).comp_perm (Equiv.swap a i)
    rwa [map_univ_perm] at this
  refine ⟨hfm.toMultilinearMapUniv, fun σ hσ h => ?_, ?_⟩
  · rw [IsMultilinearOn.toMultilinearMapUniv_apply, IsMultilinearOn.toMultilinearMapUniv_apply]
    show (A.card : K)⁻¹ * ∑ i ∈ A, α ((h ∘ σ) ∘ Equiv.swap a i) = _
    rw [sum_swap_comp_perm haA hα hσ h]
  · have D := DecompOn.sum A fun i hi => decompOn_sub_swap hab hbA hi α hα hr
    have D2 := (D.const_mul (A.card : K)⁻¹).congr fun h _ => by
      show (A.card : K)⁻¹ * ∑ i ∈ A, (α h - α (h ∘ Equiv.swap a i)) =
        α h - hfm.toMultilinearMapUniv h
      rw [IsMultilinearOn.toMultilinearMapUniv_apply, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    refine partitionRankLE_of_decompOn hd (D2.mono (Nat.mul_le_mul_right r ?_))
    have := card_le_univ A
    rwa [Fintype.card_fin] at this

end B0117
