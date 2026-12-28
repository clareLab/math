module

public import B0173.Qubit.SiteOperator

@[expose] public section

namespace B0173

open Finset Matrix Function
open scoped ComplexOrder Kronecker

noncomputable section

variable {n : ℕ}

theorem card_le_of_isNonRedundant_kronecker_diagonal (P : Matrix (Fin 2) (Fin 2) ℂ)
    {d : Fin 2 → ℂ} (hd : ∀ t, d t ≠ 0) {E : Finset (Fin n × Fin n)}
    (hE : IsNonRedundant (P ⊗ₖ diagonal d) E) : E.card ≤ n := by
  have hinj : Set.InjOn Prod.fst (E : Set (Fin n × Fin n)) := by
    intro e he e' he' hee'
    by_contra hne
    apply hE.2 e he
    ext ψ
    rw [mem_groundSpace_iff, mem_groundSpace_iff]
    constructor
    · intro h f hf
      by_cases hfe : f = e
      · rw [hfe]
        have h' := h e' (mem_erase.2 ⟨Ne.symm hne, he'⟩)
        rw [mulVec_pairOperator_kronecker_diagonal_eq_zero_iff P hd (hE.1 e' he')] at h'
        rw [mulVec_pairOperator_kronecker_diagonal_eq_zero_iff P hd (hE.1 e he), hee']
        exact h'
      · exact h f (mem_erase.2 ⟨hfe, hf⟩)
    · intro h f hf
      exact h f (mem_of_mem_erase hf)
  calc E.card = (E.image Prod.fst).card := (card_image_of_injOn hinj).symm
    _ ≤ (univ : Finset (Fin n)).card := card_le_card (subset_univ _)
    _ = n := by simp

def cyclicSuccessor (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩

theorem cyclicSuccessor_ne (hn : 2 ≤ n) (i : Fin n) :
    cyclicSuccessor (by omega) i ≠ i := by
  intro h
  have h1 := congrArg Fin.val h
  simp only [cyclicSuccessor] at h1
  by_cases hi : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt hi] at h1
    omega
  · have hi' : i.val + 1 = n := by omega
    rw [hi', Nat.mod_self] at h1
    omega

def cycleInstance (hn : 0 < n) : Finset (Fin n × Fin n) :=
  univ.image fun i => (i, cyclicSuccessor hn i)

theorem card_cycleInstance (hn : 0 < n) : (cycleInstance hn).card = n := by
  unfold cycleInstance
  rw [card_image_of_injective _ (fun i j h => congrArg Prod.fst h)]
  simp

theorem exists_ne_zero_of_unit {v : Fin 2 → ℂ} (hv : star v ⬝ᵥ v = 1) : ∃ t, v t ≠ 0 := by
  by_contra h
  push Not at h
  have h0 : star v ⬝ᵥ v = 0 := by simp [dotProduct, h]
  rw [h0] at hv
  exact zero_ne_one hv

theorem isNonRedundant_cycleInstance {P : Matrix (Fin 2) (Fin 2) ℂ} (hP : P.PosSemidef)
    (hr : P.rank = 1) {d : Fin 2 → ℂ} (hd : ∀ t, d t ≠ 0) (hn : 2 ≤ n) :
    IsNonRedundant (P ⊗ₖ diagonal d) (cycleInstance (by omega : 0 < n)) := by
  obtain ⟨p, q, μ, hμ, hp, hq, hPp, hPq⟩ := exists_unit_vectors_of_rank_eq_one hP hr
  obtain ⟨a₀, ha₀⟩ := exists_ne_zero_of_unit hp
  obtain ⟨t₀, ht₀⟩ := exists_ne_zero_of_unit hq
  refine ⟨?_, ?_⟩
  · intro e he
    obtain ⟨i, _, rfl⟩ := mem_image.1 he
    exact (cyclicSuccessor_ne hn i).symm
  · intro e he
    obtain ⟨i, _, rfl⟩ := mem_image.1 he
    set φ : Fin n → Fin 2 → ℂ := fun x => if x = i then p else q with hφ
    have hzero : ∀ k, k ≠ i → siteOperator P k *ᵥ productVector φ = 0 := by
      intro k hk
      funext c
      rw [mulVec_siteOperator_productVector, Pi.zero_apply]
      have : φ k = q := by simp [hφ, hk]
      rw [this, hPq, Pi.zero_apply, zero_mul]
    have hne : siteOperator P i *ᵥ productVector φ ≠ 0 := by
      intro h
      have h1 := congrFun h (update (fun _ => t₀) i a₀)
      rw [mulVec_siteOperator_productVector, Pi.zero_apply, update_self] at h1
      have hi : φ i = p := by simp [hφ]
      rw [hi, hPp] at h1
      rcases mul_eq_zero.1 h1 with h2 | h2
      · rw [Pi.smul_apply, smul_eq_mul] at h2
        rcases mul_eq_zero.1 h2 with h3 | h3
        · exact hμ.ne' (by exact_mod_cast h3)
        · exact ha₀ h3
      · rw [Finset.prod_eq_zero_iff] at h2
        obtain ⟨x, hx, h3⟩ := h2
        have hxi : x ≠ i := ne_of_mem_erase hx
        rw [update_of_ne hxi] at h3
        have : φ x = q := by simp [hφ, hxi]
        rw [this] at h3
        exact ht₀ h3
    intro hG
    apply hne
    have hmem : productVector φ ∈ groundSpace (P ⊗ₖ diagonal d)
        ((cycleInstance (by omega : 0 < n)).erase (i, cyclicSuccessor (by omega) i)) := by
      rw [mem_groundSpace_iff]
      intro f hf
      obtain ⟨hfe, hf'⟩ := mem_erase.1 hf
      obtain ⟨k, _, rfl⟩ := mem_image.1 hf'
      have hk : k ≠ i := by
        rintro rfl
        exact hfe rfl
      rw [mulVec_pairOperator_kronecker_diagonal_eq_zero_iff P hd (cyclicSuccessor_ne hn k).symm]
      exact hzero k hk
    rw [hG, mem_groundSpace_iff] at hmem
    have h1 := hmem _ he
    rwa [mulVec_pairOperator_kronecker_diagonal_eq_zero_iff P hd
      (cyclicSuccessor_ne hn i).symm] at h1

theorem nonRedundancyNumber_kronecker_diagonal {P : Matrix (Fin 2) (Fin 2) ℂ}
    (hP : P.PosSemidef) (hr : P.rank = 1) {d : Fin 2 → ℂ} (hd : ∀ t, d t ≠ 0) (hn : 2 ≤ n) :
    nonRedundancyNumber (P ⊗ₖ diagonal d) n = n := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨cycleInstance (by omega : 0 < n), isNonRedundant_cycleInstance hP hr hd hn,
    card_cycleInstance _⟩, ?_⟩
  rintro k ⟨E, hE, rfl⟩
  exact card_le_of_isNonRedundant_kronecker_diagonal P hd hE

end

end B0173
