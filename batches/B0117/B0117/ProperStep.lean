module

public import B0117.PartialStep

@[expose] public section

namespace B0117

open B0055

open Finset Function B0055.Statements

open scoped Classical

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {d : ℕ}

def ProperCharTwoTranspositionStep (d C : ℕ) : Prop :=
  ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] (A : Finset (Fin d)) (a b : Fin d)
    (α : (Fin d → V) →ₘₗ[K] K) (r : ℕ), a ∈ A → b ∈ A → a ≠ b → A.card < d → (2 : K) = 0 →
    (A.card : K) = 0 → IsSymmetricOn (A.erase a) ⇑α →
    PartitionRankLE (fun h => α h - α (h ∘ Equiv.swap a b)) r →
    ∃ α' : (Fin d → V) →ₘₗ[K] K, IsSymmetricOn A ⇑α' ∧
      PartitionRankLE (fun h => α h - α' h) (C * (1 + r) ^ C)

theorem partitionRankLE_comp_perm (hd : 2 ≤ d) {T : (Fin d → V) → K} {r : ℕ}
    (hT : PartitionRankLE T r) (σ : Equiv.Perm (Fin d)) :
    PartitionRankLE (fun h => T (h ∘ σ)) r := by
  have := (decompOn_of_partitionRankLE hT Set.univ).perm σ
  rw [map_univ_perm] at this
  exact partitionRankLE_of_decompOn hd this

noncomputable def compPerm (α : (Fin d → V) →ₘₗ[K] K) (σ : Equiv.Perm (Fin d)) :
    (Fin d → V) →ₘₗ[K] K :=
  IsMultilinearOn.toMultilinearMapUniv (f := fun h => α (h ∘ σ)) (by
    have := (isMultilinearOn_univ α).comp_perm σ
    rwa [map_univ_perm] at this)

theorem compPerm_apply (α : (Fin d → V) →ₘₗ[K] K) (σ : Equiv.Perm (Fin d)) (h : Fin d → V) :
    compPerm α σ h = α (h ∘ σ) := rfl

omit [Field K] [AddCommGroup V] [Module K V] in
theorem isSymmetricOn_comp_perm {A : Finset (Fin d)} {f : (Fin d → V) → K}
    (hf : IsSymmetricOn A f) (σ : Equiv.Perm (Fin d)) :
    IsSymmetricOn (A.map σ.toEmbedding) fun h => f (h ∘ σ) := by
  intro π hπ h
  have e : (h ∘ π) ∘ σ = (h ∘ σ) ∘ (σ⁻¹ * π * σ) := by
    funext x; simp
  show f ((h ∘ π) ∘ σ) = f (h ∘ σ)
  rw [e]
  refine hf _ (fun x hx => ?_) _
  have hx' : σ x ∉ A.map σ.toEmbedding := by
    rw [mem_map_equiv, Equiv.symm_apply_apply]
    exact hx
  simp [Equiv.Perm.mul_apply, hπ _ hx']

theorem exists_upper_set_perm (A : Finset (Fin d)) (hA : 1 ≤ A.card) :
    ∃ e : Equiv.Perm (Fin d),
      IsUpperSet ((A.map e.toEmbedding : Finset (Fin d)) : Set (Fin d)) := by
  have hAd : A.card ≤ d := card_le_of_fin A
  let i₀ : Fin d := ⟨d - A.card, by omega⟩
  have hc : A.card = (Ici i₀).card := by
    rw [Fin.card_Ici]
    simp only [i₀]
    omega
  obtain ⟨e, he⟩ := exists_perm_map hc
  refine ⟨e, ?_⟩
  rw [he, coe_Ici]
  exact fun _ _ hxy hx => le_trans hx hxy

theorem exists_third_mem {A : Finset (Fin d)} {a b : Fin d} (ha : a ∈ A) (hb : b ∈ A)
    (hab : a ≠ b) (h3 : 3 ≤ A.card) : ∃ c ∈ A, a ≠ c ∧ b ≠ c := by
  have hcard : ((A.erase a).erase b).card ≥ 1 := by
    rw [card_erase_of_mem (mem_erase.2 ⟨Ne.symm hab, hb⟩), card_erase_of_mem ha]
    omega
  obtain ⟨c, hc⟩ := card_pos.1 (by omega : 0 < ((A.erase a).erase b).card)
  obtain ⟨hcb, hc'⟩ := mem_erase.1 hc
  obtain ⟨hca, hcA⟩ := mem_erase.1 hc'
  exact ⟨c, hcA, Ne.symm hca, Ne.symm hcb⟩

theorem exists_symmetric_of_card_cast_eq_zero (d : ℕ) : ∃ C : ℕ, ∀ (K V : Type) [Field K]
    [AddCommGroup V] [Module K V] (A : Finset (Fin d)) (a b : Fin d)
    (α : (Fin d → V) →ₘₗ[K] K) (r : ℕ), a ∈ A → b ∈ A → a ≠ b →
    ((2 : K) ≠ 0 ∨ (3 ≤ A.card ∧ A.card < d)) →
    (A.card : K) = 0 → IsSymmetricOn (A.erase a) ⇑α →
    PartitionRankLE (fun h => α h - α (h ∘ Equiv.swap a b)) r →
    ∃ α' : (Fin d → V) →ₘₗ[K] K, IsSymmetricOn A ⇑α' ∧
      PartitionRankLE (fun h => α h - α' h) (C * (1 + r) ^ C) := by
  have hq : ∀ q : Finset (Fin d) × Fin d × Fin d × Fin d, ∃ C : ℕ,
      IsUpperSet ((q.1 : Finset (Fin d)) : Set (Fin d)) → q.2.1 ≠ q.2.2.1 →
      q.2.1 ≠ q.2.2.2 → q.2.2.1 ≠ q.2.2.2 → q.2.1 ∈ q.1 → q.2.2.1 ∈ q.1 → q.2.2.2 ∈ q.1 →
      ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V], ((2 : K) ≠ 0 ∨ q.1ᶜ.Nonempty) →
      ∀ (α : (Fin d → V) →ₘₗ[K] K) (r : ℕ), IsSymmetricOn (q.1.erase q.2.1) ⇑α →
      PartitionRankLE (fun h => α h - α (h ∘ Equiv.swap q.2.1 q.2.2.1)) r →
      ∃ α' : (Fin d → V) →ₘₗ[K] K, IsSymmetricOn q.1 ⇑α' ∧
        PartitionRankLE (fun h => α h - α' h) (C * (1 + r) ^ C) := by
    intro q
    by_cases hq : IsUpperSet ((q.1 : Finset (Fin d)) : Set (Fin d)) ∧ q.2.1 ≠ q.2.2.1 ∧
      q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2 ∧ q.2.1 ∈ q.1 ∧ q.2.2.1 ∈ q.1 ∧ q.2.2.2 ∈ q.1
    · obtain ⟨hS, hab, hac, hbc, haS, hbS, hcS⟩ := hq
      obtain ⟨C, hC⟩ := exists_symmetric_of_swap_on hS hab hac hbc haS hbS hcS
      exact ⟨C, fun _ _ _ _ _ _ _ => hC⟩
    · exact ⟨0, fun h1 h2 h3 h4 h5 h6 h7 => absurd ⟨h1, h2, h3, h4, h5, h6, h7⟩ hq⟩
  choose Cq hCq using hq
  refine ⟨∑ q, Cq q, fun K V _ _ _ A a b α r haA hbA hab hK hcard hα hr => ?_⟩
  have hd : 2 ≤ d := by
    have h1 := a.isLt
    have h2 := b.isLt
    have h3 := Fin.val_injective.ne hab
    omega
  have h2A : 2 ≤ A.card := by
    have : ({a, b} : Finset (Fin d)) ⊆ A := by
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact haA
      · rw [mem_singleton.1 hx]; exact hbA
    have := card_le_card this
    rwa [card_pair hab] at this
  have h3A : 3 ≤ A.card := by
    rcases hK with hK | hK
    · by_contra h
      have h2 : A.card = 2 := by omega
      rw [h2] at hcard
      exact hK (by exact_mod_cast hcard)
    · exact hK.1
  obtain ⟨c, hcA, hac, hbc⟩ := exists_third_mem haA hbA hab h3A
  obtain ⟨e, he⟩ := exists_upper_set_perm A (by omega)
  let S := A.map e.toEmbedding
  have hmem : ∀ x, x ∈ A → e x ∈ S := fun x hx => mem_map_of_mem _ hx
  let β := compPerm α e
  have hβ : IsSymmetricOn (S.erase (e a)) ⇑β := by
    have := isSymmetricOn_comp_perm hα e
    have hmap : (A.erase a).map e.toEmbedding = S.erase (e a) := by
      rw [map_erase]
      rfl
    rw [hmap] at this
    exact this
  have hβr : PartitionRankLE (fun h => β h - β (h ∘ Equiv.swap (e a) (e b))) r := by
    have := partitionRankLE_comp_perm hd hr e
    refine partitionRankLE_congr this fun h => ?_
    show α (h ∘ e) - α ((h ∘ e) ∘ Equiv.swap a b) =
      α (h ∘ e) - α ((h ∘ Equiv.swap (e a) (e b)) ∘ e)
    congr 2
    funext x
    simp only [comp_apply]
    congr 1
    rw [Equiv.swap_apply_apply e a b]
    simp [Equiv.Perm.mul_apply]
  have hK' : (2 : K) ≠ 0 ∨ Sᶜ.Nonempty := by
    rcases hK with hK | hK
    · exact Or.inl hK
    · refine Or.inr ?_
      by_contra hn
      rw [not_nonempty_iff_eq_empty, compl_eq_empty_iff] at hn
      have : (A.map e.toEmbedding).card = (univ : Finset (Fin d)).card := congrArg Finset.card hn
      rw [card_map, card_univ, Fintype.card_fin] at this
      omega
  have hq := hCq (S, e a, e b, e c) he (fun h => hab (e.injective h))
    (fun h => hac (e.injective h)) (fun h => hbc (e.injective h)) (hmem a haA) (hmem b hbA)
    (hmem c hcA) K V hK' β r hβ hβr
  obtain ⟨β', hβ's, hβ'r⟩ := hq
  refine ⟨compPerm β' e.symm, ?_, ?_⟩
  · have := isSymmetricOn_comp_perm hβ's e.symm
    have hmap : S.map e.symm.toEmbedding = A := by
      simp only [S]
      exact Term.map_map_symm A e
    rw [hmap] at this
    exact this
  · have := partitionRankLE_comp_perm hd hβ'r e.symm
    refine partitionRankLE_mono hd (partitionRankLE_congr this fun h => ?_)
      (polyBound_mono (single_le_sum (f := Cq) (fun _ _ => Nat.zero_le _)
        (mem_univ (S, e a, e b, e c))) le_rfl)
    show α ((h ∘ e.symm) ∘ e) - β' (h ∘ e.symm) = α h - β' (h ∘ e.symm)
    congr 2
    funext x
    simp

theorem properModularTranspositionStep_of_charTwo {C : ℕ}
    (h2 : ProperCharTwoTranspositionStep d C) : ∃ C', ProperModularTranspositionStep d C' := by
  obtain ⟨C₁, hC₁⟩ := exists_symmetric_of_card_cast_eq_zero d
  refine ⟨C + C₁, fun K V _ _ _ A a b α r haA hbA hab hlt hcard hα hr => ?_⟩
  have hd : 2 ≤ d := by
    have h1 := a.isLt
    have h3 := b.isLt
    have h4 := Fin.val_injective.ne hab
    omega
  by_cases hK : (2 : K) = 0
  · obtain ⟨α', hs, hb⟩ := h2 K V A a b α r haA hbA hab hlt hK hcard hα hr
    exact ⟨α', hs, partitionRankLE_mono hd hb (polyBound_mono (by omega) le_rfl)⟩
  · obtain ⟨α', hs, hb⟩ := hC₁ K V A a b α r haA hbA hab (Or.inl hK) hcard hα hr
    exact ⟨α', hs, partitionRankLE_mono hd hb (polyBound_mono (by omega) le_rfl)⟩

end B0117
