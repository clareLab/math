module

public import B0117.ModularCase
public import B0117.PartialCocycleReduction
public import B0117.BlockRemoval

@[expose] public section

namespace B0117

open B0055

open Finset Function B0055.Statements

open scoped Classical

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {d : ℕ}

omit [Field K] [AddCommGroup V] [Module K V] in
theorem invariant_of_swap_on {S : Finset (Fin d)} {a b : Fin d} (hab : a ≠ b) (haS : a ∈ S)
    (hbS : b ∈ S) {f : (Fin d → V) → K}
    (hH : ∀ u : Equiv.Perm (Fin d), (∀ x, x ∉ S → u x = x) → u a = a → ∀ h, f (h ∘ u) = f h)
    (hτ : ∀ h, f (h ∘ Equiv.swap a b) = f h) (π : Equiv.Perm (Fin d))
    (hπS : ∀ x, x ∉ S → π x = x) (h : Fin d → V) : f (h ∘ π) = f h := by
  have hswap : ∀ i ∈ S, ∀ h, f (h ∘ Equiv.swap i a) = f h := by
    intro i hiS h
    by_cases hia : i = a
    · rw [hia, Equiv.swap_self]; rfl
    by_cases hib : i = b
    · rw [hib, Equiv.swap_comm]; exact hτ h
    have e : Equiv.swap i a = Equiv.swap b i * Equiv.swap a b * Equiv.swap b i :=
      (Equiv.swap_mul_swap_mul_swap hab (Ne.symm hia)).symm
    have hfix : (Equiv.swap b i) a = a :=
      Equiv.swap_apply_of_ne_of_ne hab (Ne.symm hia)
    have hbiS := fix_swap hbS hiS
    rw [e, comp_perm_mul, hH _ hbiS hfix, comp_perm_mul, hτ, hH _ hbiS hfix]
  have hπa : π a ∈ S := perm_mem_of_fix hπS haS
  have hπ : (Equiv.swap (π a) a * π) a = a := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  have e : π = Equiv.swap (π a) a * (Equiv.swap (π a) a * π) := by
    rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
  rw [e, comp_perm_mul, hH _ (fix_mul (fix_swap hπa haS) hπS) hπ, hswap _ hπa]

theorem exists_symmetric_of_swap_on {S : Finset (Fin d)} (hS : IsUpperSet (S : Set (Fin d)))
    {a b c : Fin d} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (haS : a ∈ S) (hbS : b ∈ S)
    (hcS : c ∈ S) : ∃ C : ℕ, ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V],
      ((2 : K) ≠ 0 ∨ Sᶜ.Nonempty) → ∀ (α : (Fin d → V) →ₘₗ[K] K) (r : ℕ),
      IsSymmetricOn (S.erase a) ⇑α →
      PartitionRankLE (fun h => α h - α (h ∘ Equiv.swap a b)) r →
      ∃ α' : (Fin d → V) →ₘₗ[K] K, IsSymmetricOn S ⇑α' ∧
        PartitionRankLE (fun h => α h - α' h) (C * (1 + r) ^ C) := by
  set w := d * (d + 1) ^ d
  set E := (3 ^ (2 ^ d)) ^ (d - 1)
  obtain ⟨C, hC⟩ := partial_cocycle_reduction hS hab hac hbc haS hbS hcS w
  set C₁ := C * (1 + (E + 1)) ^ C + (E + 1) * C
  set C₀ := 2 ^ d * (d - 1) * (E + 1) + 2 ^ d * (d - 1) + (E + 1)
  refine ⟨C₀ + C₁, fun K V _ _ _ hK α r hα hr => ?_⟩
  have hd : 2 ≤ d := by
    have h1 := a.isLt
    have h2 := b.isLt
    have h3 := Fin.val_injective.ne hab
    omega
  have hαm : IsMultilinearOn univ ⇑α := isMultilinearOn_univ α
  have hαi : ∀ u : Equiv.Perm (Fin d), (∀ x, x ∉ S → u x = x) → u a = a →
      ∀ h, α (h ∘ u) = α h := fun u huS hu h =>
    hα u (fun i hi => by
      by_cases hia : i = a
      · rw [hia, hu]
      · exact huS i fun h => hi (mem_erase.2 ⟨hia, h⟩)) h
  obtain ⟨ι, _, t, hc, ht, hTe⟩ := decompOn_of_partitionRankLE hr Set.univ
  have hexp : IsExpansion Set.univ (fun h => α h - α (h ∘ Equiv.swap a b)) w t :=
    ⟨fun k => ⟨(ht k).1, (ht k).2, weight_le (ht k).1.part⟩, hTe⟩
  obtain ⟨C₂, hC₂m, hC₂i, hC₂d, κ, _, t', hκ, ht', hno'⟩ :=
    exists_block_removal_levels haS hbS w (d - 1) hαm hαi t hexp
  have hno : ∀ k J, J ∈ (t' k).P → ¬S ⊆ J := fun k J hJ hSJ => by
    have h1 := hno' k J hJ hSJ
    have h2 := ((ht'.1 k).1.part.nonempty J hJ).card_pos
    omega
  have hβm : IsMultilinearOn univ fun h => α h - C₂ h := hαm.sub hC₂m
  have hβi : ∀ u : Equiv.Perm (Fin d), (∀ x, x ∉ S → u x = x) → u a = a →
      ∀ h, α (h ∘ u) - C₂ (h ∘ u) = α h - C₂ h := fun u huS hu h => by
    rw [hαi u huS hu, hC₂i u huS hu]
  have hTm : IsMultilinearOn univ
      fun h => (α h - C₂ h) - (α (h ∘ Equiv.swap a b) - C₂ (h ∘ Equiv.swap a b)) := by
    refine hβm.sub ?_
    have := hβm.comp_perm (Equiv.swap a b)
    rwa [map_univ_perm] at this
  have hT := isPartialCocycleForm_of_invariant hab hac hbc haS hbS hcS
    (B := fun h => α h - C₂ h) hβi
  obtain ⟨B, hBm, hBi, hBd, hTB⟩ := hC K V hK _ hTm hT t' ht' hno
  have hSm : IsMultilinearOn univ fun h => α h - C₂ h - B h := hβm.sub hBm
  have hsym : ∀ π : Equiv.Perm (Fin d), (∀ x, x ∉ S → π x = x) → ∀ h,
      α (h ∘ π) - C₂ (h ∘ π) - B (h ∘ π) = α h - C₂ h - B h := by
    refine invariant_of_swap_on (f := fun h => α h - C₂ h - B h) hab haS hbS
      (fun u huS hu h => ?_) (fun h => ?_)
    · show α (h ∘ u) - C₂ (h ∘ u) - B (h ∘ u) = α h - C₂ h - B h
      rw [hαi u huS hu, hC₂i u huS hu, hBi u huS hu]
    · have e := hTB h
      beta_reduce at e
      show α (h ∘ Equiv.swap a b) - C₂ (h ∘ Equiv.swap a b) - B (h ∘ Equiv.swap a b) =
        α h - C₂ h - B h
      linear_combination (-1 : K) * e
  refine ⟨hSm.toMultilinearMapUniv, fun π hπ h => ?_, ?_⟩
  · rw [IsMultilinearOn.toMultilinearMapUniv_apply, IsMultilinearOn.toMultilinearMapUniv_apply]
    exact hsym π hπ h
  have hι : Fintype.card ι + 1 ≤ 1 + r := by omega
  have hpow : (Fintype.card ι + 1) ^ E ≤ polyBound (E + 1) r :=
    (Nat.pow_le_pow_left hι E).trans (pow_le_polyBound r E)
  have hκ' : Fintype.card κ ≤ polyBound (E + 1) r := by
    have : Fintype.card κ + 1 ≤ (Fintype.card ι + 1) ^ E := hκ
    omega
  have hBr : polyBound C (Fintype.card κ) ≤ polyBound C₁ r :=
    (polyBound_mono le_rfl hκ').trans (polyBound_comp (C₂ := C) (le_refl _))
  have hC₂r : 2 ^ d * (d - 1) * (Fintype.card ι + 1) ^ E ≤ polyBound C₀ r :=
    (Nat.mul_le_mul_left _ hpow).trans
      (polyBound_mul (le_polyBound_const (2 ^ d * (d - 1)) r) (le_refl _))
  refine partitionRankLE_of_decompOn hd (((hC₂d.add hBd).congr fun h _ => ?_).mono ?_)
  · rw [IsMultilinearOn.toMultilinearMapUniv_apply]
    ring
  · exact polyBound_add hC₂r hBr

end B0117
