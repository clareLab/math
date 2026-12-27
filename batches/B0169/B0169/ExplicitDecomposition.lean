module

public import B0055.Main
public import B0169.ExplicitArithmetic
public import B0169.ExplicitSymmetrisation

@[expose] public section

namespace B0169

open Finset Function B0055

open scoped Classical

theorem exists_decomposition_explicit (d : ℕ) : ∀ w : ℕ, ∀ (K V : Type) [Field K]
    [AddCommGroup V] [Module K V] (o : Option ℕ), (∀ p ∈ o, CharP K p ∧ p.Prime) →
    ∀ (T : (Fin d → V) → K) (L : Finset (Module.Dual K V)) (ι : Type) [Fintype ι]
    (t : ι → Term K V d),
    IsMultilinearOn univ T → IsSymmetricOn univ T → InClass o univ T →
    IsExpansion (kernel L) T w t →
    (∀ a, ∀ B ∈ (t a).P, IsSymmetricOn B ((t a).f B) ∧ InClass o B ((t a).f B) ∧
      2 ≤ B.card) →
    ∃ (L' : Finset (Module.Dual K V)) (Λ : Type) (_ : Fintype Λ) (g : Λ → Form K V)
      (c : (Λ → ℕ) → K), L ⊆ L' ∧
      L'.card ≤ L.card + weightCount d w * roundFactor d *
        (Fintype.card ι + 1) ^ (roundExponent d ^ weightCount d w) ∧
      Fintype.card Λ ≤ weightCount d w * roundFactor d *
        (Fintype.card ι + 1) ^ (roundExponent d ^ weightCount d w) ∧
      (∀ x, 2 ≤ (g x).1 ∧ (g x).1 < d ∧ IsMultilinearOn univ (g x).2 ∧
        IsSymmetricOn univ (g x).2 ∧ InClass o univ (g x).2) ∧
      ∀ h, (∀ i, h i ∈ kernel L') →
        T h = ∑ μ ∈ Fintype.piFinset (fun _ : Λ => range (d + 1)),
          c μ * symmetrisedProduct g μ h := by
  intro w
  induction w with
  | zero =>
    intro K V _ _ _ o _ T L ι _ t _ _ _ ht _
    have hempty : IsEmpty ι := ⟨fun a => by
      obtain ⟨-, h2, hw⟩ := ht.1 a
      have := card_le_weight (t a).P
      omega⟩
    refine ⟨L, Empty, inferInstance, Empty.elim, fun _ => 0, subset_rfl, by simp, by simp,
      fun x => x.elim, fun h hh => ?_⟩
    rw [ht.2 h hh]
    simp
  | succ w ih =>
    intro K V _ _ _ o ho T L ι _ t hT hTs hTc ht hf
    by_cases hw : w + 1 ∈ partitionWeights d
    swap
    · have ht' : IsExpansion (kernel L) T w t := by
        refine ⟨fun a => ⟨(ht.1 a).1, (ht.1 a).2.1, ?_⟩, ht.2⟩
        have h1 := (ht.1 a).2.2
        have h2 : weight (t a).P ≠ w + 1 := fun he =>
          hw (he ▸ weight_mem_partitionWeights (ht.1 a).1.part (ht.1 a).2.1)
        omega
      rw [weightCount_succ_of_notMem hw]
      exact ih K V o ho T L ι t hT hTs hTc ht' hf
    rw [weightCount_succ_of_mem hw]
    set j := weightCount d w
    set N := Fintype.card ι with hN
    obtain ⟨Λ, _, g, c, κ₃, _, t₃, hΛ, hc₃, hg, ht₃⟩ :=
      exists_top_weight_reduction o (kernel L) (zero_mem_kernel _) hTs w t ht hf
    let T' : (Fin d → V) → K := fun h => T h - ∑ μ ∈ Fintype.piFinset (fun _ : Λ => range (d + 1)),
      c μ * symmetrisedProduct g μ h
    have hT' : IsMultilinearOn univ T' := hT.sub (IsMultilinearOn.sum _ fun μ _ =>
      (symmetrisedProduct_isMultilinearOn (fun x => (hg x).2.2.1) μ).const_mul (c μ))
    have hTs' : IsSymmetricOn univ T' := hTs.sub (IsSymmetricOn.sum _ fun μ _ =>
      IsSymmetricOn.const_mul (fun σ _ h =>
        symmetrisedProduct_comp_perm (fun x => (hg x).2.2.2.1) μ σ h) (c μ))
    have hTc' : InClass o univ T' := hTc.sub (InClass.sum _ fun μ _ =>
      InClass.const_mul (fun p hp => by
        obtain ⟨hchar, hprime⟩ := ho p hp
        have : Fact p.Prime := ⟨hprime⟩
        exact symmetrisedProduct_isClassicalOn
          (fun x => ⟨(hg x).2.2.2.1, (hg x).2.2.2.2 p hp, (hg x).1⟩) μ) (c μ))
    obtain ⟨κ₁, _, t₁, hc₁, ht₁, hs₁⟩ := symmetrise_all_blocks o (kernel L) hT' hTs' hTc' w t₃ ht₃
    obtain ⟨Ls, hLs, κ₂, _, e₂, hc₂, ht₂, hb₂⟩ := remove_singleton_blocks (kernel L) w t₁ ht₁
    rw [kernel_union] at ht₂
    have hf₂ : ∀ b, ∀ B ∈ (t₁ (e₂ b)).P, IsSymmetricOn B ((t₁ (e₂ b)).f B) ∧
        InClass o B ((t₁ (e₂ b)).f B) ∧ 2 ≤ B.card := fun b B hB =>
      ⟨(hs₁ B (e₂ b) hB).1, (hs₁ B (e₂ b) hB).2, hb₂ b B hB⟩
    obtain ⟨L₂, Λ', _, g', c', hL₂, hcL₂, hΛ', hg', hT'eq⟩ :=
      ih K V o ho T' (L ∪ Ls) κ₂ (fun b => t₁ (e₂ b)) hT' hTs' hTc' ht₂ hf₂
    obtain ⟨c'', hc''⟩ := merge_combination (d := d) g g' c c'
    have hu : (Fintype.card κ₁ + 1) ≤ (N + 1) ^ roundExponent d :=
      hc₁.trans (round_count_pow_le d N _ hc₃)
    have hu₂ : Fintype.card κ₂ + 1 ≤ (N + 1) ^ roundExponent d := by omega
    have hpow : (Fintype.card κ₂ + 1) ^ (roundExponent d ^ j) ≤
        (N + 1) ^ (roundExponent d ^ (j + 1)) := by
      calc (Fintype.card κ₂ + 1) ^ (roundExponent d ^ j)
          ≤ ((N + 1) ^ roundExponent d) ^ (roundExponent d ^ j) := Nat.pow_le_pow_left hu₂ _
        _ = (N + 1) ^ (roundExponent d ^ (j + 1)) := by rw [← pow_mul, pow_succ']
    have hbig : (N + 1) ^ roundExponent d ≤ (N + 1) ^ (roundExponent d ^ (j + 1)) :=
      Nat.pow_le_pow_right (by omega) (roundExponent_le_pow d j)
    have hone : N + 1 ≤ (N + 1) ^ roundExponent d := by
      calc N + 1 = (N + 1) ^ 1 := (pow_one _).symm
        _ ≤ (N + 1) ^ roundExponent d :=
          Nat.pow_le_pow_right (by omega) (one_le_roundExponent d)
    have hdf : d ≤ roundFactor d := by
      unfold roundFactor
      have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      nlinarith
    set X := (N + 1) ^ (roundExponent d ^ (j + 1))
    have hrec : j * roundFactor d * (Fintype.card κ₂ + 1) ^ (roundExponent d ^ j) ≤
        j * roundFactor d * X := Nat.mul_le_mul_left _ hpow
    have hsucc : (j + 1) * roundFactor d * X = j * roundFactor d * X + roundFactor d * X := by
      ring
    refine ⟨L₂, Λ ⊕ Λ', inferInstance, Sum.elim g g', c'', subset_union_left.trans hL₂, ?_, ?_,
      ?_, fun h hh => ?_⟩
    · have h1 : (L ∪ Ls).card ≤ L.card + Ls.card := card_union_le _ _
      have h2 : Ls.card ≤ roundFactor d * X := by
        calc Ls.card ≤ Fintype.card κ₁ * d := hLs
          _ ≤ X * roundFactor d := Nat.mul_le_mul (by omega) hdf
          _ = roundFactor d * X := mul_comm _ _
      rw [hsucc]
      omega
    · rw [Fintype.card_sum, hsucc]
      have h2 : Fintype.card Λ ≤ roundFactor d * X := by
        calc Fintype.card Λ ≤ (d + 1) * (N * 2 ^ d) := hΛ
          _ = roundFactor d * N := by unfold roundFactor; ring
          _ ≤ roundFactor d * X := Nat.mul_le_mul_left _ (by omega)
      omega
    · intro x
      cases x with
      | inl x => exact hg x
      | inr x => exact hg' x
    · have e1 : T h = ∑ μ ∈ Fintype.piFinset (fun _ : Λ => range (d + 1)),
          c μ * symmetrisedProduct g μ h + ∑ ν ∈ Fintype.piFinset (fun _ : Λ' => range (d + 1)),
          c' ν * symmetrisedProduct g' ν h := by
        have := hT'eq h hh
        simp only [T'] at this
        linear_combination this
      rw [e1, hc'' h]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext ξ
      simp only [Fintype.mem_piFinset]

theorem exists_decomposition_of_decompOn_explicit (d : ℕ) (K V : Type) [Field K]
    [AddCommGroup V] [Module K V] (o : Option ℕ) (ho : ∀ p ∈ o, CharP K p ∧ p.Prime)
    (T : (Fin d → V) → K) (L : Finset (Module.Dual K V)) (N : ℕ)
    (hT : IsMultilinearOn univ T) (hTs : IsSymmetricOn univ T) (hTc : InClass o univ T)
    (hTd : DecompOn (kernel L) univ T N) :
    ∃ (L' : Finset (Module.Dual K V)) (Λ : Type) (_ : Fintype Λ) (g : Λ → Form K V)
      (c : (Λ → ℕ) → K), L ⊆ L' ∧
      L'.card ≤ L.card + 2 ^ (2 * 4 ^ d) * (1 + N) ^ 2 ^ (2 * 4 ^ d) ∧
      Fintype.card Λ ≤ 2 ^ (2 * 4 ^ d) * (1 + N) ^ 2 ^ (2 * 4 ^ d) ∧
      (∀ x, 2 ≤ (g x).1 ∧ (g x).1 < d ∧ IsMultilinearOn univ (g x).2 ∧
        IsSymmetricOn univ (g x).2 ∧ InClass o univ (g x).2) ∧
      ∀ h, (∀ i, h i ∈ kernel L') →
        T h = ∑ μ ∈ Fintype.piFinset (fun _ : Λ => range (d + 1)),
          c μ * symmetrisedProduct g μ h := by
  obtain ⟨ι, _, t, hcard, hvt, heq⟩ := hTd
  have hexp : IsExpansion (kernel L) T (d * (d + 1) ^ d) t :=
    ⟨fun a => ⟨(hvt a).1, (hvt a).2, weight_le (hvt a).1.part⟩, heq⟩
  obtain ⟨κ₁, _, t₁, hc₁, ht₁, hs₁⟩ := symmetrise_all_blocks o (kernel L) hT hTs hTc _ t hexp
  obtain ⟨Ls, hLs, κ₂, _, e₂, hc₂, ht₂, hb₂⟩ := remove_singleton_blocks (kernel L) _ t₁ ht₁
  rw [kernel_union] at ht₂
  have hf₂ : ∀ b, ∀ B ∈ (t₁ (e₂ b)).P, IsSymmetricOn B ((t₁ (e₂ b)).f B) ∧
      InClass o B ((t₁ (e₂ b)).f B) ∧ 2 ≤ B.card := fun b B hB =>
    ⟨(hs₁ B (e₂ b) hB).1, (hs₁ B (e₂ b) hB).2, hb₂ b B hB⟩
  obtain ⟨L', Λ, _, g, c, hLL', hL', hΛ, hg, hTeq⟩ := exists_decomposition_explicit d _ K V o ho T
    (L ∪ Ls) κ₂ (fun b => t₁ (e₂ b)) hT hTs hTc ht₂ hf₂
  set ρ := weightCount d (d * (d + 1) ^ d)
  have hρ : ρ + 1 ≤ 2 ^ (d - 1) := weightCount_add_one_le d _
  set C := 2 ^ (2 * 4 ^ d)
  have hE := explicit_exponent_le d ρ hρ
  have hF := explicit_factor_le d ρ hρ
  have hN : Fintype.card ι + 1 ≤ 1 + N := by omega
  have hκ₂ : Fintype.card κ₂ + 1 ≤ (1 + N) ^ (3 ^ (2 ^ d)) :=
    (Nat.add_le_add_right hc₂ 1).trans (hc₁.trans (Nat.pow_le_pow_left hN _))
  have hpow : (Fintype.card κ₂ + 1) ^ (roundExponent d ^ ρ) ≤ (1 + N) ^ C := by
    calc (Fintype.card κ₂ + 1) ^ (roundExponent d ^ ρ)
        ≤ ((1 + N) ^ (3 ^ (2 ^ d))) ^ (roundExponent d ^ ρ) := Nat.pow_le_pow_left hκ₂ _
      _ = (1 + N) ^ (3 ^ (2 ^ d) * roundExponent d ^ ρ) := by rw [← pow_mul]
      _ ≤ (1 + N) ^ C := Nat.pow_le_pow_right (by omega) hE
  have hs : (1 + N) ^ (3 ^ (2 ^ d)) ≤ (1 + N) ^ C := by
    refine Nat.pow_le_pow_right (by omega) (le_trans ?_ hE)
    exact Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (one_le_roundExponent d))
  have hlab : ρ * roundFactor d * (Fintype.card κ₂ + 1) ^ (roundExponent d ^ ρ) ≤
      ρ * roundFactor d * (1 + N) ^ C := Nat.mul_le_mul_left _ hpow
  have hLs' : Ls.card ≤ d * (1 + N) ^ C := by
    calc Ls.card ≤ Fintype.card κ₁ * d := hLs
      _ ≤ (1 + N) ^ C * d := Nat.mul_le_mul_right _ (by
          have := hc₁.trans (Nat.pow_le_pow_left hN _)
          omega)
      _ = d * (1 + N) ^ C := mul_comm _ _
  have hsum : d * (1 + N) ^ C + ρ * roundFactor d * (1 + N) ^ C ≤ C * (1 + N) ^ C := by
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ hF
  refine ⟨L', Λ, inferInstance, g, c, subset_union_left.trans hLL', ?_, ?_, hg, hTeq⟩
  · have h1 : (L ∪ Ls).card ≤ L.card + Ls.card := card_union_le _ _
    omega
  · have : ρ * roundFactor d * (1 + N) ^ C ≤ C * (1 + N) ^ C := by omega
    omega

end B0169
