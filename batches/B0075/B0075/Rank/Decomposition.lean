module

public import B0075.Rank.BlockReduction
public import B0075.Rank.Classical
public import B0075.Rank.Bounds
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.GCongr

@[expose] public section

namespace B0075

open Finset Function

open scoped Classical

section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {d : ℕ}

def kernel (L : Finset (Module.Dual K V)) : Set V := {v | ∀ ℓ ∈ L, ℓ v = 0}

theorem zero_mem_kernel (L : Finset (Module.Dual K V)) : (0 : V) ∈ kernel L :=
  fun ℓ _ => map_zero ℓ

theorem kernel_union (L L₁ : Finset (Module.Dual K V)) :
    {v | v ∈ kernel L ∧ ∀ ℓ ∈ L₁, ℓ v = 0} = kernel (L ∪ L₁) := by
  ext v
  constructor
  · rintro ⟨h1, h2⟩ ℓ hℓ
    rcases mem_union.1 hℓ with hℓ | hℓ
    exacts [h1 ℓ hℓ, h2 ℓ hℓ]
  · intro h
    exact ⟨fun ℓ hℓ => h ℓ (mem_union_left _ hℓ), fun ℓ hℓ => h ℓ (mem_union_right _ hℓ)⟩

theorem kernel_anti {L L' : Finset (Module.Dual K V)} (h : L ⊆ L') : kernel L' ⊆ kernel L :=
  fun _ hv ℓ hℓ => hv ℓ (h hℓ)

omit [Field K] [AddCommGroup V] [Module K V] in
theorem card_le_weight (P : Finset (Finset (Fin d))) : P.card ≤ weight P := by
  unfold weight
  rw [card_eq_sum_ones]
  exact sum_le_sum fun B _ => Nat.one_le_pow _ _ (by omega)

omit [AddCommGroup V] [Module K V] in
theorem exists_sum_symmetrisedProduct_add {Λ Λ' : Type} [Fintype Λ] [Fintype Λ'] (g : Λ → Form K V)
    (g' : Λ' → Form K V) (c : (Λ → ℕ) → K) (c' : (Λ' → ℕ) → K) :
    ∃ c'' : (Λ ⊕ Λ' → ℕ) → K, ∀ h : Fin d → V,
      ∑ μ ∈ Fintype.piFinset (fun _ : Λ => range (d + 1)), c μ * symmetrisedProduct g μ h +
      ∑ ν ∈ Fintype.piFinset (fun _ : Λ' => range (d + 1)), c' ν * symmetrisedProduct g' ν h =
      ∑ ξ ∈ Fintype.piFinset (fun _ : Λ ⊕ Λ' => range (d + 1)),
        c'' ξ * symmetrisedProduct (Sum.elim g g') ξ h := by
  refine ⟨fun ξ => (if ξ ∘ Sum.inr = 0 then c (ξ ∘ Sum.inl) else 0) +
    (if ξ ∘ Sum.inl = 0 then c' (ξ ∘ Sum.inr) else 0), fun h => ?_⟩
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  congr 1
  · symm
    refine Finset.sum_nbij' (fun ξ => ξ ∘ Sum.inl) (fun μ => Sum.elim μ 0) ?_ ?_ ?_ ?_ ?_
    · intro ξ hξ
      exact Fintype.mem_piFinset.2 fun x => Fintype.mem_piFinset.1 (mem_filter.1 hξ).1 (Sum.inl x)
    · intro μ hμ
      refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun x => ?_, rfl⟩
      cases x with
      | inl x => exact Fintype.mem_piFinset.1 hμ x
      | inr x => simp
    · intro ξ hξ
      funext x
      cases x with
      | inl x => rfl
      | inr x => exact (congrFun (mem_filter.1 hξ).2 x).symm
    · intro μ _; rfl
    · intro ξ hξ
      have hξ' : Sum.elim (ξ ∘ Sum.inl) 0 = ξ := by
        funext x
        cases x with
        | inl x => rfl
        | inr x => exact (congrFun (mem_filter.1 hξ).2 x).symm
      rw [show symmetrisedProduct (Sum.elim g g') ξ =
        symmetrisedProduct (Sum.elim g g') (Sum.elim (ξ ∘ Sum.inl) 0) by rw [hξ'],
        symmetrisedProduct_inl]
  · symm
    refine Finset.sum_nbij' (fun ξ => ξ ∘ Sum.inr) (fun ν => Sum.elim (0 : Λ → ℕ) ν)
      ?_ ?_ ?_ ?_ ?_
    · intro ξ hξ
      exact Fintype.mem_piFinset.2 fun x => Fintype.mem_piFinset.1 (mem_filter.1 hξ).1 (Sum.inr x)
    · intro ν hν
      refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun x => ?_, rfl⟩
      cases x with
      | inl x => simp
      | inr x => exact Fintype.mem_piFinset.1 hν x
    · intro ξ hξ
      funext x
      cases x with
      | inl x => exact (congrFun (mem_filter.1 hξ).2 x).symm
      | inr x => rfl
    · intro ν _; rfl
    · intro ξ hξ
      have hξ' : Sum.elim (0 : Λ → ℕ) (ξ ∘ Sum.inr) = ξ := by
        funext x
        cases x with
        | inl x => exact (congrFun (mem_filter.1 hξ).2 x).symm
        | inr x => rfl
      rw [show symmetrisedProduct (Sum.elim g g') ξ =
        symmetrisedProduct (Sum.elim g g') (Sum.elim (0 : Λ → ℕ) (ξ ∘ Sum.inr)) by rw [hξ'],
        symmetrisedProduct_inr]

end

def decompositionBound (d : ℕ) : ℕ := 2 ^ d * Nat.factorial d * 2 ^ (2 ^ d) * 2 ^ d * 2 + d + 3

theorem reduction_bound (d N : ℕ) :
    N + N * 2 ^ d * (Nat.factorial d * 2 ^ (2 ^ d) * (2 * N + 1) ^ d * (2 * N)) ≤
      polyBound (decompositionBound d) N := by
  set D := 2 ^ d * Nat.factorial d * 2 ^ (2 ^ d) * 2 ^ d * 2
  have hX : N ≤ 1 + N := by omega
  have h1 : (2 * N + 1) ^ d ≤ 2 ^ d * (1 + N) ^ d := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) d
  have h2 : 2 * N ≤ 2 * (1 + N) := by omega
  have key : N * 2 ^ d * (Nat.factorial d * 2 ^ (2 ^ d) * (2 * N + 1) ^ d * (2 * N)) ≤
      D * (1 + N) ^ (d + 2) := by
    calc N * 2 ^ d * (Nat.factorial d * 2 ^ (2 ^ d) * (2 * N + 1) ^ d * (2 * N)) ≤
          (1 + N) * 2 ^ d * (Nat.factorial d * 2 ^ (2 ^ d) * (2 ^ d * (1 + N) ^ d) *
            (2 * (1 + N))) := by gcongr
      _ = D * (1 + N) ^ (d + 2) := by simp only [D]; ring
  have h3 : N ≤ (1 + N) ^ (d + 2) :=
    hX.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < 1 + N) (by omega : 1 ≤ d + 2))
  unfold polyBound decompositionBound
  calc N + N * 2 ^ d * (Nat.factorial d * 2 ^ (2 ^ d) * (2 * N + 1) ^ d * (2 * N)) ≤
        (D + 1) * (1 + N) ^ (d + 2) := by nlinarith
    _ ≤ (D + d + 3) * (1 + N) ^ (D + d + 3) :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))

theorem exists_decomposition (d : ℕ) : ∀ w : ℕ, ∃ C : ℕ, ∀ (K V : Type) [Field K] [AddCommGroup V]
    [Module K V] (o : Option ℕ), (∀ p ∈ o, CharP K p ∧ p.Prime) → ∀ (T : (Fin d → V) → K)
    (L : Finset (Module.Dual K V)) (ι : Type) [Fintype ι] (t : ι → Term K V d),
    IsMultilinearOn univ T → IsSymmetricOn univ T → IsClassicalOnChar o univ T →
    IsExpansion (kernel L) T w t →
    ∃ (L' : Finset (Module.Dual K V)) (Λ : Type) (_ : Fintype Λ) (g : Λ → Form K V)
      (c : (Λ → ℕ) → K), L ⊆ L' ∧ L'.card ≤ L.card + polyBound C (Fintype.card ι) ∧
      Fintype.card Λ ≤ polyBound C (Fintype.card ι) ∧
      (∀ x, 2 ≤ (g x).1 ∧ (g x).1 < d ∧ IsMultilinearOn univ (g x).2 ∧
        IsSymmetricOn univ (g x).2 ∧ IsClassicalOnChar o univ (g x).2) ∧
      ∀ h, (∀ i, h i ∈ kernel L') →
        T h = ∑ μ ∈ Fintype.piFinset (fun _ : Λ => range (d + 1)),
          c μ * symmetrisedProduct g μ h := by
  intro w
  induction w with
  | zero =>
    refine ⟨0, fun K V _ _ _ o _ T L ι _ t _ _ _ ht => ?_⟩
    have hempty : IsEmpty ι := ⟨fun a => by
      obtain ⟨-, h2, hw⟩ := ht.1 a
      have := card_le_weight (t a).P
      omega⟩
    refine ⟨L, Empty, inferInstance, Empty.elim, fun _ => 0, subset_rfl, by simp [polyBound],
      by simp [polyBound], fun x => x.elim, fun h hh => ?_⟩
    rw [ht.2 h hh]
    simp
  | succ w ih =>
    obtain ⟨Cw, hCw⟩ := ih
    let E := (3 ^ (2 ^ d)) ^ (d + 1)
    let C₁ := E + 1
    let A := decompositionBound d
    let C₂ := C₁ * d + C₁ + d
    let C₃ := A * (1 + C₁) ^ A + C₁ * A
    let C₄ := Cw * (1 + C₃) ^ Cw + C₃ * Cw
    let C₅ := C₁ * ((d + 1) * 2 ^ d) + C₁ + (d + 1) * 2 ^ d
    refine ⟨C₂ + C₄ + C₅, fun K V _ _ _ o ho T L ι _ t hT hTs hTc ht => ?_⟩
    set N := Fintype.card ι with hN
    obtain ⟨κ₁, _, t₁, hc₁, ht₁, hs₁⟩ :=
      symmetrise_blocks o (kernel L) hT hTs hTc (w + 1) (d + 1) t ht
    obtain ⟨Ls, hLs, κ₂, _, e₂, hc₂, ht₂, hb₂⟩ := remove_singleton_blocks (kernel L) (w + 1) t₁ ht₁
    rw [kernel_union] at ht₂
    have hf₂ : ∀ b, ∀ B ∈ (t₁ (e₂ b)).P, IsSymmetricOn B ((t₁ (e₂ b)).f B) ∧
        IsClassicalOnChar o B ((t₁ (e₂ b)).f B) ∧ 2 ≤ B.card := fun b B hB =>
      ⟨(hs₁ B (by omega) (e₂ b) hB).1, (hs₁ B (by omega) (e₂ b) hB).2, hb₂ b B hB⟩
    obtain ⟨Λ, _, g, c, κ₃, _, t₃, hΛ, hc₃, hg, ht₃⟩ :=
      exists_top_weight_reduction o (kernel (L ∪ Ls)) (zero_mem_kernel _) hTs w
        (fun b => t₁ (e₂ b)) ht₂ hf₂
    let T' : (Fin d → V) → K := fun h => T h - ∑ μ ∈ Fintype.piFinset (fun _ : Λ => range (d + 1)),
      c μ * symmetrisedProduct g μ h
    have hT' : IsMultilinearOn univ T' := hT.sub (IsMultilinearOn.sum _ fun μ _ =>
      (symmetrisedProduct_isMultilinearOn (fun x => (hg x).2.2.1) μ).const_mul (c μ))
    have hTs' : IsSymmetricOn univ T' := hTs.sub (IsSymmetricOn.sum _ fun μ _ =>
      IsSymmetricOn.const_mul (fun σ _ h =>
        symmetrisedProduct_comp_perm (fun x => (hg x).2.2.2.1) μ σ h) (c μ))
    have hTc' : IsClassicalOnChar o univ T' := hTc.sub (IsClassicalOnChar.sum _ fun μ _ =>
      IsClassicalOnChar.const_mul (fun p hp => by
        obtain ⟨hchar, hprime⟩ := ho p hp
        have : Fact p.Prime := ⟨hprime⟩
        exact symmetrisedProduct_isClassicalOn
          (fun x => ⟨(hg x).2.2.2.1, (hg x).2.2.2.2 p hp, (hg x).1⟩) μ) (c μ))
    obtain ⟨L₂, Λ', _, g', c', hL₂, hcL₂, hΛ', hg', hT'eq⟩ :=
      hCw K V o ho T' (L ∪ Ls) κ₃ t₃ hT' hTs' hTc' ht₃
    obtain ⟨c'', hc''⟩ := exists_sum_symmetrisedProduct_add (d := d) g g' c c'
    have hN₁ : Fintype.card κ₁ ≤ polyBound C₁ N := by
      have := pow_le_polyBound N ((3 ^ (2 ^ d)) ^ (d + 1))
      rw [add_comm 1 N] at this
      exact (Nat.lt_of_succ_le hc₁).le.trans this
    have hN₂ : Fintype.card κ₂ ≤ polyBound C₁ N := hc₂.trans hN₁
    have hLs' : Ls.card ≤ polyBound C₂ N :=
      hLs.trans ((Nat.mul_le_mul_right d hN₁).trans (polyBound_mul le_rfl (le_polyBound_const d N)))
    have hN₃ : Fintype.card κ₃ ≤ polyBound C₃ N :=
      (hc₃.trans (reduction_bound d _)).trans
        ((polyBound_mono le_rfl hN₂).trans (polyBound_comp le_rfl))
    have hW : polyBound Cw (Fintype.card κ₃) ≤ polyBound C₄ N :=
      (polyBound_mono le_rfl hN₃).trans (polyBound_comp le_rfl)
    have hΛb : Fintype.card Λ ≤ polyBound C₅ N := by
      calc Fintype.card Λ ≤ (d + 1) * (Fintype.card κ₂ * 2 ^ d) := hΛ
        _ = Fintype.card κ₂ * ((d + 1) * 2 ^ d) := by ring
        _ ≤ polyBound C₅ N := polyBound_mul hN₂ (le_polyBound_const _ N)
    refine ⟨L₂, Λ ⊕ Λ', inferInstance, Sum.elim g g', c'', subset_union_left.trans hL₂, ?_, ?_,
      ?_, fun h hh => ?_⟩
    · have h1 : (L ∪ Ls).card ≤ L.card + Ls.card := card_union_le _ _
      have h2 : polyBound C₂ N + polyBound C₄ N ≤ polyBound (C₂ + C₄) N :=
        polyBound_add le_rfl le_rfl
      have h3 : polyBound (C₂ + C₄) N ≤ polyBound (C₂ + C₄ + C₅) N :=
        polyBound_mono (by omega) le_rfl
      omega
    · rw [Fintype.card_sum]
      have h2 : polyBound C₅ N + polyBound C₄ N ≤ polyBound (C₅ + C₄) N :=
        polyBound_add le_rfl le_rfl
      have h3 : polyBound (C₅ + C₄) N ≤ polyBound (C₂ + C₄ + C₅) N :=
        polyBound_mono (by omega) le_rfl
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

theorem exists_decomposition_of_decompOn (d : ℕ) : ∃ C : ℕ, ∀ (K V : Type) [Field K]
    [AddCommGroup V] [Module K V] (o : Option ℕ), (∀ p ∈ o, CharP K p ∧ p.Prime) →
    ∀ (T : (Fin d → V) → K) (L : Finset (Module.Dual K V)) (N : ℕ),
    IsMultilinearOn univ T → IsSymmetricOn univ T → IsClassicalOnChar o univ T →
    DecompOn (kernel L) univ T N →
    ∃ (L' : Finset (Module.Dual K V)) (Λ : Type) (_ : Fintype Λ) (g : Λ → Form K V)
      (c : (Λ → ℕ) → K), L ⊆ L' ∧ L'.card ≤ L.card + polyBound C N ∧
      Fintype.card Λ ≤ polyBound C N ∧
      (∀ x, 2 ≤ (g x).1 ∧ (g x).1 < d ∧ IsMultilinearOn univ (g x).2 ∧
        IsSymmetricOn univ (g x).2 ∧ IsClassicalOnChar o univ (g x).2) ∧
      ∀ h, (∀ i, h i ∈ kernel L') →
        T h = ∑ μ ∈ Fintype.piFinset (fun _ : Λ => range (d + 1)),
          c μ * symmetrisedProduct g μ h := by
  obtain ⟨C, hC⟩ := exists_decomposition d (d * (d + 1) ^ d)
  refine ⟨C, fun K V _ _ _ o ho T L N hTm hTs hTc hT => ?_⟩
  obtain ⟨ι, _, t, hcard, hvt, heq⟩ := hT
  have hexp : IsExpansion (kernel L) T (d * (d + 1) ^ d) t :=
    ⟨fun a => ⟨(hvt a).1, (hvt a).2, weight_le (hvt a).1.part⟩, heq⟩
  obtain ⟨L', Λ, hΛ, g, c, hLL', hL', hcardΛ, hg, hTeq⟩ := hC K V o ho T L ι t hTm hTs hTc hexp
  have hb : polyBound C (Fintype.card ι) ≤ polyBound C N := polyBound_mono le_rfl hcard
  exact ⟨L', Λ, hΛ, g, c, hLL', hL'.trans (by omega), hcardΛ.trans hb, hg, hTeq⟩

end B0075
