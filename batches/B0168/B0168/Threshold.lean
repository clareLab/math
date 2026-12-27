module

public import B0168.ShapeCount

@[expose] public section

universe u

namespace B0168

open Module Finset

variable {K : Type*} [Field K] {R : Type*} [CommRing R]

theorem finrank_le_prod_card {d : ℕ} {M : Fin (d + 1) → Type*} [∀ i, Fintype (M i)]
    (U : Submodule K ((∀ i, M i) → K)) : finrank K U ≤ ∏ i, Fintype.card (M i) := by
  have h := Submodule.finrank_le U
  rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_pi] at h

open scoped Classical in
theorem isCompressible_of_lt (f : R →+* K) {r : ℕ → R} (hr0 : r 0 = 0) (hr1 : r 1 = 1)
    (he : Function.Injective fun n => f (r n)) {d : ℕ} {M : Fin (d + 1) → Type u}
    [∀ i, Fintype (M i)] (p : Fin (d + 1) → ℕ) (U : Submodule K ((∀ i, M i) → K))
    (h : ∏ i, Fintype.card (M i) < finrank K U + ∏ i, (Fintype.card (M i) + 1 - p i)) :
    IsCompressible f U p := by
  have hU := finrank_le_prod_card U
  by_cases hq : ∃ i, Fintype.card (M i) < p i
  · obtain ⟨i, hi⟩ := hq
    rw [Finset.prod_eq_zero (f := fun i => Fintype.card (M i) + 1 - p i) (Finset.mem_univ i)
      (by omega), add_zero] at h
    omega
  push Not at hq
  by_cases h0 : ∃ i, p i = 0
  · obtain ⟨i, hi⟩ := h0
    exact isCompressible_of_eq_zero f U (hq 0) hi
  push Not at h0
  by_contra hp
  have hb : p ∈ shapeBox fun i => Fintype.card (M i) :=
    mem_shapeBox.2 fun i => ⟨Nat.one_le_iff_ne_zero.2 (h0 i), hq i⟩
  have hc := card_add_prod_le_of_notMem
    (S := {p ∈ shapeBox (fun i => Fintype.card (M i)) | IsCompressible f U p})
    (filter_subset _ _) (fun u hu v hv hvu => mem_filter.2 ⟨hv, (mem_filter.1 hu).2.mono hvu⟩)
    hb (fun hm => hp (mem_filter.1 hm).2)
  have hf := finrank_le_card_isCompressible f hr0 hr1 he U
  omega

theorem compressionThreshold :
    ∀ (K : Type) [Field K] [CharZero K] (d : ℕ) (M : Fin (d + 1) → Type) [∀ i, Fintype (M i)]
      (p : Fin (d + 1) → ℕ) (U : Submodule K ((∀ i, M i) → K)),
      ∏ i, Fintype.card (M i) < finrank K U + ∏ i, (Fintype.card (M i) + 1 - p i) →
      ∃ (σ : Fin (p 0) → M 0) (A : ∀ i : Fin d, Matrix (Fin (p i.succ)) (M i.succ) ℤ),
        Function.Injective σ ∧
        Function.Surjective ((compressN (Int.castRingHom K) σ A).comp U.subtype) := by
  intro K _ _ d M _ p U h
  exact isCompressible_of_lt (Int.castRingHom K) (r := fun n : ℕ => (n : ℤ)) Nat.cast_zero
    Nat.cast_one injective_intCast_natCast p U h

theorem compressionVolume_of (f : R →+* K) {r : ℕ → R} (hr0 : r 0 = 0) (hr1 : r 1 = 1)
    (he : Function.Injective fun n => f (r n)) {d : ℕ} {M : Fin (d + 1) → Type u}
    [∀ i, Fintype (M i)] (U : Submodule K ((∀ i, M i) → K)) (hU : 0 < finrank K U) :
    ∃ (p : Fin (d + 1) → ℕ) (σ : Fin (p 0) → M 0)
      (A : ∀ i : Fin d, Matrix (Fin (p i.succ)) (M i.succ) R),
      (∀ i, 1 ≤ p i) ∧ Function.Injective σ ∧
      Function.Surjective ((compressN f σ A).comp U.subtype) ∧
      finrank K U ≤ Nat.card {u : Fin (d + 1) → ℕ //
        (∀ i, 1 ≤ u i ∧ u i ≤ Fintype.card (M i)) ∧ ∏ i, u i ≤ ∏ i, p i} ∧
      (finrank K U : ℚ) ≤ (∏ i : Fin d, harmonic (Fintype.card (M i.succ))) * ∏ i, (p i : ℚ) := by
  classical
  have hf := finrank_le_card_isCompressible f hr0 hr1 he U
  obtain ⟨p, hp, hc, hq⟩ :=
    exists_mem_card_le_harmonic (filter_subset _ _) (card_pos.1 (hU.trans_le hf))
  obtain ⟨hpb, σ, A, hσ, hs⟩ := mem_filter.1 hp
  have he : #{u ∈ shapeBox (fun i => Fintype.card (M i)) | ∏ i, u i ≤ ∏ i, p i} =
      Nat.card {u : Fin (d + 1) → ℕ //
        (∀ i, 1 ≤ u i ∧ u i ≤ Fintype.card (M i)) ∧ ∏ i, u i ≤ ∏ i, p i} := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun u => by simp [mem_shapeBox])
  exact ⟨p, σ, A, fun i => (mem_shapeBox.1 hpb i).1, hσ, hs, (hf.trans hc).trans he.le,
    (Nat.cast_le.2 hf).trans hq⟩

theorem dyadicBoxCompression_of (f : R →+* K) {r : ℕ → R} (hr0 : r 0 = 0) (hr1 : r 1 = 1)
    (he : Function.Injective fun n => f (r n)) {t d : ℕ} {M : Fin (d + 1) → Type u}
    [∀ i, Fintype (M i)] (hM : ∀ i, Fintype.card (M i) ≤ 2 ^ t)
    (U : Submodule K ((∀ i, M i) → K)) (hU : 0 < finrank K U) :
    ∃ a : Fin (d + 1) → ℕ, (∀ i, a i ≤ t) ∧
      ∃ (σ : Fin (2 ^ a 0) → M 0) (A : ∀ i : Fin d, Matrix (Fin (2 ^ a i.succ)) (M i.succ) R),
        Function.Injective σ ∧ finrank K U ≤ 2 * (t + 1) ^ d * 2 ^ (∑ i, a i) ∧
        Function.Surjective ((compressN f (p := fun i => 2 ^ a i) σ A).comp U.subtype) := by
  classical
  have hf := finrank_le_card_isCompressible f hr0 hr1 he U
  obtain ⟨a, hat, hmem, hc⟩ := exists_pow_two_mem_card_le (q := fun i => Fintype.card (M i)) hM
    (filter_subset _ _)
    (fun u hu v hv hvu => mem_filter.2 ⟨hv, (mem_filter.1 hu).2.mono hvu⟩)
    (card_pos.1 (hU.trans_le hf))
  obtain ⟨σ, A, hσ, hs⟩ := (mem_filter.1 hmem).2
  exact ⟨a, hat, σ, A, hσ, hf.trans hc, hs⟩

theorem dyadicBoxCompression :
    ∀ (K : Type) [Field K] [CharZero K] (t d : ℕ) (M : Fin (d + 1) → Type)
      [∀ i, Fintype (M i)], (∀ i, Fintype.card (M i) ≤ 2 ^ t) →
      ∀ U : Submodule K ((∀ i, M i) → K), 0 < finrank K U →
      ∃ a : Fin (d + 1) → ℕ, (∀ i, a i ≤ t) ∧
        ∃ (σ : Fin (2 ^ a 0) → M 0)
          (A : ∀ i : Fin d, Matrix (Fin (2 ^ a i.succ)) (M i.succ) ℤ),
          Function.Injective σ ∧ finrank K U ≤ 2 * (t + 1) ^ d * 2 ^ (∑ i, a i) ∧
          Function.Surjective
            ((compressN (Int.castRingHom K) (p := fun i => 2 ^ a i) σ A).comp U.subtype) := by
  intro K _ _ t d M _ hM U hU
  exact dyadicBoxCompression_of (Int.castRingHom K) (r := fun n : ℕ => (n : ℤ)) Nat.cast_zero
    Nat.cast_one injective_intCast_natCast hM U hU

end B0168
