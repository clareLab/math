module

public import B0117.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.UpperLower.Basic

@[expose] public section

namespace B0117

open B0055

open Finset Function

variable {d : ℕ}

theorem orderEmbOfFin_notMem_iff {S B : Finset (Fin d)} (hS : IsUpperSet (S : Set (Fin d)))
    {s : ℕ} (hB : B.card = s) (j : Fin s) :
    B.orderEmbOfFin hB j ∉ S ↔ j.val < (B \ S).card := by
  set e := B.orderEmbOfFin hB
  let P : Finset (Fin s) := univ.filter fun k => e k ∉ S
  have hP : P.card = (B \ S).card := by
    have hmap : P.map e.toEmbedding = B \ S := by
      ext x
      simp only [mem_map, mem_filter, mem_univ, true_and, mem_sdiff, P]
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact ⟨orderEmbOfFin_mem B hB k, hk⟩
      · rintro ⟨hxB, hxS⟩
        obtain ⟨k, rfl⟩ := (mem_iff_orderEmbOfFin hB x).1 hxB
        exact ⟨k, hxS, rfl⟩
    rw [← hmap, card_map]
  have hdown : ∀ k k' : Fin s, k ≤ k' → k' ∈ P → k ∈ P := by
    intro k k' hkk' hk'
    simp only [P, mem_filter, mem_univ, true_and] at hk' ⊢
    exact fun hk => hk' (hS (e.monotone hkk') hk)
  constructor
  · intro hj
    by_contra hlt
    have hjP : j ∈ P := by simp only [P, mem_filter, mem_univ, true_and]; exact hj
    have hsub : Iic j ⊆ P := fun k hk => hdown k j (mem_Iic.1 hk) hjP
    have := card_le_card hsub
    rw [Fin.card_Iic] at this
    omega
  · intro hj hjS
    have hsub : P ⊆ Iio j := by
      intro k hk
      rw [mem_Iio]
      by_contra hkj
      have := hdown j k (not_lt.1 hkj) hk
      simp only [P, mem_filter, mem_univ, true_and] at this
      exact this hjS
    have := card_le_card hsub
    rw [Fin.card_Iio] at this
    omega

theorem map_sdiff_of_fix {S B : Finset (Fin d)} {σ : Equiv.Perm (Fin d)}
    (hσ : ∀ x, x ∉ S → σ x = x) : B.map σ.toEmbedding \ S = B \ S := by
  ext x
  simp only [mem_sdiff, mem_map_equiv]
  constructor
  · rintro ⟨h1, h2⟩
    have e : σ.symm x = x := by rw [Equiv.symm_apply_eq]; exact (hσ x h2).symm
    rw [e] at h1
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have e : σ.symm x = x := by rw [Equiv.symm_apply_eq]; exact (hσ x h2).symm
    rw [e]
    exact ⟨h1, h2⟩

theorem orderEmbOfFin_eq_of_lt {S B C : Finset (Fin d)} (hS : IsUpperSet (S : Set (Fin d)))
    (hC : B \ S = C) {s : ℕ} (hB : B.card = s) (j : Fin s) (hj : j.val < C.card) :
    B.orderEmbOfFin hB j = C.orderEmbOfFin rfl ⟨j.val, hj⟩ := by
  subst hC
  have hps : (B \ S).card ≤ s := hB ▸ card_le_card sdiff_subset
  let f : Fin (B \ S).card → Fin d := fun k => B.orderEmbOfFin hB (Fin.castLE hps k)
  have hf : f = (B \ S).orderEmbOfFin rfl := by
    refine orderEmbOfFin_unique rfl (fun k => ?_) fun k k' hkk' => ?_
    · refine mem_sdiff.2 ⟨orderEmbOfFin_mem B hB _, ?_⟩
      exact (orderEmbOfFin_notMem_iff hS hB _).2 k.isLt
    · exact (B.orderEmbOfFin hB).strictMono hkk'
  have := congrFun hf ⟨j.val, hj⟩
  simp only [f] at this
  rw [← this]
  rfl

theorem exists_perm_orderEmbOfFin_map {S B : Finset (Fin d)}
    (hS : IsUpperSet (S : Set (Fin d))) {σ : Equiv.Perm (Fin d)} (hσ : ∀ x, x ∉ S → σ x = x)
    {s : ℕ} (hB : B.card = s) (hB' : (B.map σ.toEmbedding).card = s) :
    ∃ τ : Equiv.Perm (Fin s), (∀ j : Fin s, j.val < (B \ S).card → τ j = j) ∧
      ∀ j, (B.map σ.toEmbedding).orderEmbOfFin hB' j = σ (B.orderEmbOfFin hB (τ j)) := by
  obtain ⟨τ, hτ⟩ := exists_perm_comp_eq (e := fun j => σ (B.orderEmbOfFin hB j))
    ((B.map σ.toEmbedding).orderEmbOfFin hB').injective fun i => by
      rw [← mem_iff_orderEmbOfFin hB', mem_map_equiv, mem_iff_orderEmbOfFin hB]
      exact ⟨fun ⟨j, hj⟩ => ⟨j, by rw [← hj, Equiv.symm_apply_apply]⟩,
        fun ⟨j, hj⟩ => ⟨j, by rw [hj, Equiv.apply_symm_apply]⟩⟩
  refine ⟨τ, fun j hj => ?_, hτ⟩
  have e1 := orderEmbOfFin_eq_of_lt hS (map_sdiff_of_fix hσ) hB' j hj
  have e2 := orderEmbOfFin_eq_of_lt hS rfl hB j hj
  have hnS : B.orderEmbOfFin hB j ∉ S := (orderEmbOfFin_notMem_iff hS hB j).2 hj
  have key : σ (B.orderEmbOfFin hB (τ j)) = σ (B.orderEmbOfFin hB j) := by
    rw [← hτ, hσ _ hnS, e1, e2]
  exact (B.orderEmbOfFin hB).injective (σ.injective key)

theorem blockEval_map_perm_of_fix {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {S : Finset (Fin d)}
    (hS : IsUpperSet (S : Set (Fin d))) {σ : Equiv.Perm (Fin d)} (hσ : ∀ x, x ∉ S → σ x = x)
    {s : ℕ} {F : (Fin s → V) → K} {B : Finset (Fin d)}
    (hF : IsSymmetricOn (univ.filter fun j : Fin s => (B \ S).card ≤ j.val) F)
    (h : Fin d → V) :
    blockEval F (B.map σ.toEmbedding) h = blockEval F B (h ∘ σ) := by
  by_cases hB : B.card = s
  · have hB' : (B.map σ.toEmbedding).card = s := by rw [card_map, hB]
    obtain ⟨τ, hτ1, hτ2⟩ := exists_perm_orderEmbOfFin_map hS hσ hB hB'
    simp only [blockEval, hB, hB', ↓reduceDIte, comp_apply, hτ2]
    exact hF τ (fun j hj => hτ1 j (by simpa using hj)) fun j => h (σ (B.orderEmbOfFin hB j))
  · have hB' : (B.map σ.toEmbedding).card ≠ s := by rw [card_map]; exact hB
    simp only [blockEval, hB, hB', ↓reduceDIte]

end B0117
