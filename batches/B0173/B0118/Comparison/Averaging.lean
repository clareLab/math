module

public import B0118.SwapEnergy.PartialTrace
public import B0118.Representation.RegularRepresentation

@[expose] public section

namespace B0118

open Finset Matrix

noncomputable section

variable {n p : ℕ}

theorem sum_sum_eq_two_mul_interchangeEnergy (u : Matrix (Fin n) (Fin n) ℝ) (hu : u.IsSymm)
    (ψ : (Fin n → Fin p) → ℂ) :
    ∑ i, ∑ j, u i j * swapEnergy p ψ i j = 2 * interchangeEnergy p u ψ := by
  have hf : ∀ i j, u i j * swapEnergy p ψ i j =
      (if i < j then u i j * swapEnergy p ψ i j else 0) +
        (if j < i then u j i * swapEnergy p ψ j i else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · rw [ite_eq_left h, ite_eq_right (not_lt_of_gt h), add_zero]
    · subst h
      simp [swapEnergy_self]
    · rw [ite_eq_right (not_lt_of_gt h), ite_eq_left h, zero_add, hu.apply i j,
        swapEnergy_comm ψ j i]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hf i j]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => if j < i then u j i * swapEnergy p ψ j i else 0)]
  unfold interchangeEnergy
  ring

theorem interchangeEnergy_smul_sub (c : ℝ) (w v : Matrix (Fin n) (Fin n) ℝ)
    (ψ : (Fin n → Fin p) → ℂ) :
    interchangeEnergy p (c • w - v) ψ = c * interchangeEnergy p w ψ - interchangeEnergy p v ψ := by
  simp only [interchangeEnergy, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · simp

theorem exists_nearest (hn : 2 ≤ n) (d : Fin n → Fin n → ℝ) :
    ∃ z : Fin n → Fin n, ∀ x, z x ≠ x ∧ ∀ y, y ≠ x → d x (z x) ≤ d x y := by
  have h : ∀ x : Fin n, ∃ z, z ≠ x ∧ ∀ y, y ≠ x → d x z ≤ d x y := by
    intro x
    have hne : (univ.erase x).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (mem_univ x), Finset.card_univ,
        Fintype.card_fin]
      omega
    obtain ⟨z, hz, hmin⟩ := Finset.exists_min_image (univ.erase x) (d x) hne
    exact ⟨z, Finset.ne_of_mem_erase hz, fun y hy => hmin y (Finset.mem_erase.2 ⟨hy, mem_univ y⟩)⟩
  choose z hz using h
  exact ⟨z, hz⟩

theorem pow_mul_sq_le_sum (ψ : (Fin n → Fin p) → ℂ) {x y z : Fin n} (_hxy : x ≠ y)
    (hzx : z ≠ x) (hzy : z ≠ y) :
    (2 : ℝ) ^ n * (mergeMultiplicity (Fin n) p / 2 *
        (Real.sqrt (swapEnergy p ψ x z) - Real.sqrt (swapEnergy p ψ y z)) ^ 2) ≤
      8 * ∑ S ∈ univ.powerset.filter (fun S => x ∉ S ∧ y ∉ S),
        frobeniusSq (sqrtReducedDensity ψ S x - sqrtReducedDensity ψ S y) := by
  set a := (mergeMultiplicity (Fin n) p : ℝ) / 2 *
    (Real.sqrt (swapEnergy p ψ x z) - Real.sqrt (swapEnergy p ψ y z)) ^ 2 with ha
  have ha0 : 0 ≤ a := by positivity
  set R : Finset (Fin n) := univ \ {x, y, z} with hR
  have hxR : x ∉ R := by simp [hR]
  have hyR : y ∉ R := by simp [hR]
  have hzR : z ∉ R := by simp [hR]
  have hcard : n ≤ R.card + 3 := by
    have h1 := Finset.card_le_card_sdiff_add_card (s := (univ : Finset (Fin n))) (t := {x, y, z})
    have h2 : ({x, y, z} : Finset (Fin n)).card ≤ 3 := Finset.card_le_three
    rw [Finset.card_univ, Fintype.card_fin, ← hR] at h1
    omega
  have h2 : (2 : ℝ) ^ n ≤ 8 * 2 ^ R.card := by
    calc (2 : ℝ) ^ n ≤ 2 ^ (R.card + 3) := pow_le_pow_right₀ one_le_two hcard
      _ = 8 * 2 ^ R.card := by ring
  have hT : ∀ T ∈ R.powerset, a ≤
      frobeniusSq (sqrtReducedDensity ψ (insert z T) x - sqrtReducedDensity ψ (insert z T) y) := by
    intro T hT
    have hTR : T ⊆ R := Finset.mem_powerset.mp hT
    have hxS : x ∉ insert z T := by
      rw [Finset.mem_insert, not_or]
      exact ⟨hzx.symm, fun h => hxR (hTR h)⟩
    have hyS : y ∉ insert z T := by
      rw [Finset.mem_insert, not_or]
      exact ⟨hzy.symm, fun h => hyR (hTR h)⟩
    exact sq_sqrt_swapEnergy_sub_le ψ (insert z T) hxS hyS (Finset.mem_insert_self z T)
  have hsum : (2 : ℝ) ^ R.card * a ≤ ∑ T ∈ R.powerset,
      frobeniusSq (sqrtReducedDensity ψ (insert z T) x - sqrtReducedDensity ψ (insert z T) y) := by
    have h := Finset.sum_le_sum hT
    rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul] at h
    exact_mod_cast h
  have hinj : Set.InjOn (insert z) (R.powerset : Set (Finset (Fin n))) := by
    intro T₁ h₁ T₂ h₂ h
    have hz₁ : z ∉ T₁ := fun hz => hzR (Finset.mem_powerset.mp h₁ hz)
    have hz₂ : z ∉ T₂ := fun hz => hzR (Finset.mem_powerset.mp h₂ hz)
    rw [← Finset.erase_insert hz₁, ← Finset.erase_insert hz₂]
    exact congrArg (fun S => Finset.erase S z) h
  have himage := Finset.sum_image (f := fun S =>
      frobeniusSq (sqrtReducedDensity ψ S x - sqrtReducedDensity ψ S y)) hinj
  have hsub : R.powerset.image (insert z) ⊆
      univ.powerset.filter (fun S => x ∉ S ∧ y ∉ S) := by
    intro S hS
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS
    have hTR : T ⊆ R := Finset.mem_powerset.mp hT
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_, ?_⟩
    · rw [Finset.mem_insert, not_or]
      exact ⟨hzx.symm, fun h => hxR (hTR h)⟩
    · rw [Finset.mem_insert, not_or]
      exact ⟨hzy.symm, fun h => hyR (hTR h)⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun S _ _ => frobeniusSq_nonneg (sqrtReducedDensity ψ S x - sqrtReducedDensity ψ S y))
  rw [himage] at hle
  calc (2 : ℝ) ^ n * a ≤ 8 * 2 ^ R.card * a := mul_le_mul_of_nonneg_right h2 ha0
    _ = 8 * (2 ^ R.card * a) := by ring
    _ ≤ _ := by linarith

end

end B0118
