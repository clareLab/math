module

public import B0208.Overlap.Matching

@[expose] public section

namespace B0208

open Finset Matrix Equiv B0077 B0208

variable {n r : ℕ}

theorem sum_card_rowMovedSet_le {ι : Fin r × Fin r → Fin n} (hι : Function.Injective ι)
    (π : Perm (Fin n)) : ∑ i, (rowMovedSet ι π i).card ≤ (movedSet π).card := by
  have h1 : ∑ i, (rowMovedSet ι π i).card =
      (univ.filter fun p : Fin r × Fin r => ι p ∈ movedSet π).card := by
    simp only [rowMovedSet, Finset.card_filter]
    rw [Fintype.sum_prod_type]
  rw [h1, ← Finset.card_image_of_injective _ hι]
  refine Finset.card_le_card fun q hq => ?_
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
  exact (Finset.mem_filter.mp hp).2

theorem sum_norm_sq_det_fixedSiteMatrix_le {ι : Fin r × Fin r → Fin n}
    (hι : Function.Injective ι) (π : Perm (Fin n)) {H : Fin n → Matrix (Fin 2) (Fin 2) ℂ}
    (hrow : ∀ q a, ∑ c, ‖H q a c‖ ^ 2 ≤ 1) {ξ : Fin r → Fin r → ℂ} (hξ : ∀ i k, ‖ξ i k‖ ≤ 1) :
    ∑ T ∈ (movedSet π ∩ univ.image ι).powerset, ‖(fixedSiteMatrix ι π H ξ T).det‖ ^ 2 ≤
      ∏ i, ((max 1 (rowMovedSet ι π i).card : ℕ) : ℝ) := by
  calc ∑ T ∈ (movedSet π ∩ univ.image ι).powerset, ‖(fixedSiteMatrix ι π H ξ T).det‖ ^ 2
      ≤ ∑ T ∈ (movedSet π ∩ univ.image ι).powerset,
          ∏ i, ∑ k, ‖fixedSiteMatrix ι π H ξ T i k‖ ^ 2 :=
        Finset.sum_le_sum fun T _ => norm_det_sq_le_prod_sum_norm_sq _
    _ = ∑ z ∈ Fintype.piFinset (rowConfigurations ι π),
          ∏ i, ∑ k, ‖rowEntry ι π H ξ i (z i) k‖ ^ 2 := by
        rw [sum_powerset_eq_sum_piFinset hι π]
        simp only [fixedSiteMatrix_configurationSet hι]
    _ = ∏ i, ∑ w ∈ rowConfigurations ι π i, ∑ k, ‖rowEntry ι π H ξ i w k‖ ^ 2 :=
        (Finset.prod_univ_sum (rowConfigurations ι π)
          fun i w => ∑ k, ‖rowEntry ι π H ξ i w k‖ ^ 2).symm
    _ ≤ _ := Finset.prod_le_prod₀
        (fun i _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        fun i _ => sum_rowConfigurations_le ι π hrow hξ i

theorem prod_max_sq_mul_half_pow_le {ι : Fin r × Fin r → Fin n} (hι : Function.Injective ι)
    (π : Perm (Fin n)) :
    (∏ i, ((max 1 (rowMovedSet ι π i).card : ℕ) : ℝ)) ^ 2 * (1 / 2) ^ (movedSet π).card ≤
      (9 / 8) ^ r := by
  have hsum := sum_card_rowMovedSet_le hι π
  have h0 : (0 : ℝ) ≤ (∏ i, ((max 1 (rowMovedSet ι π i).card : ℕ) : ℝ)) ^ 2 := sq_nonneg _
  calc (∏ i, ((max 1 (rowMovedSet ι π i).card : ℕ) : ℝ)) ^ 2 * (1 / 2) ^ (movedSet π).card
      ≤ (∏ i, ((max 1 (rowMovedSet ι π i).card : ℕ) : ℝ)) ^ 2 *
          (1 / 2) ^ (∑ i, (rowMovedSet ι π i).card) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hsum) h0
    _ = ∏ i, (((max 1 (rowMovedSet ι π i).card : ℕ) : ℝ) ^ 2 *
          (1 / 2) ^ (rowMovedSet ι π i).card) := by
        rw [← Finset.prod_pow, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    _ ≤ ∏ _i : Fin r, (9 / 8 : ℝ) :=
        Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => max_sq_mul_half_pow_le _
    _ = (9 / 8) ^ r := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem norm_sum_sign_mul_overlapSum_le_of_sum_norm_sq_le {ι : Fin r × Fin r → Fin n}
    (hι : Function.Injective ι) (π : Perm (Fin n)) {H : Fin n → Matrix (Fin 2) (Fin 2) ℂ}
    (hrow : ∀ q a, ∑ c, ‖H q a c‖ ^ 2 ≤ 1) (hcol : ∀ q b, ∑ c, ‖H q c b‖ ^ 2 ≤ 1)
    {ξ : Fin r → Fin r → ℂ} (hξ : ∀ i k, ‖ξ i k‖ ≤ 1) :
    ‖∑ σ : Perm (Fin r), ((Perm.sign σ : ℤ) : ℂ) *
        ((∏ i, ξ i (σ i)) * overlapSum π H (selectedSet ι σ))‖ ≤
      2 ^ n * (9 / 8 : ℝ) ^ ((r : ℝ) / 4) := by
  rw [sum_sign_mul_overlapSum_eq hι]
  set P := (movedSet π ∩ univ.image ι).powerset
  set X := ∑ T ∈ P, walshCoefficient (movedProduct π H) T * (fixedSiteMatrix ι π H ξ T).det
  set A := ∑ T ∈ (movedSet π).powerset, ‖walshCoefficient (movedProduct π H) T‖ ^ 2
  set D := ∑ T ∈ P, ‖(fixedSiteMatrix ι π H ξ T).det‖ ^ 2
  set E := ∏ i, ((max 1 (rowMovedSet ι π i).card : ℕ) : ℝ)
  have hc0 : ‖∏ q ∈ fixedSet π \ univ.image ι, fixedValue (H q) 0‖ ≤ 1 := by
    rw [norm_prod]
    exact prod_le_one_of_nonneg_of_le (fun _ _ => norm_nonneg _)
      fun q _ => norm_fixedValue_le_of_sum_norm_sq_row_le (hrow q) 0
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hX : ‖X‖ ^ 2 ≤ A * D := by
    have h1 : ‖X‖ ≤ ∑ T ∈ P, ‖walshCoefficient (movedProduct π H) T‖ *
        ‖(fixedSiteMatrix ι π H ξ T).det‖ :=
      (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun T _ => norm_mul _ _))
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq P
      (fun T => ‖walshCoefficient (movedProduct π H) T‖)
      fun T => ‖(fixedSiteMatrix ι π H ξ T).det‖
    have h3 : ∑ T ∈ P, ‖walshCoefficient (movedProduct π H) T‖ ^ 2 ≤ A :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.powerset_mono.mpr Finset.inter_subset_left) fun _ _ _ => sq_nonneg _
    calc ‖X‖ ^ 2 ≤ (∑ T ∈ P, ‖walshCoefficient (movedProduct π H) T‖ *
          ‖(fixedSiteMatrix ι π H ξ T).det‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (∑ T ∈ P, ‖walshCoefficient (movedProduct π H) T‖ ^ 2) * D := h2
      _ ≤ A * D := mul_le_mul_of_nonneg_right h3 hD0
  have hA := sq_sum_sq_walshCoefficient_movedProduct_le π hrow hcol
  have hD : D ≤ E := sum_norm_sq_det_fixedSiteMatrix_le hι π hrow hξ
  have hE := prod_max_sq_mul_half_pow_le hι π
  have hX4 : ‖X‖ ^ 4 ≤ (9 / 8) ^ r := by
    calc ‖X‖ ^ 4 = (‖X‖ ^ 2) ^ 2 := by ring
      _ ≤ (A * D) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hX 2
      _ = A ^ 2 * D ^ 2 := by ring
      _ ≤ (1 / 2) ^ (movedSet π).card * E ^ 2 := by
          gcongr
      _ = E ^ 2 * (1 / 2) ^ (movedSet π).card := by ring
      _ ≤ (9 / 8) ^ r := hE
  have hXr : ‖X‖ ≤ (9 / 8 : ℝ) ^ ((r : ℝ) / 4) := by
    have e1 : ‖X‖ = (‖X‖ ^ 4) ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      norm_num
    have e2 : (9 / 8 : ℝ) ^ ((r : ℝ) / 4) = ((9 / 8 : ℝ) ^ r) ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      ring_nf
    rw [e1, e2]
    exact Real.rpow_le_rpow (by positivity) hX4 (by norm_num)
  rw [norm_mul, norm_mul]
  have h2n : ‖(2 : ℂ) ^ n‖ = 2 ^ n := by simp
  rw [h2n]
  calc (2 : ℝ) ^ n * (‖∏ q ∈ fixedSet π \ univ.image ι, fixedValue (H q) 0‖ * ‖X‖) ≤
      2 ^ n * (1 * (9 / 8 : ℝ) ^ ((r : ℝ) / 4)) := by
        gcongr
    _ = 2 ^ n * (9 / 8 : ℝ) ^ ((r : ℝ) / 4) := by ring

end B0208
