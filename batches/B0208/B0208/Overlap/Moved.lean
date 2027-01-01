module

public import B0208.Overlap.Contraction

@[expose] public section

namespace B0208

open Finset Matrix Equiv B0077 B0208

variable {n : ℕ}

theorem sum_norm_sq_movedProduct_le_of_sum_norm_sq_le (π : Perm (Fin n))
    {H : Fin n → Matrix (Fin 2) (Fin 2) ℂ} (hrow : ∀ q a, ∑ c, ‖H q a c‖ ^ 2 ≤ 1)
    (hcol : ∀ q b, ∑ c, ‖H q c b‖ ^ 2 ≤ 1) :
    ∑ y, ‖movedProduct π H y‖ ^ 2 ≤ (1 / 2) ^ (movedSet π).card *
      (((movedSet π).powerset.filter fun F => F.map π.toEmbedding = F).card * 2 ^ n) := by
  choose t ht1 ht using fun q => exists_norm_sq_apply_le (hrow q) (hcol q)
  set M := movedSet π
  have hy : ∀ y : Fin n → Fin 2, ‖movedProduct π H y‖ ^ 2 ≤ (1 / 2) ^ M.card *
      ∑ F ∈ M.powerset, (∏ q ∈ F, t q) *
        (walshCharacter F y * walshCharacter (F.map π.toEmbedding) y) := by
    intro y
    rw [movedProduct, norm_prod, ← Finset.prod_pow]
    calc ∏ q ∈ M, ‖H q (y q) (y (π q))‖ ^ 2 ≤
        ∏ q ∈ M, (1 + t q * (rademacherValue (y q) * rademacherValue (y (π q)))) / 2 :=
          Finset.prod_le_prod₀ (fun q _ => sq_nonneg _) fun q _ => ht q _ _
      _ = _ := by
          have e : ∀ q ∈ M, (1 + t q * (rademacherValue (y q) * rademacherValue (y (π q)))) / 2 =
              1 / 2 * (t q * (rademacherValue (y q) * rademacherValue (y (π q))) + 1) :=
            fun q _ => by ring
          rw [Finset.prod_congr rfl e, Finset.prod_mul_distrib, Finset.prod_const,
            Finset.prod_add]
          congr 1
          refine Finset.sum_congr rfl fun F _ => ?_
          rw [Finset.prod_const_one, mul_one, walshCharacter_map, walshCharacter,
            ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  calc ∑ y, ‖movedProduct π H y‖ ^ 2 ≤ ∑ y, (1 / 2) ^ M.card * ∑ F ∈ M.powerset,
        (∏ q ∈ F, t q) * (walshCharacter F y * walshCharacter (F.map π.toEmbedding) y) :=
        Finset.sum_le_sum fun y _ => hy y
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [← Finset.mul_sum, sum_walshCharacter_mul, Fintype.card_fin]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun F _ => ?_
      have hprod : ∏ q ∈ F, t q ≤ 1 := by
        calc ∏ q ∈ F, t q ≤ |∏ q ∈ F, t q| := le_abs_self _
          _ = ∏ q ∈ F, |t q| := Finset.abs_prod _ _
          _ ≤ 1 := prod_le_one_of_nonneg_of_le (fun q _ => abs_nonneg _) fun q _ => ht1 q
      by_cases hF : F.map π.toEmbedding = F
      · rw [ite_eq_left hF.symm, ite_eq_left hF]
        push_cast
        nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) n]
      · rw [ite_eq_right (Ne.symm hF), ite_eq_right hF]
        simp

theorem sum_sq_walshCoefficient_movedProduct_le_of_sum_norm_sq_le (π : Perm (Fin n))
    {H : Fin n → Matrix (Fin 2) (Fin 2) ℂ} (hrow : ∀ q a, ∑ c, ‖H q a c‖ ^ 2 ≤ 1)
    (hcol : ∀ q b, ∑ c, ‖H q c b‖ ^ 2 ≤ 1) :
    ∑ T ∈ (movedSet π).powerset, ‖walshCoefficient (movedProduct π H) T‖ ^ 2 ≤
      (1 / 2) ^ (movedSet π).card *
        ((movedSet π).powerset.filter fun F => F.map π.toEmbedding = F).card := by
  calc ∑ T ∈ (movedSet π).powerset, ‖walshCoefficient (movedProduct π H) T‖ ^ 2
      ≤ ∑ T ∈ (univ : Finset (Fin n)).powerset, ‖walshCoefficient (movedProduct π H) T‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.powerset_mono.mpr (Finset.subset_univ _)) fun _ _ _ => sq_nonneg _
    _ = (∑ y, ‖movedProduct π H y‖ ^ 2) / 2 ^ n := by
        rw [sum_norm_sq_walshCoefficient, Fintype.card_fin]
    _ ≤ (1 / 2) ^ (movedSet π).card *
          (((movedSet π).powerset.filter fun F => F.map π.toEmbedding = F).card * 2 ^ n) /
            2 ^ n := by
        gcongr
        exact sum_norm_sq_movedProduct_le_of_sum_norm_sq_le π hrow hcol
    _ = _ := by
        rw [mul_div_assoc, mul_div_cancel_right₀ _ (by positivity : (2 : ℝ) ^ n ≠ 0)]

theorem sq_sum_sq_walshCoefficient_movedProduct_le (π : Perm (Fin n))
    {H : Fin n → Matrix (Fin 2) (Fin 2) ℂ} (hrow : ∀ q a, ∑ c, ‖H q a c‖ ^ 2 ≤ 1)
    (hcol : ∀ q b, ∑ c, ‖H q c b‖ ^ 2 ≤ 1) :
    (∑ T ∈ (movedSet π).powerset, ‖walshCoefficient (movedProduct π H) T‖ ^ 2) ^ 2 ≤
      (1 / 2) ^ (movedSet π).card := by
  have hN0 := card_invariant_sq_le π
  have hA := sum_sq_walshCoefficient_movedProduct_le_of_sum_norm_sq_le π hrow hcol
  obtain ⟨m, hm⟩ : ∃ m, (movedSet π).card = m := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, ((movedSet π).powerset.filter fun F => F.map π.toEmbedding = F).card =
    c := ⟨_, rfl⟩
  rw [hm, hc] at hN0
  rw [hm, hc] at hA
  rw [hm]
  set N : ℝ := (c : ℝ)
  set A := ∑ T ∈ (movedSet π).powerset, ‖walshCoefficient (movedProduct π H) T‖ ^ 2
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hN : N ^ 2 ≤ 2 ^ m := by
    simp only [N]
    exact_mod_cast hN0
  have hhalf : (1 / 2 : ℝ) ^ m * 2 ^ m = 1 := by
    rw [← mul_pow]
    norm_num
  have hp : (0 : ℝ) ≤ (1 / 2) ^ m := by positivity
  calc A ^ 2 ≤ ((1 / 2) ^ m * N) ^ 2 := pow_le_pow_left₀ hA0 hA 2
    _ = ((1 / 2) ^ m) ^ 2 * N ^ 2 := by ring
    _ ≤ ((1 / 2) ^ m) ^ 2 * 2 ^ m := by gcongr
    _ = (1 / 2) ^ m * ((1 / 2) ^ m * 2 ^ m) := by ring
    _ = (1 / 2) ^ m := by rw [hhalf, mul_one]

end B0208
