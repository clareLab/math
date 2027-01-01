module

public import B0206.Mixed.Abstract
public import B0206.Mixed.Numerics

@[expose] public section

namespace B0206.Mixed

open Finset

theorem sum_le_sqrt_card_mul {ι : Type*} (s : Finset ι) {α : ι → ℝ} (hα : ∀ i, 0 ≤ α i) :
    ∑ i ∈ s, α i ≤ √(#s : ℝ) * (∑ i ∈ s, α i ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := s) (f := α)
    (by norm_num : (1 : ℝ) ≤ 2) (fun i _ => hα i)
  have h0 : 0 ≤ ∑ i ∈ s, α i := sum_nonneg fun i _ => hα i
  have h1 : 0 ≤ ∑ i ∈ s, α i ^ (2 : ℝ) := sum_nonneg fun i _ => Real.rpow_nonneg (hα i) _
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] at h
  calc ∑ i ∈ s, α i = ((∑ i ∈ s, α i) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
        (rpow_rpow_one_div h0 (by norm_num)).symm
    _ ≤ ((#s : ℝ) * ∑ i ∈ s, α i ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
        Real.rpow_le_rpow (Real.rpow_nonneg h0 _) h (by norm_num)
    _ = √(#s : ℝ) * (∑ i ∈ s, α i ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
        rw [Real.mul_rpow (by positivity) h1, Real.sqrt_eq_rpow, one_div]

theorem hasSum_indicator_Icc (L : ℕ) :
    HasSum (fun m : ℤ => if -(L : ℤ) ≤ m ∧ m ≤ 0 then (1 : ℝ) else 0) ((L : ℝ) + 1) := by
  have h : HasSum (fun m : ℤ => if -(L : ℤ) ≤ m ∧ m ≤ 0 then (1 : ℝ) else 0)
      (∑ m ∈ Finset.Icc (-(L : ℤ)) 0, if -(L : ℤ) ≤ m ∧ m ≤ 0 then (1 : ℝ) else 0) :=
    hasSum_sum_of_ne_finset_zero (fun m hm => by
      rw [Finset.mem_Icc] at hm
      simp [hm])
  convert h using 1
  rw [sum_congr rfl fun m hm => ite_eq_left (Finset.mem_Icc.mp hm), sum_const, Int.card_Icc,
    nsmul_eq_mul, mul_one]
  have : (0 + 1 - -(L : ℤ)).toNat = L + 1 := by omega
  rw [this]
  push_cast
  ring

theorem sqrt_mul_inv_sqrt_two_pow_le {n L : ℕ} (h : n < 2 ^ L) : √(n : ℝ) * ((√2)⁻¹) ^ L ≤ 1 := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hn : (n : ℝ) ≤ 2 ^ L := by exact_mod_cast h.le
  have hsq : (√(n : ℝ) * ((√2)⁻¹) ^ L) ^ 2 ≤ 1 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), ← pow_mul, mul_comm L 2, pow_mul, inv_pow,
      h2, inv_pow]
    rw [mul_inv_le_iff₀ (by positivity), one_mul]
    exact hn
  have h0 : 0 ≤ √(n : ℝ) * ((√2)⁻¹) ^ L := by positivity
  nlinarith

section Critical

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {A B : E → ℝ}

theorem kNorm_tensor_le_critical {c : ℝ} (hc : 0 ≤ c) (hA : IsNormFun A) (hB : IsNormFun B)
    {n : ℕ} (hn : 1 ≤ n) {An Bn : (Fin n → E) → ℝ} (hAn : IsNormFun An) (hBn : IsNormFun Bn)
    (hBle : ∀ F, Bn F ≤ (∑ i, B (F i) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)))
    (hAle : ∀ F, An F ≤ ∑ i, A (F i))
    {V₁ : E → ℝ} {Vn : (Fin n → E) → ℝ} (hV₁0 : ∀ f, 0 ≤ V₁ f)
    (hV₁ : ∀ f, V₁ f ≤ 4 * kNorm A B 2 f)
    (hK : ∀ F t, 0 < t → kFun An Bn t F ≤ c * t ^ (1 - 1 / (2 : ℝ)) * Vn F)
    (hVn : ∀ F, Vn F ≤ (∑ i, V₁ (F i) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)))
    (hJ : ∀ (s : Finset ℤ) (f : ℤ → E), kNorm A B 2 (∑ j ∈ s, f j) ≤ kappa 2 * jSum A B 2 s f)
    (hdec : ∀ x : E, ∃ (s : Finset ℤ) (f : ℤ → E), x = ∑ j ∈ s, f j ∧
      jSum A B 2 s f ≤ 3 * kNorm A B 2 x)
    (F : Fin n → E) :
    kNorm An Bn 2 F ≤ 3 * (2 * (1 + √2) + 4 * c * kappa 2 * √(((Nat.log 2 n + 1 : ℕ) : ℝ) + 1)) *
      (∑ i, kNorm A B 2 (F i) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
  set L : ℕ := Nat.log 2 n + 1 with hL
  have hnL : n < 2 ^ L := lt_two_pow_log_succ n
  have hκ := (kappa_pos (by norm_num : (1 : ℝ) < 2)).le
  obtain ⟨S, g, hFg, hg⟩ := exists_common_decomposition hA hB (by norm_num : (0 : ℝ) < 2) hdec F
  set α : Fin n → ℤ → ℝ := fun i j => jTerm A B 2 (g i j) j with hα
  have hα0 : ∀ i j, 0 ≤ α i j := fun i j => jTerm_nonneg hA 2 _ j
  set u : ℤ → ℝ := fun j => (∑ i, α i j ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) with hu
  have hu0 : ∀ j, 0 ≤ u j := fun j =>
    Real.rpow_nonneg (sum_nonneg fun i _ => Real.rpow_nonneg (hα0 i j) _) _
  have hu2 : ∀ j, u j ^ (2 : ℝ) = ∑ i, α i j ^ (2 : ℝ) := fun j =>
    rpow_one_div_rpow (sum_nonneg fun i _ => Real.rpow_nonneg (hα0 i j) _) (by norm_num)
  set Fj : ℤ → Fin n → E := fun j i => g i j with hFj
  set ρ : ℝ := (2 : ℝ) ^ (-(1 / (2 : ℝ))) with hρ
  have hρ' : ρ = (√2)⁻¹ := by
    rw [hρ, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
  have hρ0 : 0 ≤ ρ := (two_rpow_pos _).le
  have hρ1 : ρ < 1 := two_rpow_neg_lt_one (by norm_num)
  set k₁ : ℤ → ℝ := fun m => (if 1 ≤ m then ρ * ρ ^ (m - 1).toNat else 0) +
    (if m ≤ -((L : ℤ) + 1) then √(n : ℝ) * ρ ^ (L + 1) * ρ ^ (-((L : ℤ) + 1) - m).toNat else 0)
    with hk₁
  have hk₁0 : ∀ m, 0 ≤ k₁ m := fun m => add_nonneg (by split_ifs <;> positivity)
    (by split_ifs <;> positivity)
  have hk₁s : HasSum k₁ (ρ * (1 - ρ)⁻¹ + √(n : ℝ) * ρ ^ (L + 1) * (1 - ρ)⁻¹) := by
    refine HasSum.add ?_ ?_
    · convert (hasSum_geom_right hρ0 hρ1 1).mul_left ρ using 1
      funext m
      split_ifs <;> simp
    · convert (hasSum_geom_left hρ0 hρ1 (-((L : ℤ) + 1))).mul_left (√(n : ℝ) * ρ ^ (L + 1))
        using 1
      funext m
      split_ifs <;> simp
  set k₂ : ℤ → ℝ := fun m => if -(L : ℤ) ≤ m ∧ m ≤ 0 then (1 : ℝ) else 0 with hk₂
  have hk₂0 : ∀ m, 0 ≤ k₂ m := fun m => by simp only [hk₂]; split_ifs <;> norm_num
  have hk₂s : HasSum k₂ ((L : ℝ) + 1) := hasSum_indicator_Icc L
  have hw : ∀ l : ℤ, 0 < (2 : ℝ) ^ (-(l : ℝ) * (1 - 1 / (2 : ℝ))) := fun l => two_rpow_pos _
  have hhi : ∀ l j : ℤ, l < j → (2 : ℝ) ^ (-(l : ℝ) * (1 - 1 / (2 : ℝ))) *
      kFun An Bn ((2 : ℝ) ^ (l : ℝ)) (Fj j) ≤ k₁ (j - l) * u j := by
    intro l j hlj
    have h1 := kFun_le_right hAn hBn (two_rpow_pos (l : ℝ)).le (Fj j)
    have h3 : (∑ i, B (Fj j i) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤ (2 : ℝ) ^ (-(j : ℝ) / 2) * u j :=
      lp_le_mul_lp univ (by norm_num) (two_rpow_pos _).le (fun i => hB.nonneg _)
        (fun i => hα0 i j) (fun i => B_le_jTerm 2 (g i j) j)
    have hm : 1 ≤ j - l := by omega
    have hn' : ¬ (j - l ≤ -((L : ℤ) + 1)) := by omega
    have hk : k₁ (j - l) = (2 : ℝ) ^ (-(1 / (2 : ℝ)) * ((j : ℝ) - l)) := by
      simp only [hk₁, ite_eq_left hm, ite_eq_right hn', add_zero]
      have := two_rpow_int_toNat (q := 1 / (2 : ℝ)) (m := j - l) (a := 1) hm
      rw [hρ, this, two_rpow_mul_two_rpow]
      congr 1
      push_cast
      ring
    rw [hk]
    calc (2 : ℝ) ^ (-(l : ℝ) * (1 - 1 / (2 : ℝ))) * kFun An Bn ((2 : ℝ) ^ (l : ℝ)) (Fj j)
        ≤ (2 : ℝ) ^ (-(l : ℝ) * (1 - 1 / (2 : ℝ))) *
          ((2 : ℝ) ^ (l : ℝ) * ((2 : ℝ) ^ (-(j : ℝ) / 2) * u j)) := by
          gcongr
          exact h1.trans (mul_le_mul_of_nonneg_left ((hBle _).trans h3) (two_rpow_pos _).le)
      _ = (2 : ℝ) ^ (-(1 / (2 : ℝ)) * ((j : ℝ) - l)) * u j := by
          rw [← mul_assoc, ← mul_assoc, two_rpow_mul_two_rpow, two_rpow_mul_two_rpow]
          congr 2
          ring
  have hlo : ∀ l j : ℤ, j < l - L → (2 : ℝ) ^ (-(l : ℝ) * (1 - 1 / (2 : ℝ))) *
      kFun An Bn ((2 : ℝ) ^ (l : ℝ)) (Fj j) ≤ k₁ (j - l) * u j := by
    intro l j hlj
    have h1 := kFun_le_left hAn hBn (two_rpow_pos (l : ℝ)).le (Fj j)
    have h2 : An (Fj j) ≤ (2 : ℝ) ^ ((j : ℝ) * (1 - 1 / 2)) * (√(n : ℝ) * u j) := by
      calc An (Fj j) ≤ ∑ i, A (g i j) := hAle _
        _ ≤ ∑ i, (2 : ℝ) ^ ((j : ℝ) * (1 - 1 / 2)) * α i j :=
            sum_le_sum fun i _ => A_le_jTerm 2 (g i j) j
        _ = (2 : ℝ) ^ ((j : ℝ) * (1 - 1 / 2)) * ∑ i, α i j := (mul_sum _ _ _).symm
        _ ≤ (2 : ℝ) ^ ((j : ℝ) * (1 - 1 / 2)) * (√(n : ℝ) * u j) := by
            gcongr
            have := sum_le_sqrt_card_mul (univ : Finset (Fin n)) (fun i => hα0 i j)
            rwa [card_univ, Fintype.card_fin] at this
    have hm : j - l ≤ -((L : ℤ) + 1) := by omega
    have hn' : ¬ (1 ≤ j - l) := by omega
    have hk : k₁ (j - l) = √(n : ℝ) * (2 : ℝ) ^ ((1 / (2 : ℝ)) * ((j : ℝ) - l)) := by
      simp only [hk₁, ite_eq_right hn', ite_eq_left hm, zero_add]
      have := two_rpow_int_toNat (q := 1 / (2 : ℝ)) (m := -((L : ℤ) + 1)) (a := j - l) hm
      rw [mul_assoc, hρ, this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        two_rpow_mul_two_rpow]
      congr 2
      push_cast
      ring
    rw [hk]
    calc (2 : ℝ) ^ (-(l : ℝ) * (1 - 1 / (2 : ℝ))) * kFun An Bn ((2 : ℝ) ^ (l : ℝ)) (Fj j)
        ≤ (2 : ℝ) ^ (-(l : ℝ) * (1 - 1 / (2 : ℝ))) *
          ((2 : ℝ) ^ ((j : ℝ) * (1 - 1 / 2)) * (√(n : ℝ) * u j)) := by
          gcongr
          exact h1.trans h2
      _ = √(n : ℝ) * ((2 : ℝ) ^ (-(l : ℝ) * (1 - 1 / (2 : ℝ))) *
          (2 : ℝ) ^ ((j : ℝ) * (1 - 1 / 2))) * u j := by ring
      _ = √(n : ℝ) * (2 : ℝ) ^ ((1 / (2 : ℝ)) * ((j : ℝ) - l)) * u j := by
          rw [two_rpow_mul_two_rpow]
          congr 3
          ring
  have hmid : ∀ l : ℤ, (2 : ℝ) ^ (-(l : ℝ) * (1 - 1 / (2 : ℝ))) *
      kFun An Bn ((2 : ℝ) ^ (l : ℝ)) (∑ j ∈ S with (l - L ≤ j ∧ j ≤ l), Fj j) ≤
        4 * c * kappa 2 * (∑ j ∈ S, k₂ (j - l) * u j ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
    intro l
    set G := ∑ j ∈ S with (l - L ≤ j ∧ j ≤ l), Fj j with hG
    have hGi : ∀ i, G i = ∑ j ∈ S with (l - L ≤ j ∧ j ≤ l), g i j := fun i => by
      rw [hG, Finset.sum_apply]
    have h1 := hK G _ (two_rpow_pos (l : ℝ))
    have h3 : ∀ i, V₁ (G i) ≤ (4 * kappa 2) *
        (∑ j ∈ S with (l - L ≤ j ∧ j ≤ l), α i j ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
      intro i
      have h := hJ (S.filter fun j => l - L ≤ j ∧ j ≤ l) (g i)
      rw [← hGi i] at h
      calc V₁ (G i) ≤ 4 * kNorm A B 2 (G i) := hV₁ _
        _ ≤ 4 * (kappa 2 * jSum A B 2 (S.filter fun j => l - L ≤ j ∧ j ≤ l) (g i)) := by gcongr
        _ = _ := by rw [jSum_eq]; ring
    have h4 : (∑ i, V₁ (G i) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤ (4 * kappa 2) *
        (∑ i, ((∑ j ∈ S with (l - L ≤ j ∧ j ≤ l), α i j ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) ^ (2 : ℝ))
          ^ (1 / (2 : ℝ)) :=
      lp_le_mul_lp univ (by norm_num) (by positivity) (fun i => hV₁0 _)
        (fun i => Real.rpow_nonneg (sum_nonneg fun j _ => Real.rpow_nonneg (hα0 i j) _) _) h3
    have h5 : ∑ i, ((∑ j ∈ S with (l - L ≤ j ∧ j ≤ l), α i j ^ (2 : ℝ)) ^ (1 / (2 : ℝ)))
        ^ (2 : ℝ) = ∑ j ∈ S, k₂ (j - l) * u j ^ (2 : ℝ) := by
      rw [sum_congr rfl fun i _ => rpow_one_div_rpow
        (sum_nonneg fun j _ => Real.rpow_nonneg (hα0 i j) _) (by norm_num), sum_comm,
        sum_filter]
      refine sum_congr rfl fun j _ => ?_
      rw [hu2 j]
      simp only [hk₂]
      by_cases hj : l - L ≤ j ∧ j ≤ l
      · have : -(L : ℤ) ≤ j - l ∧ j - l ≤ 0 := by omega
        rw [ite_eq_left hj, ite_eq_left this, one_mul]
      · have : ¬ (-(L : ℤ) ≤ j - l ∧ j - l ≤ 0) := by omega
        rw [ite_eq_right hj, ite_eq_right this, zero_mul]
    have h6 : (2 : ℝ) ^ (-(l : ℝ) * (1 - 1 / (2 : ℝ))) * ((2 : ℝ) ^ (l : ℝ)) ^ (1 - 1 / (2 : ℝ))
        = 1 := by
      rw [← Real.rpow_mul (by norm_num), two_rpow_mul_two_rpow, ← Real.rpow_zero 2]
      congr 1
      ring
    rw [h5] at h4
    calc (2 : ℝ) ^ (-(l : ℝ) * (1 - 1 / (2 : ℝ))) * kFun An Bn ((2 : ℝ) ^ (l : ℝ)) G
        ≤ (2 : ℝ) ^ (-(l : ℝ) * (1 - 1 / (2 : ℝ))) *
          (c * ((2 : ℝ) ^ (l : ℝ)) ^ (1 - 1 / (2 : ℝ)) *
            ((4 * kappa 2) * (∑ j ∈ S, k₂ (j - l) * u j ^ (2 : ℝ)) ^ (1 / (2 : ℝ)))) := by
          gcongr
          exact h1.trans (mul_le_mul_of_nonneg_left ((hVn _).trans h4) (by positivity))
      _ = ((2 : ℝ) ^ (-(l : ℝ) * (1 - 1 / (2 : ℝ))) * ((2 : ℝ) ^ (l : ℝ)) ^ (1 - 1 / (2 : ℝ))) *
          (4 * c * kappa 2 * (∑ j ∈ S, k₂ (j - l) * u j ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) := by ring
      _ = _ := by rw [h6, one_mul]
  set X : ℤ → ℝ := fun l => ∑ j ∈ S, k₁ (j - l) * u j with hX
  set Y : ℤ → ℝ := fun l =>
    4 * c * kappa 2 * (∑ j ∈ S, k₂ (j - l) * u j ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) with hY
  have hX0 : ∀ l, 0 ≤ X l := fun l => sum_nonneg fun j _ => mul_nonneg (hk₁0 _) (hu0 j)
  have hY0 : ∀ l, 0 ≤ Y l := fun l => mul_nonneg (by positivity) (Real.rpow_nonneg
    (sum_nonneg fun j _ => mul_nonneg (hk₂0 _) (Real.rpow_nonneg (hu0 j) _)) _)
  have hbound : ∀ l : ℤ, (2 : ℝ) ^ (-(l : ℝ) * (1 - 1 / (2 : ℝ))) *
      kFun An Bn ((2 : ℝ) ^ (l : ℝ)) F ≤ X l + Y l := by
    intro l
    have hsplit : F = (∑ j ∈ S with ¬ (l - L ≤ j ∧ j ≤ l), Fj j) +
        ∑ j ∈ S with (l - L ≤ j ∧ j ≤ l), Fj j := by
      rw [add_comm, sum_filter_add_sum_filter_not]
      funext i
      rw [hFg i, Finset.sum_apply]
    have hnot : (2 : ℝ) ^ (-(l : ℝ) * (1 - 1 / (2 : ℝ))) *
        kFun An Bn ((2 : ℝ) ^ (l : ℝ)) (∑ j ∈ S with ¬ (l - L ≤ j ∧ j ≤ l), Fj j) ≤ X l := by
      calc _ ≤ (2 : ℝ) ^ (-(l : ℝ) * (1 - 1 / (2 : ℝ))) *
            ∑ j ∈ S with ¬ (l - L ≤ j ∧ j ≤ l), kFun An Bn ((2 : ℝ) ^ (l : ℝ)) (Fj j) := by
            gcongr
            exact kFun_sum_le hAn hBn (two_rpow_pos _).le _ Fj
        _ = ∑ j ∈ S with ¬ (l - L ≤ j ∧ j ≤ l), (2 : ℝ) ^ (-(l : ℝ) * (1 - 1 / (2 : ℝ))) *
            kFun An Bn ((2 : ℝ) ^ (l : ℝ)) (Fj j) := mul_sum _ _ _
        _ ≤ ∑ j ∈ S with ¬ (l - L ≤ j ∧ j ≤ l), k₁ (j - l) * u j := by
            refine sum_le_sum fun j hj => ?_
            rw [mem_filter] at hj
            rcases lt_or_ge l j with h | h
            · exact hhi l j h
            · exact hlo l j (by omega)
        _ ≤ X l := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun j _ _ => mul_nonneg (hk₁0 _) (hu0 j)
    calc _ ≤ (2 : ℝ) ^ (-(l : ℝ) * (1 - 1 / (2 : ℝ))) *
          (kFun An Bn ((2 : ℝ) ^ (l : ℝ)) (∑ j ∈ S with ¬ (l - L ≤ j ∧ j ≤ l), Fj j) +
            kFun An Bn ((2 : ℝ) ^ (l : ℝ)) (∑ j ∈ S with (l - L ≤ j ∧ j ≤ l), Fj j)) := by
          rw [hsplit]
          gcongr
          exact kFun_add_le hAn hBn (two_rpow_pos _).le _ _
      _ = _ := mul_add _ _ _
      _ ≤ X l + Y l := add_le_add hnot (hmid l)
  have hF0 : ∀ l : ℤ, 0 ≤ (2 : ℝ) ^ (-(l : ℝ) * (1 - 1 / (2 : ℝ))) *
      kFun An Bn ((2 : ℝ) ^ (l : ℝ)) F :=
    fun l => mul_nonneg (two_rpow_pos _).le (kFun_nonneg hAn hBn (two_rpow_pos _).le F)
  obtain ⟨hXs, hXle⟩ := lp_norm_young hk₁0 hk₁s (by norm_num : (1 : ℝ) ≤ 2) S hu0 hX0
    (fun l => le_rfl)
  have hY2 : ∀ l, Y l ^ (2 : ℝ) = (4 * c * kappa 2) ^ (2 : ℝ) *
      ∑ j ∈ S, k₂ (j - l) * u j ^ (2 : ℝ) := fun l => by
    rw [hY, Real.mul_rpow (by positivity) (Real.rpow_nonneg (sum_nonneg fun j _ =>
      mul_nonneg (hk₂0 _) (Real.rpow_nonneg (hu0 j) _)) _), rpow_one_div_rpow (sum_nonneg
      fun j _ => mul_nonneg (hk₂0 _) (Real.rpow_nonneg (hu0 j) _)) (by norm_num)]
  have hYs : HasSum (fun l => Y l ^ (2 : ℝ))
      ((4 * c * kappa 2) ^ (2 : ℝ) * (((L : ℝ) + 1) * ∑ j ∈ S, u j ^ (2 : ℝ))) := by
    simp_rw [hY2]
    exact (young_one hk₂s S _).mul_left _
  obtain ⟨hXYs, hmink⟩ := Real.Lp_add_le_tsum_of_nonneg (by norm_num : (1 : ℝ) ≤ 2) hX0 hY0
    hXs hYs.summable
  have hU : (∑ j ∈ S, u j ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤
      3 * (∑ i, kNorm A B 2 (F i) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
    have hW0 : ∀ i, 0 ≤ kNorm A B 2 (F i) := fun i => kNorm_nonneg hA hB 2 (F i)
    have e : ∑ j ∈ S, u j ^ (2 : ℝ) = ∑ i, ∑ j ∈ S, α i j ^ (2 : ℝ) := by
      rw [sum_congr rfl fun j _ => hu2 j, sum_comm]
    have h2 : ∀ i, ∑ j ∈ S, α i j ^ (2 : ℝ) ≤ (3 * kNorm A B 2 (F i)) ^ (2 : ℝ) := by
      intro i
      have hs0 : 0 ≤ ∑ j ∈ S, α i j ^ (2 : ℝ) := sum_nonneg fun j _ => Real.rpow_nonneg (hα0 i j) _
      have := Real.rpow_le_rpow (Real.rpow_nonneg hs0 _) (hg i) (by norm_num : (0 : ℝ) ≤ 2)
      rwa [rpow_one_div_rpow hs0 (by norm_num)] at this
    rw [e]
    calc (∑ i, ∑ j ∈ S, α i j ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
        ≤ (∑ i, (3 * kNorm A B 2 (F i)) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
          Real.rpow_le_rpow (sum_nonneg fun i _ => sum_nonneg fun j _ =>
            Real.rpow_nonneg (hα0 i j) _) (sum_le_sum fun i _ => h2 i) (by norm_num)
      _ ≤ 3 * (∑ i, kNorm A B 2 (F i) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
          lp_le_mul_lp univ (by norm_num) (by norm_num)
            (fun i => by have := hW0 i; positivity) hW0 (fun i => le_rfl)
  have hUs : 0 ≤ ∑ j ∈ S, u j ^ (2 : ℝ) := sum_nonneg fun j _ => Real.rpow_nonneg (hu0 j) _
  have hYnorm : (∑' l, Y l ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
      4 * c * kappa 2 * √((L : ℝ) + 1) * (∑ j ∈ S, u j ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
    rw [hYs.tsum_eq, Real.mul_rpow (by positivity) (by positivity),
      rpow_rpow_one_div (by positivity) (by norm_num), Real.mul_rpow (by positivity) hUs,
      ← Real.sqrt_eq_rpow]
    ring
  have hκ₁ : ρ * (1 - ρ)⁻¹ + √(n : ℝ) * ρ ^ (L + 1) * (1 - ρ)⁻¹ ≤ 2 * (1 + √2) := by
    have e1 : ρ * (1 - ρ)⁻¹ = 1 + √2 := by
      rw [hρ', ← inv_sqrt_two_sub_one]
      have h1 := one_lt_sqrt_two
      have : (1 : ℝ) - (√2)⁻¹ ≠ 0 := by
        have : (√2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
        linarith
      have : √2 - 1 ≠ 0 := by linarith
      field_simp
    have e2 : √(n : ℝ) * ρ ^ (L + 1) * (1 - ρ)⁻¹ = (√(n : ℝ) * ((√2)⁻¹) ^ L) * (1 + √2) := by
      rw [← e1, hρ', pow_succ]
      ring
    have h3 := sqrt_mul_inv_sqrt_two_pow_le hnL
    have h4 : 0 ≤ 1 + √2 := by positivity
    rw [e1, e2]
    nlinarith
  have hκ₁0 : 0 ≤ ρ * (1 - ρ)⁻¹ + √(n : ℝ) * ρ ^ (L + 1) * (1 - ρ)⁻¹ := by
    have := inv_pos.2 (sub_pos.2 hρ1)
    positivity
  have hUnn : 0 ≤ (∑ j ∈ S, u j ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := Real.rpow_nonneg hUs _
  calc kNorm An Bn 2 F ≤ (∑' l, (X l + Y l) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
        tsum_rpow_le_of_le (by norm_num) hF0 hbound hXYs
    _ ≤ (∑' l, X l ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) + (∑' l, Y l ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := hmink
    _ ≤ (ρ * (1 - ρ)⁻¹ + √(n : ℝ) * ρ ^ (L + 1) * (1 - ρ)⁻¹) *
          (∑ j ∈ S, u j ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) +
        4 * c * kappa 2 * √((L : ℝ) + 1) * (∑ j ∈ S, u j ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
        rw [hYnorm]
        exact add_le_add hXle le_rfl
    _ ≤ (2 * (1 + √2) + 4 * c * kappa 2 * √((L : ℝ) + 1)) *
          (∑ j ∈ S, u j ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
        nlinarith [mul_le_mul_of_nonneg_right hκ₁ hUnn]
    _ ≤ (2 * (1 + √2) + 4 * c * kappa 2 * √((L : ℝ) + 1)) *
          (3 * (∑ i, kNorm A B 2 (F i) ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hU (by positivity)
    _ = _ := by ring

end Critical

end B0206.Mixed
