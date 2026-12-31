module

public import B0198.RamifiedCharacters.Core.LevelFields
public import B0198.Moment.ReferencePairs

@[expose] public section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment Filter

theorem two_pow_le_rpow_of_le {b e : ℝ} (N m : ℕ) (hb : (2 : ℝ) ^ N ≤ b) (he : 0 < e)
    (hNe : (m : ℝ) ≤ N * e) : (2 : ℝ) ^ m ≤ b ^ e := by
  have h2 : (0 : ℝ) ≤ 2 ^ N := by positivity
  calc (2 : ℝ) ^ m = (2 : ℝ) ^ (m : ℝ) := (Real.rpow_natCast 2 m).symm
    _ ≤ (2 : ℝ) ^ ((N : ℝ) * e) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hNe
    _ = ((2 : ℝ) ^ N) ^ e := by rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
    _ ≤ b ^ e := Real.rpow_le_rpow h2 hb he.le

theorem rpow_mul_rpow_of_add {b : ℝ} (hb : 0 < b) {x y z : ℝ} (h : x + y = z) :
    b ^ x * b ^ y = b ^ z := by
  rw [← Real.rpow_add hb, h]

theorem mul_le_of_le_factor {u t v : ℝ} (c : ℝ) (hu : 0 ≤ u) (ht : c ≤ t) (h : u * t = v) :
    c * u ≤ v := by
  calc c * u = u * c := mul_comm c u
    _ ≤ u * t := mul_le_mul_of_nonneg_left ht hu
    _ = v := h

theorem intervalList_bounds {k : ℕ} (hk : 1 ≤ k) : ∀ I ∈ intervalList k, ∀ᶠ b : ℝ in atTop,
    b ^ (0.35 : ℝ) ≤ (I b).1 ∧ (I b).2 ≤ 0.9 * b ∧
      (1 / k : ℝ) * b ^ (0.35 : ℝ) ≤ (I b).2 - (I b).1 := by
  intro I hI
  filter_upwards [eventually_ge_atTop ((2 : ℝ) ^ 25)] with b hb
  have hb1 : (1 : ℝ) ≤ b := le_trans (one_le_pow₀ (by norm_num)) hb
  have hb0 : (0 : ℝ) < b := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 / k : ℝ) ≤ 1 := by
    rw [div_le_one hk0]
    exact_mod_cast hk
  have p35 : 0 ≤ b ^ (0.35 : ℝ) := Real.rpow_nonneg hb0.le _
  have e1 : (2 : ℝ) ^ 1 ≤ b ^ (0.1 : ℝ) :=
    two_pow_le_rpow_of_le 25 1 hb (by norm_num) (by norm_num)
  have e2 : (2 : ℝ) ^ 1 ≤ b ^ (0.55 : ℝ) :=
    two_pow_le_rpow_of_le 25 1 hb (by norm_num) (by norm_num)
  have e3 : (2 : ℝ) ^ 1 ≤ b ^ (0.24 : ℝ) :=
    two_pow_le_rpow_of_le 25 1 hb (by norm_num) (by norm_num)
  have e4 : (2 : ℝ) ^ 1 ≤ b ^ (0.04 : ℝ) :=
    two_pow_le_rpow_of_le 25 1 hb (by norm_num) (by norm_num)
  have e5 : (2 : ℝ) ^ 1 ≤ b ^ (0.06 : ℝ) :=
    two_pow_le_rpow_of_le 25 1 hb (by norm_num) (by norm_num)
  have e6 : (1 : ℝ) ≤ b ^ (0.37 : ℝ) := Real.one_le_rpow hb1 (by norm_num)
  have e7 : (1 : ℝ) ≤ b ^ (0.49 : ℝ) := Real.one_le_rpow hb1 (by norm_num)
  have s45 : b ^ (0.35 : ℝ) * b ^ (0.1 : ℝ) = b ^ (0.45 : ℝ) :=
    rpow_mul_rpow_of_add hb0 (by norm_num)
  have s1 : b ^ (0.45 : ℝ) * b ^ (0.55 : ℝ) = b := by
    rw [rpow_mul_rpow_of_add hb0 (by norm_num : (0.45 : ℝ) + 0.55 = 1), Real.rpow_one]
  have s72 : b ^ (0.35 : ℝ) * b ^ (0.37 : ℝ) = b ^ (0.72 : ℝ) :=
    rpow_mul_rpow_of_add hb0 (by norm_num)
  have s76 : b ^ (0.72 : ℝ) * b ^ (0.04 : ℝ) = b ^ (0.76 : ℝ) :=
    rpow_mul_rpow_of_add hb0 (by norm_num)
  have s2 : b ^ (0.76 : ℝ) * b ^ (0.24 : ℝ) = b := by
    rw [rpow_mul_rpow_of_add hb0 (by norm_num : (0.76 : ℝ) + 0.24 = 1), Real.rpow_one]
  have s84 : b ^ (0.35 : ℝ) * b ^ (0.49 : ℝ) = b ^ (0.84 : ℝ) :=
    rpow_mul_rpow_of_add hb0 (by norm_num)
  have s9 : b ^ (0.84 : ℝ) * b ^ (0.06 : ℝ) = b ^ (0.9 : ℝ) :=
    rpow_mul_rpow_of_add hb0 (by norm_num)
  have s3 : b ^ (0.9 : ℝ) * b ^ (0.1 : ℝ) = b := by
    rw [rpow_mul_rpow_of_add hb0 (by norm_num : (0.9 : ℝ) + 0.1 = 1), Real.rpow_one]
  have p45 : 0 ≤ b ^ (0.45 : ℝ) := Real.rpow_nonneg hb0.le _
  have p72 : 0 ≤ b ^ (0.72 : ℝ) := Real.rpow_nonneg hb0.le _
  have p76 : 0 ≤ b ^ (0.76 : ℝ) := Real.rpow_nonneg hb0.le _
  have p84 : 0 ≤ b ^ (0.84 : ℝ) := Real.rpow_nonneg hb0.le _
  have p9 : 0 ≤ b ^ (0.9 : ℝ) := Real.rpow_nonneg hb0.le _
  rw [pow_one] at e1 e2 e3 e4 e5
  have v2u := mul_le_of_le_factor 2 p35 e1 s45
  have vb := mul_le_of_le_factor 2 p45 e2 s1
  have w72 := mul_le_of_le_factor 1 p35 e6 s72
  have w76 := mul_le_of_le_factor 2 p72 e4 s76
  have wb76 := mul_le_of_le_factor 2 p76 e3 s2
  have w84 := mul_le_of_le_factor 1 p35 e7 s84
  have w9 := mul_le_of_le_factor 2 p84 e5 s9
  have wb9 := mul_le_of_le_factor 2 p9 e1 s3
  have hδ : (1 / k : ℝ) * b ^ (0.35 : ℝ) ≤ 1 * b ^ (0.35 : ℝ) :=
    mul_le_mul_of_nonneg_right hk1 p35
  simp only [intervalList, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
    List.mem_nil_iff, or_false] at hI
  rcases hI with ⟨i, hi, rfl⟩ | rfl | rfl
  · have hik : ((i : ℝ) + 1) ≤ k := by exact_mod_cast hi
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    set u := b ^ (0.35 : ℝ)
    set v := b ^ (0.45 : ℝ)
    have hvu : 0 ≤ v - u := by linarith
    refine ⟨?_, ?_, ?_⟩
    · show u ≤ u + i * (v - u) / k
      have : 0 ≤ i * (v - u) / k := div_nonneg (mul_nonneg hi0 hvu) hk0.le
      linarith
    · show u + (i + 1) * (v - u) / k ≤ 0.9 * b
      have : (i + 1) * (v - u) / k ≤ v - u := by
        rw [div_le_iff₀ hk0]
        calc ((i : ℝ) + 1) * (v - u) ≤ k * (v - u) := mul_le_mul_of_nonneg_right hik hvu
          _ = (v - u) * k := mul_comm _ _
      linarith
    · show 1 / k * u ≤ u + (i + 1) * (v - u) / k - (u + i * (v - u) / k)
      have e : u + (i + 1) * (v - u) / k - (u + i * (v - u) / k) = (v - u) / k := by
        field_simp
        ring
      rw [e, one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right (by linarith) hk0.le
  · show b ^ (0.35 : ℝ) ≤ b ^ (0.72 : ℝ) ∧ b ^ (0.76 : ℝ) ≤ 0.9 * b ∧
      (1 / k : ℝ) * b ^ (0.35 : ℝ) ≤ b ^ (0.76 : ℝ) - b ^ (0.72 : ℝ)
    refine ⟨by linarith, by linarith, by linarith⟩
  · show b ^ (0.35 : ℝ) ≤ b ^ (0.84 : ℝ) ∧ b ^ (0.9 : ℝ) ≤ 0.9 * b ∧
      (1 / k : ℝ) * b ^ (0.35 : ℝ) ≤ b ^ (0.9 : ℝ) - b ^ (0.84 : ℝ)
    refine ⟨by linarith, by linarith, by linarith⟩

variable {D : Datum}

theorem levelFields'_finite_galois (j : ℕ) :
    ∀ K ∈ levelFields' D j, FiniteDimensional D.F K ∧ IsGalois D.F K := by
  classical
  intro K hK
  unfold levelFields' at hK
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hK
  have hd' : HasReferencePair d := (Finset.mem_filter.1 (Finset.mem_toList.1 hd)).2
  exact ⟨finiteDimensional_levelField d hd' j, isGalois_levelField d hd' j⟩

theorem regConstK'_pos (hsup : Arith.SupportMoments) (hbig : Arith.IsEnlargedAll) {k : ℕ}
    (hk : 1 ≤ k) : 0 < (regConstK' D k).1 ∧ 0 < (regConstK' D k).2 := by
  have hδ : (0 : ℝ) < 1 / k := by
    have : (0 : ℝ) < k := by exact_mod_cast hk
    positivity
  obtain ⟨C₀, w, hC₀, hw, hm, -⟩ := hsup D.F D.L (enlargedSet D)
    (fun p hp => (hbig D).1 (D.dyadic p hp)) (levelFields' D (k + 1))
    (levelFields'_finite_galois (k + 1)) (intervalList k) (1 / k) hδ (intervalList_bounds hk)
  have h : IsRegularityConstant D (levelFields' D (k + 1)) (intervalList k) (regConstK' D k) :=
    Classical.epsilon_spec (p := IsRegularityConstant D (levelFields' D (k + 1))
      (intervalList k)) ⟨(C₀, w), hC₀, hw, hm⟩
  exact ⟨h.1, h.2.1⟩

end B0198.Moment.Means
