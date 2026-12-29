module

public import B0145.Modulus.Assembly
public import B0145.Statements.Main
public import B0038.Main

@[expose] public section

namespace B0145.Modulus

open Module B0038

universe u

noncomputable section

theorem base_facts (t : ℕ) (ht : 1 ≤ t) :
    2 ≤ maxDegree t + 8 ∧ 5 ≤ maxDegree t + 8 ∧ t ≤ maxDegree t + 8 ∧
      t * t + 1 ≤ maxDegree t + 8 ∧ 2 ^ (t ^ 8) ≤ maxDegree t + 8 ∧
      2 ^ (t ^ 8) * (t * t) + 1 ≤ maxDegree t + 8 := by
  have h1 : 1 ≤ t * t := Nat.one_le_iff_ne_zero.2 (by positivity)
  have h2 : 1 ≤ 2 ^ (t ^ 8) := Nat.one_le_two_pow
  have h3 : t * t ≤ 2 ^ (t ^ 8) * (t * t) := Nat.le_mul_of_pos_left _ h2
  have h4 : 2 ^ (t ^ 8) ≤ 2 ^ (t ^ 8) * (t * t) := Nat.le_mul_of_pos_right _ h1
  have h5 : t ≤ t * t := Nat.le_mul_self t
  unfold maxDegree
  omega

theorem fittingGrowth_le (t : ℕ) (ht : 1 ≤ t) : fittingGrowth t ≤ (maxDegree t + 8) ^ 4 := by
  obtain ⟨-, -, -, h4, h5, -⟩ := base_facts t ht
  exact mul_le_pow (pow_le_of_le h5) (pow_le_pow' (pow_le_of_le h4) 3)

theorem freeConst_le (t : ℕ) (ht : 1 ≤ t) : freeConst t ≤ (maxDegree t + 8) ^ 40 := by
  obtain ⟨h2, h5, ht', h4, -, -⟩ := base_facts t ht
  have hL := fittingGrowth_le t ht
  have htt : t * t ≤ (maxDegree t + 8) ^ 2 := mul_le_pow (pow_le_of_le ht') (pow_le_of_le ht')
  unfold freeConst
  exact le_pow_mono (by omega) (add_le_pow h2 (add_le_pow h2 (add_le_pow h2 (add_le_pow h2
    (add_le_pow h2 hL (mul_le_pow (pow_le_of_le h2) (mul_le_pow htt
      (pow_le_pow' (pow_le_of_le h4) 4))))
    (mul_le_pow (mul_le_pow (pow_le_of_le h5) (pow_le_pow' (pow_le_of_le ht') 3)) hL)) htt)
    (mul_le_pow htt (mul_le_pow (pow_le_of_le ht') (add_le_pow h2 (one_le_pow_zero _)
      (mul_le_pow (pow_le_of_le h2) hL))))) hL) (by norm_num)

theorem torsionInputConst_le (t : ℕ) (ht : 1 ≤ t) :
    torsionInputConst t ≤ (maxDegree t + 8) ^ 30 := by
  obtain ⟨h2, -, -, -, h5, h6⟩ := base_facts t ht
  have hL := fittingGrowth_le t ht
  have ha : 2 ^ (t ^ 8) * (t * t) ≤ (maxDegree t + 8) ^ 1 := pow_le_of_le (by omega)
  have ha1 := pow_le_of_le h6
  unfold torsionInputConst
  exact le_pow_mono (by omega) (add_le_pow h2 (add_le_pow h2 (add_le_pow h2
    (one_le_pow_zero _) (mul_le_pow (pow_le_of_le h2) hL))
    (mul_le_pow (pow_le_of_le h5) (mul_le_pow ha (pow_le_pow' ha1 4))))
    (mul_le_pow ha1 (add_le_pow h2 (mul_le_pow (mul_le_pow (pow_le_of_le h2) ha) hL)
      (mul_le_pow ha1 (mul_le_pow ha1 hL))))) (by norm_num)

set_option exponentiation.threshold 4096 in
theorem totalConst_le (t : ℕ) (ht : 1 ≤ t) :
    totalConst t ≤ 2 ^ (4000 * (torsionCount t + 2)) := by
  set s := torsionCount t with hs
  have hΛs : maxDegree t + 8 ≤ s := by
    rw [hs]
    unfold torsionCount
    calc maxDegree t + 8 = 1 * (maxDegree t + 8) ^ 1 := by ring
      _ ≤ t * (maxDegree t + 8) ^ 1200 :=
        Nat.mul_le_mul ht (Nat.pow_le_pow_right (by omega) (by norm_num))
  have hs2 : s < 2 ^ s := Nat.lt_two_pow_self
  have hΛ2 : maxDegree t + 8 ≤ 2 ^ s := by omega
  have hTB : torsionBase t ≤ 2 ^ (s + 2) := by
    unfold torsionBase
    rw [← hs, pow_add]
    omega
  have h1 : freeConst t ≤ 2 ^ (s * 40) :=
    (freeConst_le t ht).trans ((Nat.pow_le_pow_left hΛ2 40).trans (le_of_eq (pow_mul _ _ _).symm))
  have h2 : torsionInputConst t ≤ 2 ^ (s * 30) :=
    (torsionInputConst_le t ht).trans
      ((Nat.pow_le_pow_left hΛ2 30).trans (le_of_eq (pow_mul _ _ _).symm))
  have h3 : torsionBase t ^ 3000 ≤ 2 ^ ((s + 2) * 3000) :=
    (Nat.pow_le_pow_left hTB 3000).trans (le_of_eq (pow_mul _ _ _).symm)
  have h4 : torsionBase t ^ 3000 * torsionInputConst t ≤ 2 ^ ((s + 2) * 3000 + s * 30) := by
    rw [pow_add]
    exact Nat.mul_le_mul h3 h2
  have h5 : 2 ^ (s * 40) ≤ 2 ^ (4000 * (s + 2) - 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h6 : 2 ^ ((s + 2) * 3000 + s * 30) ≤ 2 ^ (4000 * (s + 2) - 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h7 : 2 ^ (4000 * (s + 2) - 1) + 2 ^ (4000 * (s + 2) - 1) = 2 ^ (4000 * (s + 2)) := by
    rw [← two_mul, ← pow_succ']
    congr 1
  unfold totalConst
  omega

set_option exponentiation.threshold 2048 in
theorem exponent_le (t : ℕ) (ht : 1 ≤ t) :
    4000 * (torsionCount t + 2) + t ≤ 2 ^ ((7 * t) ^ 8) := by
  have htt : t * t ≤ 2 ^ (2 * t) := by
    have h := Nat.lt_two_pow_self (n := t)
    calc t * t ≤ 2 ^ t * 2 ^ t := Nat.mul_le_mul h.le h.le
      _ = 2 ^ (2 * t) := by rw [← pow_add]; ring_nf
  have hΛ : maxDegree t + 8 ≤ 2 ^ (t ^ 8 + 2 * t + 4) := by
    unfold maxDegree
    have h1 : 2 ^ (t ^ 8) * (t * t) ≤ 2 ^ (t ^ 8 + 2 * t) := by
      rw [pow_add]
      exact Nat.mul_le_mul_left _ htt
    have h2 : 1 ≤ 2 ^ (t ^ 8 + 2 * t) := Nat.one_le_two_pow
    have e : 2 ^ (t ^ 8 + 2 * t + 4) = 16 * 2 ^ (t ^ 8 + 2 * t) := by
      rw [pow_add]
      ring
    omega
  set P := 2 ^ (t + 1200 * (t ^ 8 + 2 * t + 4)) with hP
  have hsP : torsionCount t ≤ P := by
    unfold torsionCount
    rw [hP, pow_add, pow_mul]
    exact Nat.mul_le_mul (Nat.lt_two_pow_self).le
      ((Nat.pow_le_pow_left hΛ 1200).trans (le_of_eq (by rw [← pow_mul, ← pow_mul, mul_comm])))
  have htP : t ≤ P := by
    have h := Nat.lt_two_pow_self (n := t)
    exact h.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h1P : 1 ≤ P := Nat.one_le_two_pow
  have hE : t + 1200 * (t ^ 8 + 2 * t + 4) + 14 ≤ (7 * t) ^ 8 := by
    have h8 : t ≤ t ^ 8 := by
      calc t = t ^ 1 := (pow_one t).symm
        _ ≤ t ^ 8 := Nat.pow_le_pow_right ht (by norm_num)
    have h1 : 1 ≤ t ^ 8 := Nat.one_le_pow _ _ ht
    have e : (7 * t) ^ 8 = 5764801 * t ^ 8 := by ring
    omega
  have hfin : 4000 * (torsionCount t + 2) + t ≤ 16384 * P := by
    clear_value P
    clear hE hP hΛ htt
    omega
  calc 4000 * (torsionCount t + 2) + t ≤ 2 ^ 14 * P := by
        rw [show (2 : ℕ) ^ 14 = 16384 by norm_num]
        exact hfin
    _ =2 ^ (t + 1200 * (t ^ 8 + 2 * t + 4) + 14) := by rw [hP, ← pow_add, add_comm 14]
    _ ≤ 2 ^ ((7 * t) ^ 8) := Nat.pow_le_pow_right (by norm_num) hE

theorem constant_mul_modulus_le (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (totalConst ⌈16 / ε⌉₊ : ℝ) * (2 : ℝ) ^ (-(2 : ℝ) ^ ((128 / ε) ^ 8)) ≤ ε / 16 := by
  set t := ⌈16 / ε⌉₊ with htdef
  have ht16 : (16 : ℝ) / ε ≤ t := Nat.le_ceil _
  have htlt : (t : ℝ) < 16 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
  have h16 : (16 : ℝ) ≤ 16 / ε := by rw [le_div_iff₀ hε]; linarith
  have ht1 : 1 ≤ t := by
    have : (1 : ℝ) ≤ t := by linarith
    exact_mod_cast this
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht1
  set M := (7 * t) ^ 8 with hM
  have hMle : (M : ℝ) ≤ (128 / ε) ^ 8 := by
    rw [hM, Nat.cast_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 8
    push_cast
    have h1 : (1 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
    have h2 : (t : ℝ) ≤ 17 / ε := by
      have : (16 : ℝ) / ε + 1 ≤ 17 / ε := by
        have e : (17 : ℝ) / ε = 16 / ε + 1 / ε := by ring
        linarith
      linarith
    have e : (128 : ℝ) / ε = 7 * (17 / ε) + 9 / ε := by ring
    have h3 : (0 : ℝ) ≤ 9 / ε := by positivity
    linarith
  have hpow : ((2 ^ M : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((128 / ε) ^ 8) := by
    have e : ((2 ^ M : ℕ) : ℝ) = (2 : ℝ) ^ (M : ℝ) := by
      rw [Real.rpow_natCast]
      norm_cast
    rw [e]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hMle
  have hδ : (2 : ℝ) ^ (-(2 : ℝ) ^ ((128 / ε) ^ 8)) ≤ 1 / (2 : ℝ) ^ (2 ^ M) := by
    rw [Real.rpow_neg (by norm_num), ← one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have e2 : (2 : ℝ) ^ (2 ^ M) = (2 : ℝ) ^ (((2 ^ M : ℕ)) : ℝ) :=
      (Real.rpow_natCast 2 (2 ^ M)).symm
    rw [e2]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hpow
  have hT := totalConst_le t ht1
  have hN := exponent_le t ht1
  have hTt : totalConst t * 2 ^ t ≤ 2 ^ (2 ^ M) := by
    calc totalConst t * 2 ^ t ≤ 2 ^ (4000 * (torsionCount t + 2)) * 2 ^ t :=
          Nat.mul_le_mul_right _ hT
      _ = 2 ^ (4000 * (torsionCount t + 2) + t) := by rw [pow_add]
      _ ≤ 2 ^ (2 ^ M) := Nat.pow_le_pow_right (by norm_num) hN
  have hTtR : (totalConst t : ℝ) * (2 : ℝ) ^ t ≤ (2 : ℝ) ^ (2 ^ M) := by exact_mod_cast hTt
  have h2t : (t : ℝ) ≤ (2 : ℝ) ^ t := by
    have := Nat.lt_two_pow_self (n := t)
    exact_mod_cast this.le
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 ^ M) := by positivity
  have hT0 : (0 : ℝ) ≤ totalConst t := Nat.cast_nonneg _
  calc (totalConst t : ℝ) * (2 : ℝ) ^ (-(2 : ℝ) ^ ((128 / ε) ^ 8)) ≤
      (totalConst t : ℝ) * (1 / (2 : ℝ) ^ (2 ^ M)) := mul_le_mul_of_nonneg_left hδ hT0
    _ ≤ 1 / t := by
        rw [mul_one_div, div_le_div_iff₀ h2pos htpos, one_mul]
        calc (totalConst t : ℝ) * t ≤ (totalConst t : ℝ) * (2 : ℝ) ^ t :=
              mul_le_mul_of_nonneg_left h2t hT0
          _ ≤ _ := hTtR
    _ ≤ ε / 16 := by
        rw [div_le_div_iff₀ htpos (by norm_num), one_mul]
        rw [div_le_iff₀ hε] at ht16
        linarith

theorem rk_toLinAlgEquiv_comm {k : Type u} [Field k] {n : ℕ} (A B : Matrix (Fin n) (Fin n) k) :
    rk (comm (Matrix.toLinAlgEquiv' A) (Matrix.toLinAlgEquiv' B)) = (A * B - B * A).rank := by
  rw [← rk_toLinAlgEquiv', B0038.comm, map_sub, map_mul, map_mul]

theorem explicitModulus_of_le_one {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (k : Type u) [Field k]
    (n : ℕ) (A B : Matrix (Fin n) (Fin n) k)
    (hAB : ((A * B - B * A).rank : ℝ) < (2 : ℝ) ^ (-(2 : ℝ) ^ ((128 / ε) ^ 8)) * n) :
    ∃ A' B' : Matrix (Fin n) (Fin n) k, A' * B' = B' * A' ∧
      ((A - A').rank : ℝ) < ε * n ∧ ((B - B').rank : ℝ) < ε * n ∧
      (IsUnit A → IsUnit A') ∧ (IsUnit B → IsUnit B') := by
  have hδpos : (0 : ℝ) < (2 : ℝ) ^ (-(2 : ℝ) ^ ((128 / ε) ^ 8)) := by positivity
  have hn : (0 : ℝ) < n := by
    by_contra h
    have h0 : (n : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg _)
    rw [h0, mul_zero] at hAB
    exact absurd hAB (not_lt.2 (Nat.cast_nonneg _))
  by_cases hρ : (A * B - B * A).rank = 0
  · have hzero : A * B - B * A = 0 := by
      have h1 := eq_zero_of_rk_eq_zero (Matrix.toLinAlgEquiv' (A * B - B * A))
        (by rw [rk_toLinAlgEquiv']; exact hρ)
      exact (Matrix.toLinAlgEquiv' (R := k) (n := Fin n)).injective (h1.trans (map_zero _).symm)
    refine ⟨A, B, sub_eq_zero.1 hzero, ?_, ?_, id, id⟩
    · rw [sub_self, Matrix.rank_zero, Nat.cast_zero]
      positivity
    · rw [sub_self, Matrix.rank_zero, Nat.cast_zero]
      positivity
  set t := ⌈16 / ε⌉₊ with htdef
  have ht16 : (16 : ℝ) / ε ≤ t := Nat.le_ceil _
  have h16 : (16 : ℝ) ≤ 16 / ε := by rw [le_div_iff₀ hε]; linarith
  have ht : 16 ≤ t := by
    have : (16 : ℝ) ≤ t := le_trans h16 ht16
    exact_mod_cast this
  have htpos : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  set FA := Matrix.toLinAlgEquiv' A
  set FB := Matrix.toLinAlgEquiv' B
  have hρ1 : 1 ≤ rk (comm FA FB) := by
    rw [rk_toLinAlgEquiv_comm]
    omega
  obtain ⟨A', B', hc, uA, uB, hA, hB⟩ := approx_main FA FB t ht hρ1
  have hdim : finrank k (Fin n → k) = n := Module.finrank_fin_fun k
  rw [hdim] at hA hB
  have hK := constant_mul_modulus_le ε hε hε1
  rw [← htdef] at hK
  have hρR : (rk (comm FA FB) : ℝ) < (2 : ℝ) ^ (-(2 : ℝ) ^ ((128 / ε) ^ 8)) * n := by
    rw [rk_toLinAlgEquiv_comm]
    exact hAB
  have hT1 : (1 : ℝ) ≤ totalConst t := by
    have h1 : 1 ≤ t * t := Nat.mul_pos (by omega) (by omega)
    have : 1 ≤ totalConst t := by unfold totalConst freeConst; omega
    exact_mod_cast this
  have hbound : 5 * (n : ℝ) / t + (totalConst t * rk (comm FA FB) : ℕ) < ε * n := by
    have h1 : 5 * (n : ℝ) / t ≤ 5 * ε * n / 16 := by
      rw [div_le_div_iff₀ htpos (by norm_num)]
      rw [div_le_iff₀ hε] at ht16
      nlinarith
    have h2 : ((totalConst t * rk (comm FA FB) : ℕ) : ℝ) < ε * n / 16 := by
      push_cast
      calc (totalConst t : ℝ) * rk (comm FA FB) <
          (totalConst t : ℝ) * ((2 : ℝ) ^ (-(2 : ℝ) ^ ((128 / ε) ^ 8)) * n) :=
            mul_lt_mul_of_pos_left hρR (by linarith)
        _ = ((totalConst t : ℝ) * (2 : ℝ) ^ (-(2 : ℝ) ^ ((128 / ε) ^ 8))) * n := by ring
        _ ≤ ε / 16 * n := mul_le_mul_of_nonneg_right hK hn.le
        _ = ε * n / 16 := by ring
    have h3 : 0 < ε * n := mul_pos hε hn
    linarith
  refine ⟨Matrix.toLinAlgEquiv'.symm A', Matrix.toLinAlgEquiv'.symm B', ?_, ?_, ?_, ?_, ?_⟩
  · rw [← map_mul, ← map_mul, hc]
  · rw [← rk_toLinAlgEquiv', map_sub, AlgEquiv.apply_symm_apply]
    exact lt_of_le_of_lt hA hbound
  · rw [← rk_toLinAlgEquiv', map_sub, AlgEquiv.apply_symm_apply]
    exact lt_of_le_of_lt hB hbound
  · intro h
    exact (uA (h.map _)).map _
  · intro h
    exact (uB (h.map _)).map _

theorem explicitModulus : Statements.ExplicitModulus.{u} := by
  intro ε hε k _ n A B hAB
  rcases le_or_gt ε 1 with hε1 | hε1
  · exact explicitModulus_of_le_one hε hε1 k n A B hAB
  have hn : (0 : ℝ) < n := by
    by_contra h
    have h0 : (n : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg _)
    rw [h0, mul_zero] at hAB
    exact absurd hAB (not_lt.2 (Nat.cast_nonneg _))
  have hlt : (n : ℝ) < ε * n := lt_mul_of_one_lt_left hn hε1
  have hw : ∀ C : Matrix (Fin n) (Fin n) k, (C.rank : ℝ) ≤ n := fun C => by
    have h := C.rank_le_width
    exact_mod_cast h
  exact ⟨1, 1, rfl, (hw _).trans_lt hlt, (hw _).trans_lt hlt, fun _ => isUnit_one,
    fun _ => isUnit_one⟩

end

end B0145.Modulus
