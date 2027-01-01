module

public import B0206.Interpolation.Couple.Norm
public import Mathlib.Analysis.MeanInequalitiesPow

@[expose] public section

noncomputable section

namespace B0206.Interpolation

open Finset

def kernel (p : ℝ) (m : ℤ) : ℝ :=
  if m ≤ 0 then (2 : ℝ) ^ ((m : ℝ) / p) else (2 : ℝ) ^ (-(m : ℝ) * (1 - 1 / p))

theorem kernel_pos (p : ℝ) (m : ℤ) : 0 < kernel p m := by
  unfold kernel
  split_ifs <;> exact two_rpow_pos _

theorem kappa_pos {p : ℝ} (hp : 1 < p) : 0 < kappa p := by
  have hp0 : 0 < p := by linarith
  have h1 : (2 : ℝ) ^ (-1 / p) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (div_neg_of_neg_of_pos (by norm_num) hp0)
  have h2 : 1 < (2 : ℝ) ^ (1 - 1 / p) := by
    apply Real.one_lt_rpow (by norm_num)
    have : 1 / p < 1 := by rw [div_lt_one hp0]; exact hp
    linarith
  unfold kappa
  have a1 : 0 < (1 - (2 : ℝ) ^ (-1 / p))⁻¹ := inv_pos.2 (by linarith)
  have a2 : 0 < ((2 : ℝ) ^ (1 - 1 / p) - 1)⁻¹ := inv_pos.2 (by linarith)
  linarith

theorem kappa_identity (S r : ℝ) (hS : 1 < S) (hr : r < 1) :
    (1 - S⁻¹)⁻¹ + r * (1 - r)⁻¹ = (1 - r)⁻¹ + (S - 1)⁻¹ := by
  have h1 : S - 1 ≠ 0 := by linarith
  have h2 : 1 - r ≠ 0 := by linarith
  have h3 : S ≠ 0 := by linarith
  have h4 : 1 - S⁻¹ = (S - 1) / S := by field_simp
  rw [h4, inv_div]
  field_simp
  ring

theorem hasSum_kernel {p : ℝ} (hp : 1 < p) : HasSum (kernel p) (kappa p) := by
  have hp0 : 0 < p := by linarith
  set r₁ : ℝ := (2 : ℝ) ^ (-(1 - 1 / p))
  set r₂ : ℝ := (2 : ℝ) ^ (-1 / p)
  have hs : 1 < (2 : ℝ) ^ (1 - 1 / p) := by
    apply Real.one_lt_rpow (by norm_num)
    have : 1 / p < 1 := by rw [div_lt_one hp0]; exact hp
    linarith
  have hr₁ : r₁ = ((2 : ℝ) ^ (1 - 1 / p))⁻¹ := Real.rpow_neg (by norm_num) _
  have hr₁0 : 0 ≤ r₁ := two_rpow_nonneg _
  have hr₁1 : r₁ < 1 := by rw [hr₁]; exact inv_lt_one_of_one_lt₀ hs
  have hr₂0 : 0 ≤ r₂ := two_rpow_nonneg _
  have hr₂1 : r₂ < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (div_neg_of_neg_of_pos (by norm_num) hp0)
  have h1 : HasSum (fun n : ℕ => kernel p n) (1 - r₁)⁻¹ := by
    convert hasSum_geometric_of_lt_one hr₁0 hr₁1 using 1
    funext n
    unfold kernel
    split_ifs with h
    · have hn : (n : ℤ) = 0 := le_antisymm h (Int.natCast_nonneg n)
      have hn' : n = 0 := by exact_mod_cast hn
      subst hn'
      simp
    · rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1
      push_cast
      ring
  have h2 : HasSum (fun n : ℕ => kernel p (-(n + 1))) (r₂ * (1 - r₂)⁻¹) := by
    convert (hasSum_geometric_of_lt_one hr₂0 hr₂1).mul_left r₂ using 1
    funext n
    simp only [kernel, show -((n : ℤ) + 1) ≤ 0 by omega, ↓reduceIte]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add two_pos]
    congr 1
    push_cast
    ring
  convert h1.of_nat_of_neg_add_one h2 using 1
  rw [hr₁]
  exact (kappa_identity _ _ hs hr₂1).symm

theorem kTerm_le_kernel_mul {E : Type*} [AddCommGroup E] [Module ℝ E] {A B : E → ℝ}
    (hA : IsNormFun A) (hB : IsNormFun B) (p : ℝ) (l j : ℤ) (g : E) :
    kTerm A B p l g ≤
      kernel p (l - j) * ((2 : ℝ) ^ (-(j : ℝ) * (1 - 1 / p)) * jFun A B ((2 : ℝ) ^ (j : ℝ)) g) := by
  unfold kTerm kernel
  split_ifs with h
  · have h1 := kFun_le_div_jFun hA hB (two_rpow_pos (j : ℝ)) (two_rpow_nonneg (l : ℝ)) g
    calc (2 : ℝ) ^ (-(l : ℝ) * (1 - 1 / p)) * kFun A B ((2 : ℝ) ^ (l : ℝ)) g
        ≤ (2 : ℝ) ^ (-(l : ℝ) * (1 - 1 / p)) *
          ((2 : ℝ) ^ (l : ℝ) / (2 : ℝ) ^ (j : ℝ) * jFun A B ((2 : ℝ) ^ (j : ℝ)) g) :=
          mul_le_mul_of_nonneg_left h1 (two_rpow_nonneg _)
      _ = ((2 : ℝ) ^ (-(l : ℝ) * (1 - 1 / p)) * ((2 : ℝ) ^ (l : ℝ) / (2 : ℝ) ^ (j : ℝ))) *
          jFun A B ((2 : ℝ) ^ (j : ℝ)) g := by ring
      _ = ((2 : ℝ) ^ (((l - j : ℤ) : ℝ) / p) * (2 : ℝ) ^ (-(j : ℝ) * (1 - 1 / p))) *
          jFun A B ((2 : ℝ) ^ (j : ℝ)) g := by
          rw [← Real.rpow_sub two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
          congr 2
          push_cast
          ring
      _ = _ := by ring
  · have h1 := kFun_le_jFun hA hB (s := (2 : ℝ) ^ (j : ℝ)) (two_rpow_nonneg (l : ℝ)) g
    calc (2 : ℝ) ^ (-(l : ℝ) * (1 - 1 / p)) * kFun A B ((2 : ℝ) ^ (l : ℝ)) g
        ≤ (2 : ℝ) ^ (-(l : ℝ) * (1 - 1 / p)) * jFun A B ((2 : ℝ) ^ (j : ℝ)) g :=
          mul_le_mul_of_nonneg_left h1 (two_rpow_nonneg _)
      _ = ((2 : ℝ) ^ (-((l - j : ℤ) : ℝ) * (1 - 1 / p)) * (2 : ℝ) ^ (-(j : ℝ) * (1 - 1 / p))) *
          jFun A B ((2 : ℝ) ^ (j : ℝ)) g := by
          rw [← Real.rpow_add two_pos]
          congr 2
          push_cast
          ring
      _ = _ := by ring

theorem rpow_sum_mul_le {ι : Type*} (s : Finset ι) (k a : ι → ℝ) (hk : ∀ i ∈ s, 0 ≤ k i)
    (ha : ∀ i ∈ s, 0 ≤ a i) {p : ℝ} (hp : 1 ≤ p) :
    (∑ i ∈ s, k i * a i) ^ p ≤ (∑ i ∈ s, k i) ^ (p - 1) * ∑ i ∈ s, k i * a i ^ p := by
  set K := ∑ i ∈ s, k i
  have hK : 0 ≤ K := sum_nonneg hk
  rcases hK.lt_or_eq with hK | hK
  · have hw : ∀ i ∈ s, 0 ≤ k i / K := fun i hi => div_nonneg (hk i hi) hK.le
    have hw' : ∑ i ∈ s, k i / K = 1 := by rw [← sum_div, div_self hK.ne']
    have h := Real.rpow_arith_mean_le_arith_mean_rpow s (fun i => k i / K) a hw hw' ha hp
    have e1 : ∑ i ∈ s, k i * a i = K * ∑ i ∈ s, k i / K * a i := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      field_simp
    have e2 : ∑ i ∈ s, k i * a i ^ p = K * ∑ i ∈ s, k i / K * a i ^ p := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      field_simp
    have hS : 0 ≤ ∑ i ∈ s, k i / K * a i :=
      sum_nonneg fun i hi => mul_nonneg (hw i hi) (ha i hi)
    rw [e1, e2, Real.mul_rpow hK.le hS]
    calc K ^ p * (∑ i ∈ s, k i / K * a i) ^ p ≤ K ^ p * ∑ i ∈ s, k i / K * a i ^ p :=
          mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hK.le _)
      _ = K ^ (p - 1) * (K * ∑ i ∈ s, k i / K * a i ^ p) := by
          rw [← mul_assoc, ← Real.rpow_add_one hK.ne']
          congr 2
          ring
  · have hk0 : ∀ i ∈ s, k i = 0 := (sum_eq_zero_iff_of_nonneg hk).1 hK.symm
    have e1 : ∑ i ∈ s, k i * a i = 0 := sum_eq_zero fun i hi => by rw [hk0 i hi, zero_mul]
    have e2 : ∑ i ∈ s, k i * a i ^ p = 0 := sum_eq_zero fun i hi => by rw [hk0 i hi, zero_mul]
    rw [e1, e2, Real.zero_rpow (by linarith), mul_zero]

section Equivalence

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {A B : E → ℝ}

theorem kNorm_sum_le (hA : IsNormFun A) (hB : IsNormFun B) {p : ℝ} (hp : 1 < p)
    (s : Finset ℤ) (f : ℤ → E) : kNorm A B p (∑ j ∈ s, f j) ≤ kappa p * jSum A B p s f := by
  have hp0 : 0 < p := by linarith
  set a : ℤ → ℝ := fun j => (2 : ℝ) ^ (-(j : ℝ) * (1 - 1 / p)) * jFun A B ((2 : ℝ) ^ (j : ℝ)) (f j)
  have ha : ∀ j, 0 ≤ a j := fun j =>
    mul_nonneg (two_rpow_nonneg _) (le_max_of_le_left (hA.nonneg _))
  have hk := hasSum_kernel hp
  have hkap := kappa_pos hp
  have hshift : ∀ j : ℤ, HasSum (fun l : ℤ => kernel p (l - j)) (kappa p) := fun j =>
    (Equiv.subRight j).hasSum_iff.2 hk
  have hpart : ∀ l : ℤ, ∑ j ∈ s, kernel p (l - j) ≤ kappa p := by
    intro l
    have h1 : ∑ j ∈ s, kernel p (l - j) = ∑ m ∈ s.image (fun j => l - j), kernel p m := by
      rw [sum_image]
      intro x _ y _ hxy
      linarith
    rw [h1, ← hk.tsum_eq]
    exact hk.summable.sum_le_tsum _ fun m _ => (kernel_pos p m).le
  have hterm : ∀ l : ℤ, kTerm A B p l (∑ j ∈ s, f j) ^ p ≤
      kappa p ^ (p - 1) * ∑ j ∈ s, kernel p (l - j) * a j ^ p := by
    intro l
    have h1 : kTerm A B p l (∑ j ∈ s, f j) ≤ ∑ j ∈ s, kernel p (l - j) * a j := by
      have hK := isNormFun_kFun hA hB (two_rpow_pos (l : ℝ))
      calc kTerm A B p l (∑ j ∈ s, f j)
          = (2 : ℝ) ^ (-(l : ℝ) * (1 - 1 / p)) * kFun A B ((2 : ℝ) ^ (l : ℝ)) (∑ j ∈ s, f j) :=
            rfl
        _ ≤ (2 : ℝ) ^ (-(l : ℝ) * (1 - 1 / p)) *
            ∑ j ∈ s, kFun A B ((2 : ℝ) ^ (l : ℝ)) (f j) :=
            mul_le_mul_of_nonneg_left (normFun_sum_le hK s f) (two_rpow_nonneg _)
        _ = ∑ j ∈ s, kTerm A B p l (f j) := by rw [mul_sum]; rfl
        _ ≤ ∑ j ∈ s, kernel p (l - j) * a j :=
            sum_le_sum fun j _ => kTerm_le_kernel_mul hA hB p l j (f j)
    calc kTerm A B p l (∑ j ∈ s, f j) ^ p ≤ (∑ j ∈ s, kernel p (l - j) * a j) ^ p :=
          Real.rpow_le_rpow (kTerm_nonneg hA hB p l _) h1 hp0.le
      _ ≤ (∑ j ∈ s, kernel p (l - j)) ^ (p - 1) * ∑ j ∈ s, kernel p (l - j) * a j ^ p :=
          rpow_sum_mul_le s _ a (fun j _ => (kernel_pos p _).le) (fun j _ => ha j) hp.le
      _ ≤ kappa p ^ (p - 1) * ∑ j ∈ s, kernel p (l - j) * a j ^ p := by
          refine mul_le_mul_of_nonneg_right ?_
            (sum_nonneg fun j _ => mul_nonneg (kernel_pos p _).le (Real.rpow_nonneg (ha j) _))
          exact Real.rpow_le_rpow (sum_nonneg fun j _ => (kernel_pos p _).le) (hpart l)
            (by linarith)
  have hsum : HasSum (fun l : ℤ => kappa p ^ (p - 1) * ∑ j ∈ s, kernel p (l - j) * a j ^ p)
      (kappa p ^ (p - 1) * ∑ j ∈ s, kappa p * a j ^ p) := by
    refine HasSum.mul_left _ (hasSum_sum fun j _ => ?_)
    have := (hshift j).mul_right (a j ^ p)
    exact this
  have hle : ∑' l : ℤ, kTerm A B p l (∑ j ∈ s, f j) ^ p ≤
      kappa p ^ p * ∑ j ∈ s, a j ^ p := by
    calc ∑' l : ℤ, kTerm A B p l (∑ j ∈ s, f j) ^ p
        ≤ kappa p ^ (p - 1) * ∑ j ∈ s, kappa p * a j ^ p :=
          (kTerm_summable hA hB hp _).tsum_le_tsum hterm hsum.summable |>.trans_eq hsum.tsum_eq
      _ = kappa p ^ p * ∑ j ∈ s, a j ^ p := by
          rw [← mul_sum, ← mul_assoc, ← Real.rpow_add_one hkap.ne']
          congr 2
          ring
  rw [kNorm_eq]
  calc (∑' l : ℤ, kTerm A B p l (∑ j ∈ s, f j) ^ p) ^ (1 / p)
      ≤ (kappa p ^ p * ∑ j ∈ s, a j ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (tsum_nonneg fun l => Real.rpow_nonneg (kTerm_nonneg hA hB p l _) _)
          hle (by positivity)
    _ = kappa p * jSum A B p s f := by
        rw [Real.mul_rpow (Real.rpow_nonneg hkap.le _)
          (sum_nonneg fun j _ => Real.rpow_nonneg (ha j) _), ← Real.rpow_mul hkap.le,
          mul_one_div_cancel hp0.ne', Real.rpow_one]
        rfl

theorem sum_shift_le_tsum (s : Finset ℤ) (φ : ℤ → ℝ) (hφ : ∀ j, 0 ≤ φ j) (hs : Summable φ) :
    ∑ j ∈ s, φ (j - 1) ≤ ∑' j, φ j := by
  have h1 : ∑ j ∈ s, φ (j - 1) = ∑ m ∈ s.image (fun j => j - 1), φ m := by
    rw [sum_image]
    intro x _ y _ hxy
    linarith
  rw [h1]
  exact hs.sum_le_tsum _ fun m _ => hφ m

theorem exists_jSum_le (hA : IsNormFun A) (hB : IsNormFun B) {p : ℝ} (hp : 1 < p) (x : E) :
    ∃ (s : Finset ℤ) (f : ℤ → E), x = ∑ j ∈ s, f j ∧ jSum A B p s f ≤ 3 * kNorm A B p x := by
  have hp0 : 0 < p := by linarith
  obtain ⟨c₁, hc₁, hc₁'⟩ := normFun_le_mul hA hB
  obtain ⟨c₂, hc₂, hc₂'⟩ := normFun_le_mul hB hA
  obtain ⟨M₀, hM₀⟩ := pow_unbounded_of_one_lt (max c₁ c₂) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℕ, 1 ≤ M ∧ max c₁ c₂ < (2 : ℝ) ^ M :=
    ⟨M₀ + 1, by omega, hM₀.trans (pow_lt_pow_right₀ one_lt_two (Nat.lt_succ_self _))⟩
  have hM1 : c₁ ≤ (2 : ℝ) ^ M := (le_max_left _ _).trans hM.le
  have hM2 : c₂ ≤ (2 : ℝ) ^ M := (le_max_right _ _).trans hM.le
  have hlow : ∀ j : ℤ, j ≤ -(M : ℤ) → kFun A B ((2 : ℝ) ^ (j : ℝ)) x = (2 : ℝ) ^ (j : ℝ) * B x := by
    intro j hj
    refine kFun_eq_right hA hB hc₂' (two_rpow_nonneg _) ?_ x
    have h1 : (2 : ℝ) ^ (j : ℝ) ≤ (2 : ℝ) ^ (-(M : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast hj)
    have h2 : (2 : ℝ) ^ (-(M : ℝ)) * (2 : ℝ) ^ M = 1 := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_mul_cancel₀ (by positivity)]
    calc (2 : ℝ) ^ (j : ℝ) * c₂ ≤ (2 : ℝ) ^ (-(M : ℝ)) * (2 : ℝ) ^ M :=
          mul_le_mul h1 hM2 hc₂.le (two_rpow_nonneg _)
      _ = 1 := h2
  have hhigh : ∀ j : ℤ, (M : ℤ) ≤ j → kFun A B ((2 : ℝ) ^ (j : ℝ)) x = A x := by
    intro j hj
    refine kFun_eq_left hA hB hc₁.le hc₁' (hM1.trans ?_) x
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast hj)
  let G : ℤ → E := fun j => if j ≤ -(M : ℤ) then 0 else if (M : ℤ) ≤ j then x
    else Classical.choose (kFun_attained hA hB (two_rpow_nonneg (j : ℝ)) x)
  have hG : ∀ j : ℤ,
      kFun A B ((2 : ℝ) ^ (j : ℝ)) x = A (G j) + (2 : ℝ) ^ (j : ℝ) * B (x - G j) := by
    intro j
    simp only [G]
    split_ifs with h1 h2
    · rw [hlow j h1, normFun_zero hA, sub_zero, zero_add]
    · rw [hhigh j h2, sub_self, normFun_zero hB, mul_zero, add_zero]
    · exact Classical.choose_spec (kFun_attained hA hB (two_rpow_nonneg (j : ℝ)) x)
  have hG0 : G (-(M : ℤ)) = 0 := by simp [G]
  have hGM : G (M : ℤ) = x := by
    simp only [G]
    split_ifs with h1 h2
    · omega
    · rfl
    · exact absurd le_rfl h2
  set f : ℤ → E := fun j => G j - G (j - 1)
  set s : Finset ℤ := (range (2 * M)).image (fun n : ℕ => (n : ℤ) - M + 1)
  refine ⟨s, f, ?_, ?_⟩
  · have h1 : ∑ j ∈ s, f j = ∑ n ∈ range (2 * M), f ((n : ℤ) - M + 1) := by
      rw [sum_image]
      intro a _ b _ hab
      have : (a : ℤ) = b := by linarith
      exact_mod_cast this
    have h2 : ∀ n : ℕ, f ((n : ℤ) - M + 1) =
        G (((n + 1 : ℕ) : ℤ) - M) - G ((n : ℤ) - M) := by
      intro n
      simp only [f]
      congr 2 <;> push_cast <;> ring
    rw [h1, sum_congr rfl fun n _ => h2 n,
      sum_range_sub (fun n : ℕ => G ((n : ℤ) - M)) (2 * M)]
    have e1 : (((2 * M : ℕ) : ℤ) - M) = (M : ℤ) := by push_cast; ring
    rw [e1, hGM]
    simp [hG0]
  · set b : ℤ → ℝ := fun j => kTerm A B p j x
    have hb : ∀ j, 0 ≤ b j := fun j => kTerm_nonneg hA hB p j x
    have hJ : ∀ j : ℤ, (2 : ℝ) ^ (-(j : ℝ) * (1 - 1 / p)) * jFun A B ((2 : ℝ) ^ (j : ℝ)) (f j) ≤
        b j + (2 : ℝ) ^ (1 / p) * b (j - 1) := by
      intro j
      have h2j : (2 : ℝ) ^ (j : ℝ) = 2 * (2 : ℝ) ^ (((j - 1 : ℤ)) : ℝ) := by
        rw [Int.cast_sub, Int.cast_one, Real.rpow_sub two_pos, Real.rpow_one]
        field_simp
      have hfj : f j = (x - G (j - 1)) - (x - G j) := by simp only [f]; abel
      have hJ1 : jFun A B ((2 : ℝ) ^ (j : ℝ)) (f j) ≤
          A (f j) + (2 : ℝ) ^ (j : ℝ) * B (f j) :=
        max_le_add_of_nonneg (hA.nonneg _) (mul_nonneg (two_rpow_nonneg _) (hB.nonneg _))
      have hA1 : A (f j) ≤ A (G j) + A (G (j - 1)) := normFun_sub_le hA _ _
      have hB1 : B (f j) ≤ B (x - G (j - 1)) + B (x - G j) := by
        rw [hfj]; exact normFun_sub_le hB _ _
      have hK1 := hG j
      have hK2 := hG (j - 1)
      have hA2 := hA.nonneg (G (j - 1))
      have hpos := two_rpow_pos (((j - 1 : ℤ)) : ℝ)
      have hJ2 : jFun A B ((2 : ℝ) ^ (j : ℝ)) (f j) ≤
          kFun A B ((2 : ℝ) ^ (j : ℝ)) x + 2 * kFun A B ((2 : ℝ) ^ (((j - 1 : ℤ)) : ℝ)) x := by
        rw [hK1, hK2]
        rw [h2j] at hJ1 ⊢
        nlinarith [mul_le_mul_of_nonneg_left hB1 (mul_nonneg zero_le_two hpos.le)]
      have hw : (2 : ℝ) ^ (-(j : ℝ) * (1 - 1 / p)) * 2 =
          (2 : ℝ) ^ (1 / p) * (2 : ℝ) ^ (-((j - 1 : ℤ) : ℝ) * (1 - 1 / p)) := by
        rw [← Real.rpow_add_one two_ne_zero, ← Real.rpow_add two_pos]
        congr 1
        push_cast
        ring
      calc (2 : ℝ) ^ (-(j : ℝ) * (1 - 1 / p)) * jFun A B ((2 : ℝ) ^ (j : ℝ)) (f j)
          ≤ (2 : ℝ) ^ (-(j : ℝ) * (1 - 1 / p)) * (kFun A B ((2 : ℝ) ^ (j : ℝ)) x +
            2 * kFun A B ((2 : ℝ) ^ (((j - 1 : ℤ)) : ℝ)) x) :=
            mul_le_mul_of_nonneg_left hJ2 (two_rpow_nonneg _)
        _ = b j + ((2 : ℝ) ^ (-(j : ℝ) * (1 - 1 / p)) * 2) *
            kFun A B ((2 : ℝ) ^ (((j - 1 : ℤ)) : ℝ)) x := by simp only [b, kTerm]; ring
        _ = b j + (2 : ℝ) ^ (1 / p) * b (j - 1) := by rw [hw]; simp only [b, kTerm]; ring
    have hsum := kTerm_summable hA hB hp x
    have hpart : (∑ j ∈ s, b j ^ p) ^ (1 / p) ≤ kNorm A B p x := by
      rw [kNorm_eq]
      exact Real.rpow_le_rpow (sum_nonneg fun j _ => Real.rpow_nonneg (hb j) _)
        (hsum.sum_le_tsum _ fun j _ => Real.rpow_nonneg (hb j) _) (by positivity)
    have hpart' : (∑ j ∈ s, b (j - 1) ^ p) ^ (1 / p) ≤ kNorm A B p x := by
      rw [kNorm_eq]
      exact Real.rpow_le_rpow (sum_nonneg fun j _ => Real.rpow_nonneg (hb _) _)
        (sum_shift_le_tsum s (fun j => b j ^ p) (fun j => Real.rpow_nonneg (hb j) _) hsum)
        (by positivity)
    have h2p : (2 : ℝ) ^ (1 / p) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / p) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (by rw [div_le_one hp0]; exact hp.le)
        _ = 2 := Real.rpow_one 2
    have hc0 : 0 ≤ (2 : ℝ) ^ (1 / p) := two_rpow_nonneg _
    calc jSum A B p s f ≤ (∑ j ∈ s, (b j + (2 : ℝ) ^ (1 / p) * b (j - 1)) ^ p) ^ (1 / p) := by
          unfold jSum
          refine Real.rpow_le_rpow (sum_nonneg fun j _ => Real.rpow_nonneg (mul_nonneg
            (two_rpow_nonneg _) (le_max_of_le_left (hA.nonneg _))) _)
            (sum_le_sum fun j _ => Real.rpow_le_rpow (mul_nonneg (two_rpow_nonneg _)
              (le_max_of_le_left (hA.nonneg _))) (hJ j) hp0.le) (by positivity)
      _ ≤ (∑ j ∈ s, b j ^ p) ^ (1 / p) +
            (∑ j ∈ s, ((2 : ℝ) ^ (1 / p) * b (j - 1)) ^ p) ^ (1 / p) :=
          Real.Lp_add_le_of_nonneg s hp.le (fun j _ => hb j) (fun j _ => mul_nonneg hc0 (hb _))
      _ = (∑ j ∈ s, b j ^ p) ^ (1 / p) +
            (2 : ℝ) ^ (1 / p) * (∑ j ∈ s, b (j - 1) ^ p) ^ (1 / p) := by
          congr 1
          simp_rw [Real.mul_rpow hc0 (hb _)]
          rw [← mul_sum, Real.mul_rpow (Real.rpow_nonneg hc0 _)
            (sum_nonneg fun j _ => Real.rpow_nonneg (hb _) _), ← Real.rpow_mul hc0,
            mul_one_div_cancel hp0.ne', Real.rpow_one]
      _ ≤ kNorm A B p x + 2 * kNorm A B p x := by
          refine add_le_add hpart ?_
          have hX : 0 ≤ (∑ j ∈ s, b (j - 1) ^ p) ^ (1 / p) :=
            Real.rpow_nonneg (sum_nonneg fun j _ => Real.rpow_nonneg (hb (j - 1)) p) _
          calc (2 : ℝ) ^ (1 / p) * (∑ j ∈ s, b (j - 1) ^ p) ^ (1 / p)
              ≤ 2 * (∑ j ∈ s, b (j - 1) ^ p) ^ (1 / p) := mul_le_mul_of_nonneg_right h2p hX
            _ ≤ 2 * kNorm A B p x := by linarith
      _ = 3 * kNorm A B p x := by ring

end Equivalence

end B0206.Interpolation
