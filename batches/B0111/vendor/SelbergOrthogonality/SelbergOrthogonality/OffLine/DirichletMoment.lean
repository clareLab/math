module

public import SelbergOrthogonality.OscillationDirichletMoment

@[expose] public section

noncomputable section

open Finset MeasureTheory Real Set
open scoped ComplexConjugate

namespace Selberg

theorem inverse_log_gap {m n N : ℕ} (hm : 0 < m) (hmn : m < n) (hn : n ≤ N) :
    1 / (log (n:ℝ)-log (m:ℝ)) ≤ (N:ℝ)*((n-m:ℕ):ℝ)⁻¹ := by
  have hmp : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm
  have hnp : (0:ℝ) < (n:ℝ) := by exact_mod_cast (hm.trans hmn)
  have hnm : 0 < ((n-m:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hmn
  have hh := one_sub_inv_le_log_of_pos (div_pos hnp hmp)
  rw [Real.log_div hnp.ne' hmp.ne', inv_div] at hh
  have hhy : ((n-m:ℕ):ℝ)/(n:ℝ) ≤ log (n:ℝ)-log (m:ℝ) := by
    rw [Nat.cast_sub hmn.le, sub_div, div_self hnp.ne']
    exact hh
  calc
    _ ≤ 1/(((n-m:ℕ):ℝ)/(n:ℝ)) := one_div_le_one_div_of_le (div_pos hnm hnp) hhy
    _ = (n:ℝ)*((n-m:ℕ):ℝ)⁻¹ := by rw [one_div, inv_div, div_eq_mul_inv]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (inv_nonneg.mpr hnm.le)

theorem inverse_log_gap_row {s : Finset ℕ} {N n : ℕ}
    (hs : s ⊆ Icc 1 N) (hn : n ∈ s) :
    (∑ m ∈ s.erase n, 1/|log (n:ℝ)-log (m:ℝ)|) ≤ 2*(N:ℝ)*(1+log (N:ℝ)) := by
  classical
  obtain ⟨hn₁,hnN⟩ := Finset.mem_Icc.mp (hs hn)
  have hN : 1 ≤ N := hn₁.trans hnN
  let low := (s.erase n).filter (fun m => m < n)
  let high := (s.erase n).filter (fun m => n ≤ m)
  have hlo : ∑ m ∈ low, 1/|log (n:ℝ)-log (m:ℝ)| ≤ (N:ℝ)*(1+log (N:ℝ)) := by
    have hm (m : ℕ) (hm : m ∈ low) : 1 ≤ m ∧ m < n := by
      obtain ⟨hm',hu⟩ := Finset.mem_filter.mp hm
      exact ⟨(Finset.mem_Icc.mp (hs (Finset.mem_erase.mp hm').2)).1, hu⟩
    have hsum : ∑ m ∈ low, (((n-m:ℕ):ℝ))⁻¹ ≤ ∑ j ∈ Icc 1 N, (j:ℝ)⁻¹ := by
      apply sum_le_sum_of_injOn (fun m => n-m)
      · intro m h₁ p h₂ hp
        have hm₁ := (hm m h₁).2
        have hp₁ := (hm p h₂).2
        dsimp at hp
        omega
      · intro j hj
        obtain ⟨m,hm',rfl⟩ := mem_image.mp hj
        exact Finset.mem_Icc.mpr ⟨by have he := (hm m hm').2; omega,
          (Nat.sub_le _ _).trans hnN⟩
      · exact fun _ _ => le_rfl
      · exact fun j _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)
    calc
      _ ≤ ∑ m ∈ low, (N:ℝ)*(((n-m:ℕ):ℝ))⁻¹ := by
        apply sum_le_sum
        intro m h
        obtain ⟨hm₁,hmn⟩ := hm m h
        have h₁ : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm₁
        have h₂ : (m:ℝ) < n := by exact_mod_cast hmn
        rw [abs_of_nonneg (sub_nonneg.mpr (log_le_log h₁ h₂.le))]
        exact inverse_log_gap hm₁ hmn hnN
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hsum.trans (Aux.sum_inv_le_log N hN))
          (Nat.cast_nonneg _)
  have hhi : ∑ m ∈ high, 1/|log (n:ℝ)-log (m:ℝ)| ≤ (N:ℝ)*(1+log (N:ℝ)) := by
    have hm (m : ℕ) (hm : m ∈ high) : n < m ∧ m ≤ N := by
      obtain ⟨hm',hu⟩ := Finset.mem_filter.mp hm
      obtain ⟨hne,hms⟩ := Finset.mem_erase.mp hm'
      exact ⟨hu.lt_of_ne hne.symm, (Finset.mem_Icc.mp (hs hms)).2⟩
    have hsum : ∑ m ∈ high, (((m-n:ℕ):ℝ))⁻¹ ≤ ∑ j ∈ Icc 1 N, (j:ℝ)⁻¹ := by
      apply sum_le_sum_of_injOn (fun m => m-n)
      · intro m h₁ p h₂ hp
        have hm₁ := (hm m h₁).1
        have hp₁ := (hm p h₂).1
        dsimp at hp
        omega
      · intro j hj
        obtain ⟨m,hm',rfl⟩ := mem_image.mp hj
        exact Finset.mem_Icc.mpr ⟨by have he := (hm m hm').1; omega,
          (Nat.sub_le _ _).trans (hm m hm').2⟩
      · exact fun _ _ => le_rfl
      · exact fun j _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)
    calc
      _ ≤ ∑ m ∈ high, (N:ℝ)*(((m-n:ℕ):ℝ))⁻¹ := by
        apply sum_le_sum
        intro m h
        obtain ⟨hnm,hmN⟩ := hm m h
        have h₁ : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn₁
        have h₂ : (n:ℝ) < m := by exact_mod_cast hnm
        rw [abs_of_nonpos (sub_nonpos.mpr (log_le_log h₁ h₂.le)), neg_sub]
        exact inverse_log_gap hn₁ hnm hmN
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hsum.trans (Aux.sum_inv_le_log N hN))
          (Nat.cast_nonneg _)
  have he := sum_filter_add_sum_filter_not (s.erase n) (fun m => m < n)
    (fun m => 1/|log (n:ℝ)-log (m:ℝ)|)
  simp only [not_lt] at he
  rw [← he]
  exact (add_le_add hlo hhi).trans_eq (by ring)

theorem dirichletPolynomial_l2_moment {s : Finset ℕ} {N : ℕ}
    (hs : s ⊆ Icc 1 N) (c : ℕ → ℂ) {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in -T..T, ‖∑ n ∈ s, c n * Complex.exp
      (((log (n:ℝ) : ℂ) * Complex.I) * (t : ℂ))‖ ^ 2) ≤
      (∑ n ∈ s, ‖c n‖^2)*(2*T+4*(N:ℝ)*(1+log (N:ℝ))) := by
  classical
  refine (exponentialPolynomial_secondMoment s c (fun n => log (n:ℝ)) hT).trans ?_
  let w (n m : ℕ) : ℝ := if log (n:ℝ) = log (m:ℝ) then 2*T else 2/|log (n:ℝ)-log (m:ℝ)|
  have hw (n m : ℕ) : 0 ≤ w n m := by unfold w; split_ifs <;> positivity
  have hsymm (n m : ℕ) : w n m = w m n := by
    unfold w
    by_cases h : log (n:ℝ) = log (m:ℝ)
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), abs_sub_comm]
  have hrow (n : ℕ) (hn : n ∈ s) : ∑ m ∈ s, w n m ≤ 2*T+4*(N:ℝ)*(1+log (N:ℝ)) := by
    have hn' : (0:ℝ) < (n:ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (hs hn)).1
    rw [← sum_erase_add _ _ hn]
    have hfalse (m : ℕ) (hm : m ∈ s.erase n) : log (n:ℝ) ≠ log (m:ℝ) := by
      obtain ⟨hne,hms⟩ := Finset.mem_erase.mp hm
      have hm' : (0:ℝ) < (m:ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (hs hms)).1
      intro he
      apply hne
      exact_mod_cast (Real.strictMonoOn_log.injOn hn' hm' he).symm
    have hoff : ∑ m ∈ s.erase n, w n m = 2*∑ m ∈ s.erase n, 1/|log (n:ℝ)-log (m:ℝ)| := by
      rw [mul_sum]
      apply sum_congr rfl
      intro m hm
      unfold w
      rw [ite_eq_right (hfalse m hm)]
      ring
    have hdiag : w n n = 2*T := by unfold w; rw [ite_eq_left rfl]
    rw [hoff, hdiag]
    linarith [inverse_log_gap_row hs hn]
  have hamgm (n m : ℕ) : ‖c n‖ * ‖c m‖ * w n m ≤ (‖c n‖^2 * w n m + ‖c m‖^2 * w m n)/2 := by
    rw [hsymm m n]
    nlinarith [sq_nonneg (‖c n‖-‖c m‖), hw n m]
  calc
    _ ≤ ∑ n ∈ s, ∑ m ∈ s, (‖c n‖^2 * w n m + ‖c m‖^2 * w m n)/2 :=
      sum_le_sum fun n _ => sum_le_sum fun m _ => hamgm n m
    _ = ∑ n ∈ s, ‖c n‖^2 * ∑ m ∈ s, w n m := by
      simp only [add_div, sum_add_distrib]
      rw [sum_comm (f := fun n m => ‖c m‖^2 * w m n / 2), ← sum_add_distrib]
      apply sum_congr rfl
      intro n _
      rw [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro m _
      ring
    _ ≤ ∑ n ∈ s, ‖c n‖^2 * (2*T+4*(N:ℝ)*(1+log (N:ℝ))) :=
      sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (hrow n hn) (sq_nonneg _)
    _ = _ := by rw [sum_mul]

theorem dirichletBlock_moment {j : ℕ} (c : ℕ → ℂ) {K Q T ρ η : ℝ} (hK : 0 ≤ K) (hQ : 0 ≤ Q)
    (hT : 0 < T) (hη : 0 < η)
    (hc : ∑ n ∈ degreeDyadicInterval j, ‖c n‖^2 ≤
      (K * min 1 (Q/(2:ℝ)^j) * ((2:ℝ)^j)^ρ)^2) :
    normalizedSecondMoment (fun t => ∑ n ∈ degreeDyadicInterval j, c n *
      Complex.exp (((log (n:ℝ) : ℂ) * Complex.I) * (t : ℂ))) T ≤
      K * min 1 (Q/(2:ℝ)^j) * (√2*((2:ℝ)^j)^ρ +
        √(8*(1+log 2+(2*η)⁻¹))*√(T⁻¹)*((2:ℝ)^j)^(ρ+1/2+η)) := by
  let M := (2:ℝ)^j
  let w := min 1 (Q/M)
  let W := K * w * M^ρ
  let B := 1+log 2+(2*η)⁻¹
  have hM : 1 ≤ M := one_le_pow₀ (by norm_num)
  have hM₀ := zero_lt_one.trans_le hM
  have hw : 0 ≤ w := le_min zero_le_one (by positivity)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hB : 0 ≤ B := add_nonneg (add_nonneg zero_le_one (log_nonneg (by norm_num)))
    (inv_nonneg.mpr (by positivity))
  have hs : degreeDyadicInterval j ⊆ Icc 1 (2^(j+1)) := by
    intro n hn
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hn
    exact Finset.mem_Icc.mpr ⟨le_trans (Nat.one_le_two_pow) h₁, h₂.le⟩
  have hN : ((2^(j+1) : ℕ) : ℝ) = 2*M := by push_cast [M]; ring
  have hlog : 1+log (2*M) ≤ B*M^(2*η) := by
    have h₁ : log M ≤ M^(2*η)/(2*η) := log_le_rpow_on_Ici_one hM (by positivity)
    have h₂ : 1 ≤ M^(2*η) := one_le_rpow hM (by positivity)
    rw [log_mul (by norm_num) hM₀.ne']
    have h₃ : M^(2*η)/(2*η) = (2*η)⁻¹*M^(2*η) := by rw [div_eq_inv_mul]
    dsimp [B]
    nlinarith [log_nonneg (show (1:ℝ) ≤ 2 by norm_num), inv_nonneg.mpr (show (0:ℝ) ≤ 2*η by positivity)]
  have hint := dirichletPolynomial_l2_moment hs c hT.le
  rw [hN] at hint
  have hint' : (∫ t in -T..T, ‖∑ n ∈ degreeDyadicInterval j, c n * Complex.exp
      (((log (n:ℝ) : ℂ) * Complex.I) * (t : ℂ))‖ ^ 2) ≤
      W^2*(2*T+8*B*(M^(1/2+η))^2) := by
    refine hint.trans (mul_le_mul hc ?_ (add_nonneg (by positivity) (mul_nonneg (by positivity)
      (by linarith [log_nonneg (show (1:ℝ) ≤ 2*M by linarith)]))) (sq_nonneg _))
    have hp : (M^(1/2+η))^2 = M*M^(2*η) := by
      rw [← rpow_natCast, ← rpow_mul hM₀.le, show (1/2+η)*((2:ℕ):ℝ) = 1+2*η by push_cast; ring,
        rpow_add hM₀, rpow_one]
    rw [hp]
    nlinarith [hlog, hM₀]
  unfold normalizedSecondMoment
  have hTi : 0 ≤ T⁻¹ := inv_nonneg.mpr hT.le
  calc
    _ ≤ √(T⁻¹*(W^2*(2*T+8*B*(M^(1/2+η))^2))) :=
      sqrt_le_sqrt (mul_le_mul_of_nonneg_left hint' hTi)
    _ = W*√(2+(√(8*B)*√(T⁻¹)*M^(1/2+η))^2) := by
      have e : (√(8*B)*√(T⁻¹)*M^(1/2+η))^2 = 8*B*T⁻¹*(M^(1/2+η))^2 := by
        rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt hTi]
      rw [show T⁻¹*(W^2*(2*T+8*B*(M^(1/2+η))^2)) =
        W^2*(2+(√(8*B)*√(T⁻¹)*M^(1/2+η))^2) by
          rw [e]
          field_simp, sqrt_mul (sq_nonneg _), sqrt_sq hW]
    _ ≤ W*(√2+√(8*B)*√(T⁻¹)*M^(1/2+η)) := by
      apply mul_le_mul_of_nonneg_left _ hW
      refine (sqrt_le_sqrt (show 2+(√(8*B)*√(T⁻¹)*M^(1/2+η))^2 ≤
        (√2+√(8*B)*√(T⁻¹)*M^(1/2+η))^2 by
          nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), sqrt_nonneg 2,
            show 0 ≤ √(8*B)*√(T⁻¹)*M^(1/2+η) by positivity])).trans_eq ?_
      exact sqrt_sq (by positivity)
    _ = _ := by
      dsimp [W, w, M, B]
      rw [show ρ+1/2+η = ρ+(1/2+η) by ring, rpow_add (by positivity : (0:ℝ) < 2^j) ρ (1/2+η)]
      ring

theorem dirichletSeries_moment {ρ r₁ η : ℝ} (hr₁ : 0 < r₁) (hr₁' : r₁ < 1) (hρ : ρ ≤ r₁)
    (hη : 0 < η) (hr : 0 < ρ+1/2+η) (hr' : ρ+1/2+η < 1) :
    ∃ C ≥ (0:ℝ), ∀ K Q T : ℝ, 0 ≤ K → 1 ≤ Q → 0 < T → ∀ c : ℕ → ℂ, c 0 = 0 →
      Summable (fun n => ‖c n‖) →
      (∀ j, ∑ n ∈ degreeDyadicInterval j, ‖c n‖^2 ≤
        (K * min 1 (Q/(2:ℝ)^j) * ((2:ℝ)^j)^ρ)^2) →
      normalizedSecondMoment (fun t => ∑' n : ℕ, c n *
        Complex.exp (((log (n:ℝ) : ℂ) * Complex.I) * (t : ℂ))) T ≤
        K * C * (Q^r₁ + √(T⁻¹)*Q^(ρ+1/2+η)) := by
  let r := ρ+1/2+η
  let B := 1+log 2+(2*η)⁻¹
  let C₁ := (2:ℝ)^r₁/((2:ℝ)^r₁-1)+(1-(2:ℝ)^(r₁-1))⁻¹
  let C₂ := (2:ℝ)^r/((2:ℝ)^r-1)+(1-(2:ℝ)^(r-1))⁻¹
  have hC₁ : 0 ≤ C₁ := by
    have h := (one_lt_rpow one_lt_two hr₁).le
    have h' := rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith : r₁-1 ≤ 0)
    dsimp [C₁]
    positivity
  have hC₂ : 0 ≤ C₂ := by
    have h := (one_lt_rpow one_lt_two hr).le
    have h' := rpow_le_one_of_one_le_of_nonpos one_le_two (by dsimp [r]; linarith : r-1 ≤ 0)
    dsimp [C₂]
    positivity
  have hB : 0 ≤ B := add_nonneg (add_nonneg zero_le_one (log_nonneg (by norm_num)))
    (inv_nonneg.mpr (by positivity))
  refine ⟨√2*C₁+√(8*B)*C₂, by positivity, ?_⟩
  intro K Q T hK hQ hT c hc₀ hsc hblock
  have hQ₀ := zero_lt_one.trans_le hQ
  let f (t : ℝ) (n : ℕ) := c n*Complex.exp (((log (n:ℝ):ℂ)*Complex.I)*(t:ℂ))
  let g (j : ℕ) (t : ℝ) := ∑ n ∈ degreeDyadicInterval j, f t n
  have hf (t : ℝ) (n : ℕ) : ‖f t n‖ = ‖c n‖ := by
    unfold f
    rw [norm_mul, Complex.norm_exp]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, exp_zero, mul_one]
  have hgroup (t : ℝ) : HasSum (fun j => g j t) (∑' n : ℕ, f t n) :=
    degreeDyadic_series (by simp [f, hc₀]) ((hsc.congr (fun n => (hf t n).symm)).of_norm)
  let bound (j : ℕ) := ∑ n ∈ degreeDyadicInterval j, ‖c n‖
  have hsum : Summable bound := by
    have hsum := degreeDyadic_series (F := fun n => (‖c n‖:ℂ))
      (by simp [hc₀]) (Complex.summable_ofReal.mpr hsc)
    exact Complex.summable_ofReal.mp (hsum.summable.congr (fun j => by simp [bound]))
  have hg j : Continuous (g j) := continuous_finsetSum _ (fun n _ => by unfold f; fun_prop)
  have hnorm j t : ‖g j t‖ ≤ bound j :=
    (norm_sum_le _ _).trans_eq (sum_congr rfl (fun n _ => hf t n))
  have hs₁ := dyadic_soft_cutoff_bound hQ hr₁ hr₁'
  have hs₂ := dyadic_soft_cutoff_bound hQ hr hr'
  change normalizedSecondMoment (fun t => ∑' n : ℕ, f t n) T ≤ _
  simp_rw [← (hgroup _).tsum_eq]
  refine normalizedSecondMoment_tsum_bound hg hT hsum hnorm (fun N => ?_)
  let M (j : ℕ) := (2:ℝ)^j
  have heach (j : ℕ) : normalizedSecondMoment (g j) T ≤
      K*(√2*((M j)^r₁*min 1 (Q/M j)) + √(8*B)*√T⁻¹*((M j)^r*min 1 (Q/M j))) := by
    refine (dirichletBlock_moment c hK hQ₀.le hT hη (hblock j)).trans ?_
    have hM : 1 ≤ M j := one_le_pow₀ (by norm_num)
    have hw : 0 ≤ min 1 (Q/M j) := le_min zero_le_one (by positivity)
    have hρ' : (M j)^ρ ≤ (M j)^r₁ := rpow_le_rpow_of_exponent_le hM hρ
    change K * min 1 (Q/M j) * (√2*(M j)^ρ + √(8*B)*√(T⁻¹)*(M j)^r) ≤ _
    have := mul_le_mul_of_nonneg_left hρ' (show 0 ≤ K*min 1 (Q/M j)*√2 by positivity)
    nlinarith [show 0 ≤ K*min 1 (Q/M j)*(√(8*B)*√(T⁻¹)*(M j)^r) by positivity]
  refine (sum_le_sum (fun j _ => heach j)).trans ?_
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
  have hp₁ : ∑ j ∈ range N, (M j)^r₁*min 1 (Q/M j) ≤ C₁*Q^r₁ :=
    (hs₁.1.sum_le_tsum _ (fun j _ => by positivity)).trans hs₁.2
  have hp₂ : ∑ j ∈ range N, (M j)^r*min 1 (Q/M j) ≤ C₂*Q^r :=
    (hs₂.1.sum_le_tsum _ (fun j _ => by positivity)).trans hs₂.2
  have h₁ := mul_le_mul_of_nonneg_left hp₁ (sqrt_nonneg 2)
  have h₂ := mul_le_mul_of_nonneg_left hp₂ (show 0 ≤ √(8*B)*√T⁻¹ by positivity)
  calc
    _ ≤ K*(√2*(C₁*Q^r₁) + √(8*B)*√T⁻¹*(C₂*Q^r)) :=
      mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hK
    _ ≤ _ := by
      have hq₁ : 0 ≤ Q^r₁ := by positivity
      have hq₂ : 0 ≤ √(T⁻¹)*Q^r := by positivity
      change _ ≤ K*(√2*C₁+√(8*B)*C₂)*(Q^r₁+√(T⁻¹)*Q^r)
      have : √2*(C₁*Q^r₁) + √(8*B)*√T⁻¹*(C₂*Q^r) ≤ (√2*C₁+√(8*B)*C₂)*(Q^r₁+√(T⁻¹)*Q^r) := by
        nlinarith [mul_nonneg (mul_nonneg (sqrt_nonneg 2) hC₁) hq₂,
          mul_nonneg (mul_nonneg (sqrt_nonneg (8*B)) hC₂) hq₁]
      nlinarith [mul_le_mul_of_nonneg_left this hK]

end Selberg
