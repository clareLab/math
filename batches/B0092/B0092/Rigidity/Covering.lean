module

public import B0092.Rigidity.Packing
public import B0092.Rigidity.Gram
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace B0092

open Finset Matrix

def indicatorVector {R : Type*} [Zero R] [One R] {n : ℕ} (x : Fin n → Bool) : Fin n → R :=
  fun j => if x j then 1 else 0

theorem sum_norm_sq_eq_re_dotProduct {n : ℕ} (u : Fin n → ℂ) :
    ∑ i, ‖u i‖ ^ 2 = (star u ⬝ᵥ u).re := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem sum_norm_sq_mulVec_eq {n : ℕ} {X V : Matrix (Fin n) (Fin n) ℂ} {τ : Fin n → ℝ}
    (h : Xᴴ * X = V * diagonal (fun k => (τ k : ℂ)) * star V) (z : Fin n → ℂ) :
    ∑ i, ‖(X *ᵥ z) i‖ ^ 2 = ∑ k, τ k * ‖(star V *ᵥ z) k‖ ^ 2 := by
  rw [sum_norm_sq_eq_re_dotProduct, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, h,
    ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
  have h2 : star z ᵥ* V = star (star V *ᵥ z) := by
    rw [star_mulVec, star_eq_conjTranspose, conjTranspose_conjTranspose]
  rw [h2]
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply, Complex.re_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem sum_norm_sq_star_mulVec {n : ℕ} {V : Matrix (Fin n) (Fin n) ℂ} (hV : V * star V = 1)
    (z : Fin n → ℂ) : ∑ k, ‖(star V *ᵥ z) k‖ ^ 2 = ∑ k, ‖z k‖ ^ 2 := by
  have h : (star V)ᴴ * star V = 1 * diagonal (fun _ => ((1 : ℝ) : ℂ)) * star 1 := by
    rw [← star_eq_conjTranspose, star_star, hV, Complex.ofReal_one, diagonal_one, one_mul,
      star_one, one_mul]
  rw [sum_norm_sq_mulVec_eq h z, star_one, one_mulVec]
  simp

theorem sum_norm_sq_indicatorVector_sub_le {n : ℕ} (x x' : Fin n → Bool) :
    ∑ k, ‖(indicatorVector x - indicatorVector x' : Fin n → ℂ) k‖ ^ 2 ≤ n := by
  have h : ∀ k, ‖(indicatorVector x - indicatorVector x' : Fin n → ℂ) k‖ ^ 2 ≤ 1 := fun k => by
    simp only [Pi.sub_apply, indicatorVector]
    split_ifs <;> simp
  calc ∑ k, ‖(indicatorVector x - indicatorVector x' : Fin n → ℂ) k‖ ^ 2 ≤ ∑ _k : Fin n, 1 :=
        sum_le_sum fun k _ => h k
    _ = n := by simp

theorem sum_norm_sq_indicatorVector_le {n : ℕ} (x : Fin n → Bool) :
    ∑ k, ‖(indicatorVector x : Fin n → ℂ) k‖ ^ 2 ≤ n := by
  have h : ∀ k, ‖(indicatorVector x : Fin n → ℂ) k‖ ^ 2 ≤ 1 := fun k => by
    simp only [indicatorVector]
    split_ifs <;> simp
  calc ∑ k, ‖(indicatorVector x : Fin n → ℂ) k‖ ^ 2 ≤ ∑ _k : Fin n, 1 := sum_le_sum fun k _ => h k
    _ = n := by simp

theorem log_covering_factor_le {δ τ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hτ : δ ^ 2 < τ) :
    Real.log (Real.sqrt 2 * (Real.sqrt τ / δ + 1)) ≤
      4 * Real.log (8 / δ ^ 2) / δ ^ 2 * Real.log (1 + τ) := by
  have hτ0 : 0 < τ := lt_of_le_of_lt (sq_nonneg δ) hτ
  have hsq : δ < Real.sqrt τ := (Real.lt_sqrt hδ.le).mpr hτ
  have hs1 : 1 ≤ Real.sqrt τ / δ := by rw [le_div_iff₀ hδ, one_mul]; exact hsq.le
  have h2 : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h3 : Real.sqrt 2 * (Real.sqrt τ / δ + 1) ≤ 3 * (Real.sqrt τ / δ) := by
    nlinarith [Real.sqrt_nonneg 2]
  have hlog1 : Real.log (Real.sqrt 2 * (Real.sqrt τ / δ + 1)) ≤
      Real.log 3 + Real.log (Real.sqrt τ / δ) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by positivity) h3
  have hlogs : Real.log (Real.sqrt τ / δ) = Real.log τ / 2 - Real.log δ := by
    rw [Real.log_div (by positivity) hδ.ne', Real.log_sqrt hτ0.le]
  have hL : Real.log (8 / δ ^ 2) = 3 * Real.log 2 - 2 * Real.log δ := by
    rw [Real.log_div (by norm_num) (by positivity), Real.log_pow,
      show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    push_cast
    ring
  have hδlog : Real.log δ ≤ 0 := Real.log_nonpos hδ.le hδ1
  have hlog2 := Real.log_two_gt_d9
  have hlog3 : Real.log 3 ≤ 3 * Real.log 2 := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hδ2 : δ ^ 2 ≤ 1 := by nlinarith
  have hδ2p : 0 < δ ^ 2 := by positivity
  set Lg := Real.log (8 / δ ^ 2) with hLgdef
  have hLg : 2 ≤ Lg := by rw [hL]; nlinarith
  rcases le_or_gt τ 1 with hτ1 | hτ1
  · have hlogτ : Real.log τ ≤ 0 := Real.log_nonpos hτ0.le hτ1
    have hl1 : τ / 2 ≤ Real.log (1 + τ) := by
      have h := Real.log_le_sub_one_of_pos (show 0 < (1 + τ)⁻¹ by positivity)
      rw [Real.log_inv] at h
      have h4 : τ / 2 ≤ 1 - (1 + τ)⁻¹ := by
        rw [show 1 - (1 + τ)⁻¹ = τ / (1 + τ) by field_simp; ring]
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]
        nlinarith
      linarith
    have hkey : 2 * Lg ≤ 4 * Lg / δ ^ 2 * Real.log (1 + τ) := by
      have h5 : 2 * Lg ≤ 4 * Lg / δ ^ 2 * (τ / 2) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ2p]
        nlinarith
      exact h5.trans (mul_le_mul_of_nonneg_left hl1 (by positivity))
    rw [hlogs] at hlog1
    nlinarith
  · have hl2 : Real.log 2 ≤ Real.log (1 + τ) := Real.log_le_log (by norm_num) (by linarith)
    have hlt : Real.log τ ≤ Real.log (1 + τ) := Real.log_le_log hτ0 (by linarith)
    have hl0 : 0 ≤ Real.log (1 + τ) := by linarith
    have h6 : 4 * Lg * Real.log (1 + τ) ≤ 4 * Lg / δ ^ 2 * Real.log (1 + τ) :=
      mul_le_mul_of_nonneg_right (le_div_self (by positivity) hδ2p hδ2) hl0
    have h7 : 2 * Lg * Real.log 2 ≤ 2 * Lg * Real.log (1 + τ) :=
      mul_le_mul_of_nonneg_left hl2 (by positivity)
    have h8 : 2 * 2 * Real.log (1 + τ) ≤ 2 * Lg * Real.log (1 + τ) :=
      mul_le_mul_of_nonneg_right (by linarith) hl0
    have h9 : Lg ≤ 2 * Lg * Real.log 2 := by nlinarith
    rw [hlogs] at hlog1
    nlinarith

theorem sum_equiv_prod_bool {n m : ℕ} (L : Finset (Fin n)) (e : {k // k ∈ L} × Bool ≃ Fin m)
    (G : {k // k ∈ L} × Bool → ℝ) :
    ∑ q, G (e.symm q) = ∑ k : {k // k ∈ L}, (G (k, true) + G (k, false)) := by
  rw [Equiv.sum_comp e.symm G, Fintype.sum_prod_type]
  simp

theorem exists_fin_map_residual {n : ℕ} (R V : Matrix (Fin n) (Fin n) ℂ) (τ : Fin n → ℝ)
    (hV : V * star V = 1) (hτ : ∀ k, 0 ≤ τ k)
    (hR : Rᴴ * R = V * diagonal (fun k => (τ k : ℂ)) * star V) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) :
    ∃ N : ℕ, (N : ℝ) ≤ Real.exp (8 * Real.log (8 / δ ^ 2) / δ ^ 2 * ∑ k, Real.log (1 + τ k)) ∧
      ∃ f : (Fin n → Bool) → Fin N, ∀ x x', f x = f x' →
        ∑ i, ‖(R *ᵥ (indicatorVector x - indicatorVector x')) i‖ ^ 2 ≤ 17 * δ ^ 2 * n := by
  classical
  have hLg : 0 < Real.log (8 / δ ^ 2) := by
    apply Real.log_pos
    rw [lt_div_iff₀ (by positivity), one_mul]
    nlinarith
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    refine ⟨1, ?_, fun _ => 0, fun x x' _ => by simp⟩
    simp
  obtain ⟨L, hLdef⟩ : ∃ L : Finset (Fin n), L = univ.filter fun k => δ ^ 2 < τ k := ⟨_, rfl⟩
  have hτL : ∀ k ∈ L, δ ^ 2 < τ k := fun k hk => by rw [hLdef] at hk; exact (mem_filter.mp hk).2
  obtain ⟨m, ⟨e⟩⟩ : ∃ m : ℕ, Nonempty ({k // k ∈ L} × Bool ≃ Fin m) :=
    ⟨_, ⟨Fintype.equivFin _⟩⟩
  obtain ⟨w, hw⟩ : ∃ w : (Fin n → Bool) → Fin n → ℂ,
      w = fun x => star V *ᵥ indicatorVector x := ⟨_, rfl⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn'
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ, β = δ * Real.sqrt n := ⟨_, rfl⟩
  have hβ : 0 < β := by rw [hβdef]; exact mul_pos hδ hsn
  have hβ2 : β ^ 2 = δ ^ 2 * n := by rw [hβdef, mul_pow, Real.sq_sqrt hn'.le]
  have hτq : ∀ q, δ ^ 2 < τ (e.symm q).1 := fun q => hτL _ (e.symm q).1.2
  have hτq0 : ∀ q, 0 < τ (e.symm q).1 := fun q => lt_of_le_of_lt (sq_nonneg δ) (hτq q)
  have hsq : ∀ q, 0 < Real.sqrt (τ (e.symm q).1) := fun q => Real.sqrt_pos.mpr (hτq0 q)
  obtain ⟨p, hp⟩ : ∃ p : (Fin n → Bool) → Fin m → ℝ, p = fun x q =>
      Real.sqrt (τ (e.symm q).1) *
        (if (e.symm q).2 then (w x (e.symm q).1).re else (w x (e.symm q).1).im) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : Fin m → ℝ, a = fun q => Real.sqrt (τ (e.symm q).1) * Real.sqrt n :=
    ⟨_, rfl⟩
  have hapos : ∀ q, 0 < a q := fun q => by rw [ha]; exact mul_pos (hsq q) hsn
  have hwnorm : ∀ x, ∑ k, ‖w x k‖ ^ 2 ≤ n := fun x => by
    rw [hw]
    exact (sum_norm_sq_star_mulVec hV _).trans_le (sum_norm_sq_indicatorVector_le x)
  obtain ⟨Y, hYsub, hYsep, hYcov⟩ := exists_separated_cover univ p hβ
  have hYell : ∀ y ∈ Y, ∑ q, (y q / a q) ^ 2 ≤ 1 := by
    intro y hy
    obtain ⟨x, -, rfl⟩ := mem_image.mp (hYsub hy)
    have hq : ∀ q, (p x q / a q) ^ 2 = (if (e.symm q).2 then (w x (e.symm q).1).re ^ 2
        else (w x (e.symm q).1).im ^ 2) / n := by
      intro q
      rw [hp, ha]
      simp only
      rw [mul_div_mul_left _ _ (hsq q).ne', div_pow, Real.sq_sqrt hn'.le]
      split_ifs <;> rfl
    simp only [hq]
    rw [← sum_div, div_le_one hn']
    have h1 := sum_equiv_prod_bool L e (fun i =>
      if i.2 then (w x i.1).re ^ 2 else (w x i.1).im ^ 2)
    rw [h1]
    calc ∑ k : {k // k ∈ L}, ((if (k, true).2 then (w x (k, true).1).re ^ 2
          else (w x (k, true).1).im ^ 2) + (if (k, false).2 then (w x (k, false).1).re ^ 2
          else (w x (k, false).1).im ^ 2)) = ∑ k ∈ L, ‖w x k‖ ^ 2 := by
          rw [← sum_coe_sort L]
          refine sum_congr rfl fun k _ => ?_
          simp only [↓reduceIte, Bool.false_eq_true]
          rw [Complex.sq_norm, Complex.normSq_apply]
          ring
      _ ≤ ∑ k, ‖w x k‖ ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ L) fun _ _ _ => sq_nonneg _
      _ ≤ n := hwnorm x
  have hcard := card_mul_pow_le_of_separated a hapos hβ Y hYell hYsep
  choose! cen hcen1 hcen2 using hYcov
  refine ⟨Y.card, ?_, fun x => Y.equivFin ⟨cen x, hcen1 x (mem_univ _)⟩, ?_⟩
  · have hprod : (Y.card : ℝ) ≤ ∏ q, (Real.sqrt 2 * (a q + β) / β) := by
      rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin, le_div_iff₀ (pow_pos hβ m)]
      exact hcard
    have hfac : ∀ q, Real.sqrt 2 * (a q + β) / β ≤
        Real.exp (4 * Real.log (8 / δ ^ 2) / δ ^ 2 * Real.log (1 + τ (e.symm q).1)) := by
      intro q
      have hq : Real.sqrt 2 * (a q + β) / β =
          Real.sqrt 2 * (Real.sqrt (τ (e.symm q).1) / δ + 1) := by
        rw [ha, hβdef]
        field_simp
      rw [hq, ← Real.log_le_iff_le_exp (by positivity)]
      exact log_covering_factor_le hδ hδ1 (hτq q)
    refine hprod.trans ((prod_le_prod₀ (fun q _ => div_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (add_pos (hapos q) hβ).le) hβ.le) fun q _ => hfac q).trans ?_)
    rw [← Real.exp_sum, Real.exp_le_exp]
    have h1 := sum_equiv_prod_bool L e (fun i =>
      4 * Real.log (8 / δ ^ 2) / δ ^ 2 * Real.log (1 + τ i.1))
    rw [h1]
    calc ∑ k : {k // k ∈ L}, (4 * Real.log (8 / δ ^ 2) / δ ^ 2 * Real.log (1 + τ (k, true).1) +
          4 * Real.log (8 / δ ^ 2) / δ ^ 2 * Real.log (1 + τ (k, false).1)) =
          8 * Real.log (8 / δ ^ 2) / δ ^ 2 * ∑ k ∈ L, Real.log (1 + τ k) := by
          rw [mul_sum, ← sum_coe_sort L]
          refine sum_congr rfl fun k _ => ?_
          ring
      _ ≤ 8 * Real.log (8 / δ ^ 2) / δ ^ 2 * ∑ k, Real.log (1 + τ k) :=
          mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ L)
            fun k _ _ => Real.log_nonneg (by linarith [hτ k])) (by positivity)
  · intro x x' hf
    have hc : cen x = cen x' := congrArg Subtype.val (Y.equivFin.injective hf)
    have hdist : sqDist (p x) (p x') < 16 * β ^ 2 := by
      have h1 := hcen2 x (mem_univ _)
      have h2 := hcen2 x' (mem_univ _)
      rw [hc] at h1
      have h3 := sqDist_le_two_mul (p x) (cen x') (p x')
      rw [sqDist_comm (cen x') (p x')] at h3
      linarith
    have hd : star V *ᵥ (indicatorVector x - indicatorVector x') = w x - w x' := by
      rw [hw, mulVec_sub]
    rw [sum_norm_sq_mulVec_eq hR, hd, ← sum_filter_add_sum_filter_not univ
      (fun k => δ ^ 2 < τ k), ← hLdef]
    have hbig : ∑ k ∈ L, τ k * ‖(w x - w x') k‖ ^ 2 = sqDist (p x) (p x') := by
      have h1 := sum_equiv_prod_bool L e (fun i =>
        if i.2 then τ i.1 * ((w x i.1).re - (w x' i.1).re) ^ 2
        else τ i.1 * ((w x i.1).im - (w x' i.1).im) ^ 2)
      have hq : ∀ q, (p x q - p x' q) ^ 2 =
          (if (e.symm q).2 then τ (e.symm q).1 * ((w x (e.symm q).1).re -
            (w x' (e.symm q).1).re) ^ 2
          else τ (e.symm q).1 * ((w x (e.symm q).1).im - (w x' (e.symm q).1).im) ^ 2) := by
        intro q
        rw [hp]
        simp only
        split_ifs <;> rw [← mul_sub, mul_pow, Real.sq_sqrt (hτq0 q).le]
      unfold sqDist
      simp only [hq]
      rw [h1, ← sum_coe_sort L]
      refine sum_congr rfl fun k _ => ?_
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [Complex.sq_norm, Complex.normSq_apply, Pi.sub_apply, Complex.sub_re, Complex.sub_im]
      ring
    have hsmall : ∑ k ∈ univ.filter (fun k => ¬ δ ^ 2 < τ k), τ k * ‖(w x - w x') k‖ ^ 2 ≤
        δ ^ 2 * n := by
      calc ∑ k ∈ univ.filter (fun k => ¬ δ ^ 2 < τ k), τ k * ‖(w x - w x') k‖ ^ 2 ≤
            ∑ k ∈ univ.filter (fun k => ¬ δ ^ 2 < τ k), δ ^ 2 * ‖(w x - w x') k‖ ^ 2 :=
            sum_le_sum fun k hk => mul_le_mul_of_nonneg_right
              (not_lt.mp (mem_filter.mp hk).2) (sq_nonneg _)
        _ ≤ ∑ k, δ ^ 2 * ‖(w x - w x') k‖ ^ 2 :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
        _ = δ ^ 2 * ∑ k, ‖(indicatorVector x - indicatorVector x' : Fin n → ℂ) k‖ ^ 2 := by
            rw [← mul_sum, ← hd, sum_norm_sq_star_mulVec hV]
        _ ≤ δ ^ 2 * n := mul_le_mul_of_nonneg_left
            (sum_norm_sq_indicatorVector_sub_le x x') (sq_nonneg _)
    rw [hbig]
    nlinarith

end B0092
