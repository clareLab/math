module

public import B0077.ProductBasis.Main
public import B0077.States.Rank
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace B0077

open Filter Topology

theorem continuous_truncatedQaryEntropy (d : ℕ) : Continuous (truncatedQaryEntropy d) :=
  Real.qaryEntropy_continuous.comp (continuous_const.min continuous_id)

section Coefficients

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
theorem star_dotProduct_eq_star (ψ w : κ → ℂ) : star ψ ⬝ᵥ w = star (star w ⬝ᵥ ψ) := by
  simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem star_sub_sum_dotProduct (b : κ → κ → ℂ)
    (hb : ∀ x y, star (b x) ⬝ᵥ b y = if x = y then 1 else 0) (ψ : κ → ℂ) (S : Finset κ) :
    star (ψ - ∑ x ∈ S, (star (b x) ⬝ᵥ ψ) • b x) ⬝ᵥ (ψ - ∑ x ∈ S, (star (b x) ⬝ᵥ ψ) • b x) =
      star ψ ⬝ᵥ ψ - ∑ x ∈ S, star (star (b x) ⬝ᵥ ψ) * (star (b x) ⬝ᵥ ψ) := by
  have h1 : star (∑ x ∈ S, (star (b x) ⬝ᵥ ψ) • b x) ⬝ᵥ ψ =
      ∑ x ∈ S, star (star (b x) ⬝ᵥ ψ) * (star (b x) ⬝ᵥ ψ) := by
    rw [star_sum, sum_dotProduct]
    simp only [star_smul, smul_dotProduct, smul_eq_mul]
  have h2 : star ψ ⬝ᵥ ∑ x ∈ S, (star (b x) ⬝ᵥ ψ) • b x =
      ∑ x ∈ S, star (star (b x) ⬝ᵥ ψ) * (star (b x) ⬝ᵥ ψ) := by
    rw [dotProduct_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [dotProduct_smul, smul_eq_mul, star_dotProduct_eq_star ψ (b x)]
    exact mul_comm _ _
  have h3 : star (∑ x ∈ S, (star (b x) ⬝ᵥ ψ) • b x) ⬝ᵥ ∑ x ∈ S, (star (b x) ⬝ᵥ ψ) • b x =
      ∑ x ∈ S, star (star (b x) ⬝ᵥ ψ) * (star (b x) ⬝ᵥ ψ) := by
    rw [star_sum, sum_dotProduct]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [dotProduct_sum]
    simp only [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, hb, mul_ite, mul_one,
      mul_zero]
    rw [Finset.sum_ite_eq S x, ite_eq_left hx]
    exact mul_comm _ _
  rw [star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, h1, h2, h3]
  ring

end Coefficients

theorem productVector_smul_first {n : ℕ} {D : Fin n → ℕ} (hn : 0 < n) (c : ℂ)
    (w : ∀ i, Fin (D i) → ℂ) :
    productVector (fun (i : Fin n) (a : Fin (D i)) => (if (i : ℕ) = 0 then c else 1) * w i a) =
      c • productVector w := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  funext x
  simp only [productVector, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
  congr 1
  rw [Fin.prod_univ_succ]
  simp

theorem sum_filter_le_div {κ : Type*} [Fintype κ] (p : κ → ℝ) (hp0 : ∀ x, 0 ≤ p x)
    (hp1 : ∀ x, p x ≤ 1) {h : ℝ} (hh : 0 < h) :
    ∑ x ∈ Finset.univ.filter (fun x => ¬ Real.exp (-h) ≤ p x), p x ≤
      (∑ x, Real.negMulLog (p x)) / h := by
  rw [le_div_iff₀ hh, Finset.sum_mul]
  calc ∑ x ∈ Finset.univ.filter (fun x => ¬ Real.exp (-h) ≤ p x), p x * h
      ≤ ∑ x ∈ Finset.univ.filter (fun x => ¬ Real.exp (-h) ≤ p x), Real.negMulLog (p x) := by
        refine Finset.sum_le_sum fun x hx => ?_
        have hlt : p x < Real.exp (-h) := not_le.mp (Finset.mem_filter.mp hx).2
        rcases (hp0 x).eq_or_lt with h0 | hpos
        · rw [← h0, zero_mul, Real.negMulLog_zero]
        · have hl : Real.log (p x) < -h := by
            have := Real.log_lt_log hpos hlt
            rwa [Real.log_exp] at this
          rw [Real.negMulLog]
          nlinarith
    _ ≤ ∑ x, Real.negMulLog (p x) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun x _ _ => Real.negMulLog_nonneg (hp0 x) (hp1 x)

theorem card_filter_le_exp {κ : Type*} [Fintype κ] (p : κ → ℝ) (hp0 : ∀ x, 0 ≤ p x)
    (hsum : ∑ x, p x = 1) (h : ℝ) :
    ((Finset.univ.filter (fun x => Real.exp (-h) ≤ p x)).card : ℝ) ≤ Real.exp h := by
  have h1 : ((Finset.univ.filter (fun x => Real.exp (-h) ≤ p x)).card : ℝ) * Real.exp (-h) ≤
      ∑ x, p x := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    calc ∑ _x ∈ Finset.univ.filter (fun x => Real.exp (-h) ≤ p x), Real.exp (-h)
        ≤ ∑ x ∈ Finset.univ.filter (fun x => Real.exp (-h) ≤ p x), p x :=
          Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2
      _ ≤ ∑ x, p x :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ => hp0 x
  rw [hsum] at h1
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos h).le
  rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at h2

theorem logb_two_natCast_nonneg (K : ℕ) : 0 ≤ Real.logb 2 K := by
  rcases Nat.eq_zero_or_pos K with h | h
  · rw [h, Nat.cast_zero, Real.logb_zero]
  · exact Real.logb_nonneg one_lt_two (by exact_mod_cast h)

theorem sublinearEntropyIffProductApproximation :
    Statements.SublinearEntropyIffProductApproximation := by
  intro d hd D hD ψ hψ
  have hl := Real.log_pos one_lt_two
  constructor
  · intro hE
    choose v hv₁ hv₂ using fun n => exists_productBasis hd n (D n) (hD n) (ψ n) (hψ n)
    obtain ⟨p, hpdef⟩ : ∃ p : ∀ n, (∀ i, Fin (D n i)) → ℝ,
        p = fun n x => ‖star (productVector (v n x)) ⬝ᵥ ψ n‖ ^ 2 := ⟨_, rfl⟩
    obtain ⟨H, hHdef⟩ : ∃ H : ℕ → ℝ, H = fun n => ∑ x, Real.negMulLog (p n x) := ⟨_, rfl⟩
    obtain ⟨h, hhdef⟩ : ∃ h : ℕ → ℝ, h = fun n => n * Real.sqrt (H n / n + 1 / n) := ⟨_, rfl⟩
    obtain ⟨L, hLdef⟩ : ∃ L : ∀ n, Finset (∀ i, Fin (D n i)),
        L = fun n => Finset.univ.filter (fun x => Real.exp (-h n) ≤ p n x) := ⟨_, rfl⟩
    have hp0 : ∀ n x, 0 ≤ p n x := fun n x => by
      simp only [hpdef]
      positivity
    have hp1 : ∀ n, ∑ x, p n x = 1 := fun n => by
      have e := sum_norm_sq_inner_eq (fun x => productVector (v n x)) (hv₁ n) (ψ n)
      rw [hψ n] at e
      simp only [hpdef]
      exact_mod_cast e
    have hp1' : ∀ n x, p n x ≤ 1 := fun n x => by
      rw [← hp1 n]
      exact Finset.single_le_sum (fun y _ => hp0 n y) (Finset.mem_univ x)
    have hHsum : ∀ n, ∑ x, Real.negMulLog (p n x) = H n := fun n => by rw [hHdef]
    have hH0 : ∀ n, 0 ≤ H n := fun n => by
      rw [← hHsum]
      exact Finset.sum_nonneg fun x _ => Real.negMulLog_nonneg (hp0 n x) (hp1' n x)
    have hHle : ∀ n, H n ≤
        n * truncatedQaryEntropy d (500 * averageEntanglementEntropy (ψ n) / n) := fun n => by
      rw [← hHsum, hpdef]
      exact hv₂ n
    have ha : Tendsto (fun n : ℕ => H n / n) atTop (𝓝 0) := by
      have hT : Tendsto (fun n : ℕ => truncatedQaryEntropy d
          (500 * averageEntanglementEntropy (ψ n) / n)) atTop (𝓝 0) := by
        have h0 := (continuous_truncatedQaryEntropy d).tendsto 0
        rw [truncatedQaryEntropy_zero hd] at h0
        refine h0.comp ?_
        have h5 := hE.const_mul 500
        rw [mul_zero] at h5
        exact h5.congr fun n => by ring
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT ?_ ?_
      · exact Eventually.of_forall fun n => div_nonneg (hH0 n) (Nat.cast_nonneg n)
      · filter_upwards [eventually_gt_atTop 0] with n hn
        have hn' : (0 : ℝ) < n := by exact_mod_cast hn
        exact (div_le_iff₀ hn').mpr (by linarith [hHle n])
    have hhn : ∀ n, 0 < n → h n / n = Real.sqrt (H n / n + 1 / n) := fun n hn => by
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      simp only [hhdef]
      exact mul_div_cancel_left₀ _ hn'.ne'
    have hh : ∀ n, 0 < n → 0 < h n := fun n hn => by
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      simp only [hhdef]
      refine mul_pos hn' (Real.sqrt_pos.mpr ?_)
      have := div_nonneg (hH0 n) hn'.le
      have := one_div_pos.mpr hn'
      linarith
    refine ⟨fun n => (L n).card, fun n k => fun (i : Fin n) (a : Fin (D n i)) =>
      (if (i : ℕ) = 0 then star (productVector (v n ((L n).equivFin.symm k).1)) ⬝ᵥ ψ n else 1) *
        v n ((L n).equivFin.symm k).1 i a, ?_, ?_⟩
    · have hsum : ∀ n, 0 < n → ∑ k, productVector (fun (i : Fin n) (a : Fin (D n i)) =>
          (if (i : ℕ) = 0 then star (productVector (v n ((L n).equivFin.symm k).1)) ⬝ᵥ ψ n
            else 1) * v n ((L n).equivFin.symm k).1 i a) =
          ∑ x ∈ L n, (star (productVector (v n x)) ⬝ᵥ ψ n) • productVector (v n x) := by
        intro n hn
        simp only [productVector_smul_first hn]
        rw [← Finset.sum_coe_sort (L n)]
        exact Equiv.sum_comp (L n).equivFin.symm
          (fun x : L n => (star (productVector (v n x.1)) ⬝ᵥ ψ n) • productVector (v n x.1))
      have hnorm : ∀ n, 0 < n → ∑ w, ‖(ψ n - ∑ k, productVector
          (fun (i : Fin n) (a : Fin (D n i)) =>
          (if (i : ℕ) = 0 then star (productVector (v n ((L n).equivFin.symm k).1)) ⬝ᵥ ψ n
            else 1) * v n ((L n).equivFin.symm k).1 i a)) w‖ ^ 2 =
          ∑ x ∈ Finset.univ.filter (fun x => ¬ Real.exp (-h n) ≤ p n x), p n x := by
        intro n hn
        rw [hsum n hn]
        have e := star_sub_sum_dotProduct (fun x => productVector (v n x)) (hv₁ n) (ψ n) (L n)
        rw [star_dotProduct_self_eq] at e
        have e2 : ∀ x, star (star (productVector (v n x)) ⬝ᵥ ψ n) *
            (star (productVector (v n x)) ⬝ᵥ ψ n) = ((p n x : ℝ) : ℂ) := fun x => by
          rw [star_mul_self_eq, hpdef]
        simp only [e2, hψ n] at e
        have e3 : ∑ w, ‖(ψ n - ∑ x ∈ L n, (star (productVector (v n x)) ⬝ᵥ ψ n) •
            productVector (v n x)) w‖ ^ 2 = 1 - ∑ x ∈ L n, p n x := by
          exact_mod_cast e
        rw [e3]
        have hs := Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun x => Real.exp (-h n) ≤ p n x) (p n)
        rw [hp1 n] at hs
        simp only [hLdef]
        linarith
      have htail : ∀ n, 0 < n →
          ∑ x ∈ Finset.univ.filter (fun x => ¬ Real.exp (-h n) ≤ p n x), p n x ≤
            Real.sqrt (H n / n) := by
        intro n hn
        have hn' : (0 : ℝ) < n := by exact_mod_cast hn
        refine (sum_filter_le_div (p n) (hp0 n) (hp1' n) (hh n hn)).trans ?_
        rw [hHsum, div_le_iff₀ (hh n hn)]
        have ha0 : 0 ≤ H n / n := div_nonneg (hH0 n) hn'.le
        have hs1 := Real.mul_self_sqrt ha0
        have hs2 : Real.sqrt (H n / n) ≤ Real.sqrt (H n / n + 1 / n) :=
          Real.sqrt_le_sqrt (by have := one_div_pos.mpr hn'; linarith)
        have hs3 := mul_le_mul_of_nonneg_left hs2 (Real.sqrt_nonneg (H n / n))
        have hn0 := hn'.ne'
        have eH : H n = n * (H n / n) := by field_simp
        simp only [hhdef]
        calc H n = n * (Real.sqrt (H n / n) * Real.sqrt (H n / n)) := by rw [hs1]; exact eH
          _ ≤ n * (Real.sqrt (H n / n) * Real.sqrt (H n / n + 1 / n)) :=
              mul_le_mul_of_nonneg_left hs3 hn'.le
          _ = _ := by ring
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (h := fun n => Real.sqrt (Real.sqrt (H n / n))) ?_ ?_ ?_
      · have h0 := (Real.continuous_sqrt.comp Real.continuous_sqrt).tendsto 0
        simp only [Function.comp_apply, Real.sqrt_zero] at h0
        exact h0.comp ha
      · exact Eventually.of_forall fun n => Real.sqrt_nonneg _
      · filter_upwards [eventually_gt_atTop 0] with n hn
        unfold euclideanNorm
        refine Real.sqrt_le_sqrt ?_
        exact (hnorm n hn).le.trans (htail n hn)
    · have hK : ∀ n, 0 < n →
          Real.logb 2 (L n).card / n ≤ Real.sqrt (H n / n + 1 / n) / Real.log 2 := by
        intro n hn
        have hn' : (0 : ℝ) < n := by exact_mod_cast hn
        have hc : ((L n).card : ℝ) ≤ Real.exp (h n) := by
          simp only [hLdef]
          exact card_filter_le_exp (p n) (hp0 n) (hp1 n) (h n)
        have hlog : Real.log (L n).card ≤ h n := by
          rcases Nat.eq_zero_or_pos (L n).card with h0 | hpos
          · rw [h0, Nat.cast_zero, Real.log_zero]
            exact (hh n hn).le
          · have := Real.log_le_log (by exact_mod_cast hpos) hc
            rwa [Real.log_exp] at this
        calc Real.logb 2 (L n).card / n = Real.log (L n).card / n / Real.log 2 := by
              rw [Real.logb]
              ring
          _ ≤ h n / n / Real.log 2 :=
              div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hlog hn'.le) hl.le
          _ = _ := by rw [hhn n hn]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (h := fun n : ℕ => Real.sqrt (H n / n + 1 / n) / Real.log 2) ?_ ?_ ?_
      · have h1 := ha.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
        rw [add_zero] at h1
        have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
        rw [Real.sqrt_zero] at h2
        have h3 := h2.div_const (Real.log 2)
        rw [zero_div] at h3
        exact h3
      · exact Eventually.of_forall fun n =>
          div_nonneg (logb_two_natCast_nonneg _) (Nat.cast_nonneg n)
      · filter_upwards [eventually_gt_atTop 0] with n hn
        exact hK n hn
  · rintro ⟨K, u, hε, hK⟩
    have hd1 : 1 ≤ d := by omega
    have hbound : ∀ n, 0 < n → averageEntanglementEntropy (ψ n) / n ≤
        1 / n + Real.logb 2 (K n) / n +
          euclideanNorm (ψ n - ∑ k, productVector (u n k)) ^ 2 * Real.logb 2 d := by
      intro n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hA : ∀ A : Finset (Fin n), vonNeumannEntropy (reducedState (ψ n) A) ≤
          1 + Real.logb 2 (K n) + euclideanNorm (ψ n - ∑ k, productVector (u n k)) ^ 2 *
            (n * Real.logb 2 d) := by
        intro A
        refine (vonNeumannEntropy_reducedState_le_of_sum (hψ n) (u n) A).trans ?_
        have hc := logb_card_le hd1 (hD n) A
        rw [Fintype.card_fin] at hc
        have := mul_le_mul_of_nonneg_left hc
          (sq_nonneg (euclideanNorm (ψ n - ∑ k, productVector (u n k))))
        linarith
      have hE : averageEntanglementEntropy (ψ n) ≤
          1 + Real.logb 2 (K n) + euclideanNorm (ψ n - ∑ k, productVector (u n k)) ^ 2 *
            (n * Real.logb 2 d) := by
        rw [averageEntanglementEntropy, div_le_iff₀ (by positivity)]
        calc ∑ A : Finset (Fin n), vonNeumannEntropy (reducedState (ψ n) A)
            ≤ ∑ _A : Finset (Fin n), (1 + Real.logb 2 (K n) +
              euclideanNorm (ψ n - ∑ k, productVector (u n k)) ^ 2 * (n * Real.logb 2 d)) :=
              Finset.sum_le_sum fun A _ => hA A
          _ = _ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
                nsmul_eq_mul]
              push_cast
              ring
      rw [div_le_iff₀ hn']
      have e : (1 / (n : ℝ) + Real.logb 2 (K n) / n +
          euclideanNorm (ψ n - ∑ k, productVector (u n k)) ^ 2 * Real.logb 2 d) * n =
          1 + Real.logb 2 (K n) + euclideanNorm (ψ n - ∑ k, productVector (u n k)) ^ 2 *
            (n * Real.logb 2 d) := by
        rw [add_mul, add_mul, one_div, inv_mul_cancel₀ hn'.ne', div_mul_cancel₀ _ hn'.ne']
        ring
      rw [e]
      exact hE
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (h := fun n : ℕ => 1 / (n : ℝ) + Real.logb 2 (K n) / n +
        euclideanNorm (ψ n - ∑ k, productVector (u n k)) ^ 2 * Real.logb 2 d) ?_ ?_ ?_
    · have h1 := ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).add hK).add
        ((hε.pow 2).mul_const (Real.logb 2 d))
      simp only [add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_mul] at h1
      exact h1
    · exact Eventually.of_forall fun n => div_nonneg
        (averageEntanglementEntropy_nonneg _ (hψ n)) (Nat.cast_nonneg n)
    · filter_upwards [eventually_gt_atTop 0] with n hn
      exact hbound n hn

end B0077
