module

public import B0133.Recurrence

@[expose] public section

namespace B0133

open Finset Function B0057
open scoped BigOperators ComplexConjugate

theorem cubeCorrelationConstant_nonneg (p k : ℕ) [hp : Fact p.Prime] :
    0 ≤ cubeCorrelationConstant p k := by
  have hp1 : (0 : ℝ) ≤ p - 1 := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_lt.le
    linarith
  unfold cubeCorrelationConstant
  exact mul_nonneg (by positivity) (add_nonneg (by positivity)
    (mul_nonneg (mul_nonneg (by positivity) hp1) (by positivity)))

theorem cubeCorrelationBound_cubeCorrelationConstant (p k a b : ℕ) [hp : Fact p.Prime]
    (hk : 1 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : k + 1 ≤ p * a + b)
    (hba : k + 1 ≤ a + p * b) : CubeCorrelationBound p k a b (cubeCorrelationConstant p k) := by
  have hp2 := hp.out.two_le
  have : NeZero p := ⟨hp.out.ne_zero⟩
  set K₂ : ℝ := (binomialRecurrence p 1 : ℝ) with hK₂
  have hK₂0 : 0 ≤ K₂ := Nat.cast_nonneg _
  obtain ⟨C₅, hC₅⟩ : ∃ C₅ : ℝ, C₅ = 2 ^ p * 2 ^ (k + 1) + ∑ i ∈ Ico 1 p,
      ((p.choose i / p : ℕ) : ℝ) * (K₂ * (2 ^ (i - 1) * (2 ^ p * 2 ^ (k + 1)))) := ⟨_, rfl⟩
  have hC₅0 : 0 ≤ C₅ := by
    rw [hC₅]
    exact add_nonneg (by positivity) (sum_nonneg fun i _ =>
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hK₂0 (by positivity)))
  have hCst : cubeCorrelationConstant p k = p / 4 * (C₅ + p * (p - 1) * 2 ^ (k + 2)) := by
    have hs : ∑ i ∈ Ico 1 p,
        ((p.choose i / p : ℕ) : ℝ) * (K₂ * (2 ^ (i - 1) * (2 ^ p * 2 ^ (k + 1)))) =
        2 ^ p * 2 ^ (k + 1) * K₂ * ∑ i ∈ Ico 1 p, ((p.choose i / p : ℕ) : ℝ) * 2 ^ (i - 1) := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    rw [cubeCorrelationConstant, hC₅, hs, ← hK₂]
    ring
  intro X _ _ F hF hF1 Θ f₀ z β K δ y hf₀ hz hβ hpβ hβK hδa hδK hδ hy hH1 hH2
  have hF0 : F 0 = ⊤ := by
    apply top_unique
    rw [← hF1]
    exact hF (Nat.zero_le 1)
  have hdev0 : 0 ≤ cubeDeviation F (k + 1) Θ := cubeDeviation_nonneg _ _ _
  obtain ⟨ε₁, hε₁⟩ : ∃ ε₁ : ℝ, ε₁ = 2 ^ (k + 1) * cubeDeviation F (k + 1) Θ := ⟨_, rfl⟩
  have hε₁0 : 0 ≤ ε₁ := by
    rw [hε₁]
    exact mul_nonneg (by positivity) hdev0
  have hinj : ∀ m n : ℕ, Injective fun w => w + (m • δ w + n • β) := by
    intro m n w w' (h : w + (m • δ w + n • β) = w' + (m • δ w' + n • β))
    have hκ : w' - w ∈ K := by
      have e : w' - w = m • δ w - m • δ w' := by
        calc w' - w = (w' + (m • δ w' + n • β)) - (m • δ w' + n • β) - w := by abel
          _ = (w + (m • δ w + n • β)) - (m • δ w' + n • β) - w := by rw [h]
          _ = m • δ w - m • δ w' := by abel
      rw [e]
      exact K.sub_mem (K.nsmul_mem (hδK w) m) (K.nsmul_mem (hδK w') m)
    have h1 : δ w' = δ w := by
      have := hδ w (w' - w) hκ
      simpa using this
    rw [h1] at h
    exact add_right_cancel h
  obtain ⟨φ, hφ⟩ : ∃ φ : X → UnitAddCircle, ∀ w, φ w = Θ (w + z) - Θ w := ⟨_, fun _ => rfl⟩
  have h1 : ∀ v : X, deviation (fun w => φ (w + v) - φ w) ≤ ε₁ := by
    intro v
    have := deviation_fwdDiff_iter_le F hF hF0 (s := k + 1) (i := 1) (j := 1) (ja := 1)
      (jb := k) le_rfl hk (by omega) (by omega) Θ (fun _ => v)
      (fun _ => by rw [hF1]; exact AddSubgroup.mem_top v) hz (fun m n => add_left_injective _)
    have e : (fun w => φ (w + v) - φ w) = fun w => (fwdDiff v)^[1] ((fwdDiff z)^[1] Θ) w := by
      funext w
      simp only [Function.iterate_one, fwdDiff, hφ]
    rw [e, hε₁]
    exact this
  have h1' : 𝔼 w', 𝔼 w, ‖(AddCircle.toCircle (φ w - φ w') : ℂ) - 1‖ ≤ ε₁ := by
    have hv : 𝔼 v, deviation (fun w => φ (w + v) - φ w) ≤ ε₁ := by
      calc 𝔼 v, deviation (fun w => φ (w + v) - φ w) ≤ 𝔼 _v : X, ε₁ :=
            Finset.expect_le_expect fun v _ => h1 v
        _ = ε₁ := Fintype.expect_const _
    refine Eq.trans_le ?_ hv
    calc 𝔼 w', 𝔼 w, ‖(AddCircle.toCircle (φ w - φ w') : ℂ) - 1‖
        = 𝔼 w', 𝔼 w, ‖(AddCircle.toCircle (φ w' - φ w) : ℂ) - 1‖ := by
          refine Finset.expect_congr rfl fun w' _ => Finset.expect_congr rfl fun w _ => ?_
          rw [← norm_toCircle_neg_sub_one, neg_sub]
      _ = 𝔼 w, 𝔼 w', ‖(AddCircle.toCircle (φ w' - φ w) : ℂ) - 1‖ := Finset.expect_comm _ _ _
      _ = 𝔼 w, 𝔼 v, ‖(AddCircle.toCircle (φ (w + v) - φ w) : ℂ) - 1‖ := by
          refine Finset.expect_congr rfl fun w _ => ?_
          exact (Fintype.expect_equiv (Equiv.addLeft w) _ _ fun v => rfl).symm
      _ = 𝔼 v, 𝔼 w, ‖(AddCircle.toCircle (φ (w + v) - φ w) : ℂ) - 1‖ :=
          Finset.expect_comm _ _ _
  obtain ⟨w', hw'⟩ : ∃ w', 𝔼 w, ‖(AddCircle.toCircle (φ w - φ w') : ℂ) - 1‖ ≤ ε₁ := by
    obtain ⟨w', -, h⟩ := Finset.exists_le_of_expect_le_expect (s := univ) (f := fun _ => ε₁)
      (g := fun w' => 𝔼 w, ‖(AddCircle.toCircle (φ w - φ w') : ℂ) - 1‖) univ_nonempty
      (by rw [Finset.expect_const univ_nonempty]; exact h1')
    exact ⟨w', h⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ‖(AddCircle.toCircle (φ w' - toCircle p 1) : ℂ) - 1‖ :=
    ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; exact norm_nonneg _
  obtain ⟨A, hA⟩ : ∃ A : ℂ, A = 𝔼 w, f₀ w * conj (AddCircle.toCircle (Θ w) : ℂ) := ⟨_, rfl⟩
  have hAB : A = (AddCircle.toCircle (toCircle p 1) : ℂ) * 𝔼 w,
      f₀ w * conj (AddCircle.toCircle (Θ w) : ℂ) * conj (AddCircle.toCircle (φ w) : ℂ) := by
    rw [hA, show (𝔼 w, f₀ w * conj (AddCircle.toCircle (Θ w) : ℂ)) =
      𝔼 w, f₀ (w + z) * conj (AddCircle.toCircle (Θ (w + z)) : ℂ) from
      (expect_add_right (fun w => f₀ w * conj (AddCircle.toCircle (Θ w) : ℂ)) z).symm,
      Finset.mul_expect]
    refine Finset.expect_congr rfl fun w _ => ?_
    rw [hH1 w, show Θ (w + z) = Θ w + φ w by rw [hφ]; abel, coe_toCircle_add, map_mul]
    ring
  have hB : ‖(𝔼 w, f₀ w * conj (AddCircle.toCircle (Θ w) : ℂ) *
      conj (AddCircle.toCircle (φ w) : ℂ)) - conj (AddCircle.toCircle (φ w') : ℂ) * A‖ ≤ ε₁ := by
    rw [hA, Finset.mul_expect, ← Finset.expect_sub_distrib]
    refine (RCLike.norm_expect_le (K := ℝ)).trans
      ((Finset.expect_le_expect fun w _ => ?_).trans hw')
    have e : f₀ w * conj (AddCircle.toCircle (Θ w) : ℂ) * conj (AddCircle.toCircle (φ w) : ℂ) -
        conj (AddCircle.toCircle (φ w') : ℂ) * (f₀ w * conj (AddCircle.toCircle (Θ w) : ℂ)) =
        (f₀ w * conj (AddCircle.toCircle (Θ w) : ℂ)) *
          conj ((AddCircle.toCircle (φ w) : ℂ) - AddCircle.toCircle (φ w')) := by
      rw [map_sub]
      ring
    rw [e, norm_mul, norm_mul, Complex.norm_conj, hf₀, norm_toCircle, one_mul, one_mul,
      Complex.norm_conj, norm_toCircle_sub]
  have h2 : ‖A‖ * r ≤ ε₁ := by
    have hω : conj (AddCircle.toCircle (toCircle p 1) : ℂ) *
        (AddCircle.toCircle (toCircle p 1) : ℂ) = 1 := by
      rw [mul_comm]
      exact mul_conj_toCircle _
    have e1 : ‖A‖ * r = ‖conj (AddCircle.toCircle (φ w') : ℂ) * A -
        conj (AddCircle.toCircle (toCircle p 1) : ℂ) * A‖ := by
      rw [← sub_mul, norm_mul, ← map_sub, Complex.norm_conj, hr, ← norm_toCircle_sub, mul_comm]
    have e2 : conj (AddCircle.toCircle (toCircle p 1) : ℂ) * A = 𝔼 w,
        f₀ w * conj (AddCircle.toCircle (Θ w) : ℂ) * conj (AddCircle.toCircle (φ w) : ℂ) := by
      rw [hAB, ← mul_assoc, hω, one_mul]
    rw [e1, e2, norm_sub_rev]
    exact hB
  have h3 : ∀ m : ℕ, deviation (fun w => Θ (w + m • z) - Θ w - m • toCircle p 1) ≤
      m * (ε₁ + r) := by
    intro m
    induction m with
    | zero => simp [deviation]
    | succ m ih =>
      have heq : ∀ w, Θ (w + (m + 1) • z) - Θ w - (m + 1) • toCircle p 1 =
          (Θ ((w + z) + m • z) - Θ (w + z) - m • toCircle p 1) +
            ((φ w - φ w') + (φ w' - toCircle p 1)) := by
        intro w
        rw [hφ w, succ_nsmul, succ_nsmul, show w + (m • z + z) = w + z + m • z by abel]
        abel
      calc deviation (fun w => Θ (w + (m + 1) • z) - Θ w - (m + 1) • toCircle p 1)
          = deviation (fun w => (Θ ((w + z) + m • z) - Θ (w + z) - m • toCircle p 1) +
            ((φ w - φ w') + (φ w' - toCircle p 1))) := by simp only [heq]
        _ ≤ deviation (fun w => Θ ((w + z) + m • z) - Θ (w + z) - m • toCircle p 1) +
            deviation (fun w => (φ w - φ w') + (φ w' - toCircle p 1)) := deviation_add_le _ _
        _ ≤ m * (ε₁ + r) + (ε₁ + r) := by
          refine add_le_add ?_ ?_
          · exact (deviation_comp_bijective (fun w => Θ (w + m • z) - Θ w - m • toCircle p 1)
              (Equiv.addRight z).bijective).trans_le ih
          · refine (deviation_add_le _ _).trans (add_le_add hw' (le_of_eq ?_))
            rw [hr]
            exact deviation_const _
        _ = (m + 1 : ℕ) * (ε₁ + r) := by push_cast; ring
  have hι : ∀ w, toCircle p (y w) = (y w).val • toCircle p 1 := fun w => by
    rw [← toCircle_mul, mul_one]
  obtain ⟨γ, hγ⟩ : ∃ γ : X → UnitAddCircle, ∀ w,
      γ w = Θ (w + p • δ w) - Θ w - toCircle p (y w) := ⟨_, fun _ => rfl⟩
  have h3' : 2 * deviation γ ≤ p * (p - 1) * (ε₁ + r) := by
    have hpt : ∀ w, ‖(AddCircle.toCircle (γ w) : ℂ) - 1‖ ≤ ∑ m ∈ range p,
        ‖(AddCircle.toCircle (Θ (w + m • z) - Θ w - m • toCircle p 1) : ℂ) - 1‖ := by
      intro w
      rw [hγ w, hH2 w, hι w]
      exact single_le_sum (f := fun m : ℕ =>
        ‖(AddCircle.toCircle (Θ (w + m • z) - Θ w - m • toCircle p 1) : ℂ) - 1‖)
        (fun m _ => norm_nonneg _) (mem_range.2 (ZMod.val_lt (y w)))
    have hsum := congrArg (Nat.cast : ℕ → ℝ) (Finset.sum_range_id_mul_two p)
    push_cast [Nat.cast_sub (show 1 ≤ p by omega)] at hsum
    calc 2 * deviation γ ≤ 2 * 𝔼 w, ∑ m ∈ range p,
          ‖(AddCircle.toCircle (Θ (w + m • z) - Θ w - m • toCircle p 1) : ℂ) - 1‖ :=
          mul_le_mul_of_nonneg_left (Finset.expect_le_expect fun w _ => hpt w) (by norm_num)
      _ = 2 * ∑ m ∈ range p, deviation (fun w => Θ (w + m • z) - Θ w - m • toCircle p 1) := by
          rw [Finset.expect_sum_comm]
          rfl
      _ ≤ 2 * ∑ m ∈ range p, (m : ℝ) * (ε₁ + r) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun m _ => h3 m) (by norm_num)
      _ = (∑ m ∈ range p, (m : ℝ)) * 2 * (ε₁ + r) := by rw [← sum_mul]; ring
      _ = p * (p - 1) * (ε₁ + r) := by rw [hsum]
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : X → UnitAddCircle, ∀ w,
      Φ w = Θ (w + β + p • δ w) - Θ (w + β) - Θ (w + p • δ w) + Θ w := ⟨_, fun _ => rfl⟩
  have h4 : deviation (fun w => Φ w - toCircle p 1) ≤ p * (p - 1) * (ε₁ + r) := by
    have e : ∀ w, Φ w - toCircle p 1 = γ (w + β) - γ w := by
      intro w
      rw [hΦ w, hγ, hγ, hδ w β hβK, hy w, toCircle_add, add_right_comm w β]
      abel
    calc deviation (fun w => Φ w - toCircle p 1) = deviation (fun w => γ (w + β) - γ w) := by
          simp only [e]
      _ ≤ deviation (fun w => γ (w + β)) + deviation γ := deviation_sub_le _ _
      _ = deviation γ + deviation γ :=
          congrArg (· + _) (deviation_comp_bijective γ (Equiv.addRight β).bijective)
      _ ≤ p * (p - 1) * (ε₁ + r) := by linarith
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℕ → X → UnitAddCircle, ∀ i j w,
      G i j w = (fwdDiff (δ w))^[i] ((fwdDiff β)^[j] Θ) w := ⟨_, fun _ _ _ => rfl⟩
  have hC1 : ∀ i j w, G (i + 1) j w = G i j (w + δ w) - G i j w := by
    intro i j w
    rw [hG, hG, hG, hδ w (δ w) (hδK w), Function.iterate_succ_apply']
    rfl
  have hC2 : ∀ i j w, G i (j + 1) w = G i j (w + β) - G i j w := by
    intro i j w
    have hc := congrFun (fwdDiff_iter_comm (δ w) β i 1 ((fwdDiff β)^[j] Θ)) w
    simp only [Function.iterate_one] at hc
    rw [hG, hG, hG, hδ w β hβK, Function.iterate_succ_apply', hc]
    rfl
  have hbijδ : Bijective fun w => w + δ w := Finite.injective_iff_bijective.1 (by
    intro w w' h
    exact hinj 1 0 (by simpa using h))
  have hD1 : ∀ i j, deviation (G (i + 1) j) ≤ 2 * deviation (G i j) := by
    intro i j
    calc deviation (G (i + 1) j) = deviation (fun w => G i j (w + δ w) - G i j w) := by
          rw [funext (hC1 i j)]
      _ ≤ deviation (fun w => G i j (w + δ w)) + deviation (G i j) := deviation_sub_le _ _
      _ = deviation (G i j) + deviation (G i j) :=
          congrArg (· + _) (deviation_comp_bijective (G i j) hbijδ)
      _ = 2 * deviation (G i j) := by ring
  have hD2 : ∀ i j, deviation (G i (j + 1)) ≤ 2 * deviation (G i j) := by
    intro i j
    calc deviation (G i (j + 1)) = deviation (fun w => G i j (w + β) - G i j w) := by
          rw [funext (hC2 i j)]
      _ ≤ deviation (fun w => G i j (w + β)) + deviation (G i j) := deviation_sub_le _ _
      _ = deviation (G i j) + deviation (G i j) :=
          congrArg (· + _) (deviation_comp_bijective (G i j) (Equiv.addRight β).bijective)
      _ = 2 * deviation (G i j) := by ring
  have hR2 : ∀ i l w, ∑ m ∈ range (p + 1), p.choose m • G i (m + l) w = G i l w := by
    intro i l w
    have hc : ∀ n, G i n w = (fwdDiff β)^[n] ((fwdDiff (δ w))^[i] Θ) w := fun n => by
      rw [hG, fwdDiff_iter_comm]
    have hN := shift_eq_sum_fwdDiff_iter β ((fwdDiff β)^[l] ((fwdDiff (δ w))^[i] Θ)) p w
    rw [hpβ, add_zero] at hN
    simp only [hc, Function.iterate_add_apply]
    exact hN.symm
  have hpG : ∀ i, deviation (fun w => p • G i 1 w) ≤ K₂ * deviation (G i p) := fun i =>
    deviation_nsmul_le_binomialRecurrence p (G i) (hD2 i) (hR2 i) 1 le_rfl
  have hmin1 : k + 1 ≤ min p k * a + 1 * b := by
    rcases le_total p k with h | h
    · rw [min_eq_left h]
      linarith
    · rw [min_eq_right h]
      nlinarith
  have hmin2 : k + 1 ≤ 1 * a + min p k * b := by
    rcases le_total p k with h | h
    · rw [min_eq_left h]
      linarith
    · rw [min_eq_right h]
      nlinarith
  have hB1 : deviation (G (min p k) 1) ≤ ε₁ := by
    have := deviation_fwdDiff_iter_le F hF hF0 (s := k + 1) (i := min p k) (j := 1) ha hb
      (by omega) hmin1 Θ δ hδa hβ hinj
    rw [funext (hG (min p k) 1), hε₁]
    exact this
  have hB2 : deviation (G 1 (min p k)) ≤ ε₁ := by
    have := deviation_fwdDiff_iter_le F hF hF0 (s := k + 1) (i := 1) (j := min p k) ha hb
      (by omega) hmin2 Θ δ hδa hβ hinj
    rw [funext (hG 1 (min p k)), hε₁]
    exact this
  have hGp1 : deviation (G p 1) ≤ 2 ^ p * ε₁ := by
    have := deviation_iterate_le (fun i => G i 1) (fun i => hD1 i 1) (min p k) (p - min p k)
    simp only [show min p k + (p - min p k) = p by omega] at this
    refine this.trans ?_
    calc (2 : ℝ) ^ (p - min p k) * deviation (G (min p k) 1) ≤ 2 ^ (p - min p k) * ε₁ := by
          gcongr
      _ ≤ 2 ^ p * ε₁ := by
          gcongr
          · norm_num
          · omega
  have hG1p : deviation (G 1 p) ≤ 2 ^ p * ε₁ := by
    have := deviation_iterate_le (fun j => G 1 j) (fun j => hD2 1 j) (min p k) (p - min p k)
    simp only [show min p k + (p - min p k) = p by omega] at this
    refine this.trans ?_
    calc (2 : ℝ) ^ (p - min p k) * deviation (G 1 (min p k)) ≤ 2 ^ (p - min p k) * ε₁ := by
          gcongr
      _ ≤ 2 ^ p * ε₁ := by
          gcongr
          · norm_num
          · omega
  have hΦG : ∀ w, Φ w = G p 1 w + ∑ i ∈ Ico 1 p, (p.choose i / p) • (p • G i 1 w) := by
    intro w
    have hN := shift_eq_sum_fwdDiff_iter (δ w) ((fwdDiff β)^[1] Θ) p w
    rw [sum_range_succ_eq_add_sum_Ico _ (by omega), Nat.choose_zero_right, one_smul,
      Nat.choose_self, one_smul, Function.iterate_zero_apply] at hN
    have e1 : Φ w = (fwdDiff β)^[1] Θ (w + p • δ w) - (fwdDiff β)^[1] Θ w := by
      rw [hΦ w]
      simp only [Function.iterate_one, fwdDiff]
      rw [add_right_comm w (p • δ w) β]
      abel
    have e2 : ∀ i ∈ Ico 1 p, p.choose i • (fwdDiff (δ w))^[i] ((fwdDiff β)^[1] Θ) w =
        (p.choose i / p) • (p • G i 1 w) := by
      intro i hi
      rw [hG, smul_smul, mul_comm, Nat.mul_div_cancel' (hp.out.dvd_choose_self
        (by have := (mem_Ico.1 hi).1; omega) (mem_Ico.1 hi).2)]
    rw [e1, hN, hG, sum_congr rfl e2]
    abel
  have h5 : deviation Φ ≤ C₅ * cubeDeviation F (k + 1) Θ := by
    have hGip : ∀ i ∈ Ico 1 p, deviation (fun w => (p.choose i / p) • (p • G i 1 w)) ≤
        ((p.choose i / p : ℕ) : ℝ) * (K₂ * (2 ^ (i - 1) * (2 ^ p * ε₁))) := by
      intro i hi
      refine (deviation_nsmul_le _ _).trans ?_
      gcongr
      refine (hpG i).trans ?_
      gcongr
      have := deviation_iterate_le (fun i => G i p) (fun i => hD1 i p) 1 (i - 1)
      simp only [show 1 + (i - 1) = i by have := (mem_Ico.1 hi).1; omega] at this
      exact this.trans (by gcongr)
    calc deviation Φ = deviation (fun w => G p 1 w + ∑ i ∈ Ico 1 p,
          (p.choose i / p) • (p • G i 1 w)) := by rw [funext hΦG]
      _ ≤ deviation (G p 1) + ∑ i ∈ Ico 1 p,
          deviation (fun w => (p.choose i / p) • (p • G i 1 w)) :=
          (deviation_add_le _ _).trans (add_le_add le_rfl (deviation_sum_le _ _))
      _ ≤ 2 ^ p * ε₁ + ∑ i ∈ Ico 1 p,
          ((p.choose i / p : ℕ) : ℝ) * (K₂ * (2 ^ (i - 1) * (2 ^ p * ε₁))) :=
          add_le_add hGp1 (sum_le_sum hGip)
      _ = C₅ * cubeDeviation F (k + 1) Θ := by
          rw [hC₅, hε₁, add_mul, sum_mul]
          congr 1
          · ring
          · exact sum_congr rfl fun i _ => by ring
  have h6 : 4 / (p : ℝ) ≤ deviation Φ + deviation (fun w => Φ w - toCircle p 1) := by
    have hθ : toCircle p 1 = (((1 : ℝ) / p : ℝ) : UnitAddCircle) := by
      rw [toCircle, ZMod.val_one, Nat.cast_one]
    have h4p := four_div_le_norm_toCircle_sub_one hp2
    rw [← hθ] at h4p
    refine h4p.trans ?_
    rw [deviation, deviation, ← Finset.expect_add_distrib]
    calc ‖(AddCircle.toCircle (toCircle p 1) : ℂ) - 1‖ =
          𝔼 _w : X, ‖(AddCircle.toCircle (toCircle p 1) : ℂ) - 1‖ :=
          (Fintype.expect_const _).symm
      _ ≤ _ := Finset.expect_le_expect fun w _ => by
          have := norm_toCircle_sub_sub_one_le (Φ w) (Φ w - toCircle p 1)
          rwa [sub_sub_cancel] at this
  have hA1 : ‖A‖ ≤ 1 := by
    rw [hA]
    refine norm_expect_le_one _ fun w => ?_
    rw [norm_mul, Complex.norm_conj, hf₀, norm_toCircle, one_mul]
  have hpm : (0 : ℝ) ≤ p * (p - 1) := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_lt.le
    nlinarith
  have hQ : ‖A‖ * (4 / p) ≤ (C₅ + p * (p - 1) * 2 ^ (k + 2)) * cubeDeviation F (k + 1) Θ := by
    have ha' : ‖A‖ * (4 / p) ≤
        ‖A‖ * (C₅ * cubeDeviation F (k + 1) Θ + p * (p - 1) * (ε₁ + r)) :=
      mul_le_mul_of_nonneg_left (h6.trans (add_le_add h5 h4)) (norm_nonneg _)
    have t1 : ‖A‖ * (C₅ * cubeDeviation F (k + 1) Θ) ≤ C₅ * cubeDeviation F (k + 1) Θ := by
      have := mul_nonneg hC₅0 hdev0
      nlinarith
    have t2 : ‖A‖ * ε₁ ≤ ε₁ := by nlinarith
    calc ‖A‖ * (4 / p) ≤ ‖A‖ * (C₅ * cubeDeviation F (k + 1) Θ + p * (p - 1) * (ε₁ + r)) := ha'
      _ = ‖A‖ * (C₅ * cubeDeviation F (k + 1) Θ) + (p * (p - 1)) * (‖A‖ * ε₁) +
          (p * (p - 1)) * (‖A‖ * r) := by ring
      _ ≤ C₅ * cubeDeviation F (k + 1) Θ + (p * (p - 1)) * ε₁ + (p * (p - 1)) * ε₁ :=
          add_le_add (add_le_add t1 (mul_le_mul_of_nonneg_left t2 hpm))
            (mul_le_mul_of_nonneg_left h2 hpm)
      _ = (C₅ + p * (p - 1) * 2 ^ (k + 2)) * cubeDeviation F (k + 1) Θ := by rw [hε₁]; ring
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have e : (p / 4 : ℝ) * (‖A‖ * (4 / p)) = ‖A‖ := by field_simp
  rw [hCst, ← hA]
  calc ‖A‖ = p / 4 * (‖A‖ * (4 / p)) := e.symm
    _ ≤ p / 4 * ((C₅ + p * (p - 1) * 2 ^ (k + 2)) * cubeDeviation F (k + 1) Θ) :=
        mul_le_mul_of_nonneg_left hQ (by positivity)
    _ = p / 4 * (C₅ + p * (p - 1) * 2 ^ (k + 2)) * cubeDeviation F (k + 1) Θ := by ring

end B0133
