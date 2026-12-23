module

public import B0069.NonclassicalPolynomial
public import B0069.GowersNorm
public import B0056.ManyFactors

@[expose] public section

namespace B0069

open Finset B0056
open scoped BigOperators ComplexConjugate

noncomputable section

theorem piFinSuccAddEquiv_apply {n : ℕ} (A : Fin (n + 1) → Type*) [∀ i, AddCommGroup (A i)]
    (x : ∀ i, A i) : piFinSuccAddEquiv A x = (x 0, fun i : Fin n => x i.succ) := rfl

theorem sq_le_gowersNorm_of_le_norm_expect_mul {X : Type*} [AddCommGroup X] [Fintype X] (s : ℕ)
    (Ψ : X → ℂ) (hΨ : ∀ v : X → ℂ, ‖𝔼 x, v x * Ψ x‖ ^ 2 ^ s ≤ ‖gowersAvg s v‖) (w : X → ℂ)
    (hw : ∀ x, ‖w x‖ ≤ 1) {ε : ℝ} (hε : 0 ≤ ε) (h : ε ≤ ‖𝔼 x, w x * Ψ x‖) :
    ε ^ 2 ≤ gowersNorm s Ψ := by
  have hε2 : ε ^ 2 ≤ 𝔼 x, ‖Ψ x‖ ^ 2 := by
    have h1 : ε ≤ 𝔼 x, ‖Ψ x‖ := by
      refine h.trans ((RCLike.norm_expect_le (K := ℝ)).trans
        (Finset.expect_le_expect fun x _ => ?_))
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hw _)
    calc ε ^ 2 ≤ (𝔼 x, ‖Ψ x‖) ^ 2 := pow_le_pow_left₀ hε h1 2
      _ ≤ _ := sq_expect_le_expect_sq _
  refine le_gowersNorm_of_pow_le s Ψ (sq_nonneg ε) ?_
  have h1 := hΨ (fun x => conj (Ψ x))
  have h2 : 𝔼 x, conj (Ψ x) * Ψ x = ((𝔼 x, ‖Ψ x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_expect]
    refine Finset.expect_congr rfl fun x _ => ?_
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [h2, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Finset.expect_nonneg fun _ _ => sq_nonneg _), gowersAvg_conj,
    Complex.norm_conj] at h1
  exact (pow_le_pow_left₀ (sq_nonneg _) hε2 _).trans h1

theorem exists_polynomial_phase_correlation (s : ℕ) (c : ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1) :
    ∀ (n : ℕ) (A : Fin n → Type) [∀ i, AddCommGroup (A i)] [∀ i, Fintype (A i)]
    (D : Fin n → ℝ), (∀ i, 1 ≤ D i) →
    (∀ i, ∀ g : A i → ℂ, (∀ a, ‖g a‖ ≤ 1) → ∀ η : ℝ, 0 < η → η ≤ gowersNorm s g →
      ∃ P : A i → UnitAddCircle, IsPolynomialOfDegreeAtMost (s - 1) P ∧
        c * η ^ D i ≤ ‖𝔼 a, g a * (AddCircle.toCircle (-P a) : ℂ)‖) →
    ∀ Φ : (∀ i, A i) → ℂ, (∀ x, ‖Φ x‖ ≤ 1) →
    (∀ v : (∀ i, A i) → ℂ, ‖𝔼 x, v x * Φ x‖ ^ 2 ^ s ≤ ‖gowersAvg s v‖) →
    ∀ w : ∀ i, A i → ℂ, (∀ i a, ‖w i a‖ ≤ 1) → ∀ ε : ℝ, 0 < ε →
    ε ≤ ‖𝔼 x, Φ x * ∏ i, w i (x i)‖ →
      ∃ P : ∀ i, A i → UnitAddCircle, (∀ i, IsPolynomialOfDegreeAtMost (s - 1) (P i)) ∧
        (c ^ n * ε) ^ (∏ i, 2 * D i) ≤
          ‖𝔼 x, Φ x * ∏ i, (AddCircle.toCircle (-P i (x i)) : ℂ)‖ := by
  intro n
  induction n with
  | zero =>
    intro A _ _ D _ _ Φ _ _ w _ ε _ hε
    refine ⟨fun i => i.elim0, fun i => i.elim0, ?_⟩
    simp only [Fin.prod_univ_zero, pow_zero, one_mul, Real.rpow_one, mul_one] at hε ⊢
    exact hε
  | succ n ih =>
    intro A _ _ D hD hinv Φ hΦ hdual w hw ε hε0 hε
    classical
    set e := piFinSuccAddEquiv A with he
    set Φt : A 0 × (∀ i : Fin n, A i.succ) → ℂ := fun z => Φ (e.symm z) with hΦt
    have hΦt1 : ∀ z, ‖Φt z‖ ≤ 1 := fun z => hΦ _
    have htrans : ∀ φ : A 0 × (∀ i : Fin n, A i.succ) → ℂ,
        𝔼 z, φ z * Φt z = 𝔼 x, φ (e x) * Φ x := by
      intro φ
      rw [← expect_comp_addEquiv e]
      simp only [hΦt, AddEquiv.symm_apply_apply]
    have hdualt : ∀ v : A 0 × (∀ i : Fin n, A i.succ) → ℂ,
        ‖𝔼 z, v z * Φt z‖ ^ 2 ^ s ≤ ‖gowersAvg s v‖ := by
      intro v
      rw [htrans, ← gowersAvg_comp_addEquiv e s v]
      exact hdual _
    set W : (∀ i : Fin n, A i.succ) → ℂ := fun y => ∏ i, w i.succ (y i) with hW
    have hW1 : ∀ y, ‖W y‖ ≤ 1 := fun y => norm_prod_le_one _ _ fun i _ => hw _ _
    set Φ₀ : A 0 → ℂ := fun a => 𝔼 y, Φt (a, y) * W y with hΦ₀
    have hΦ₀1 : ∀ a, ‖Φ₀ a‖ ≤ 1 := fun a =>
      norm_expect_le_one _ fun y => norm_mul_le_one (hΦt1 _) (hW1 y)
    have hΦ₀e : ∀ v : A 0 → ℂ, 𝔼 a, v a * Φ₀ a =
        𝔼 z : A 0 × (∀ i : Fin n, A i.succ), (v z.1 * W z.2) * Φt z := by
      intro v
      rw [expect_prod_type]
      refine Finset.expect_congr rfl fun a _ => ?_
      simp only [hΦ₀]
      rw [Finset.mul_expect]
      refine Finset.expect_congr rfl fun y _ => ?_
      ring
    have hdual₀ : ∀ v : A 0 → ℂ, ‖𝔼 a, v a * Φ₀ a‖ ^ 2 ^ s ≤ ‖gowersAvg s v‖ := by
      intro v
      rw [hΦ₀e]
      refine (hdualt _).trans ?_
      rw [gowersAvg_tensor, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_gowersAvg_le_one W hW1)
    have hεw : ε ≤ ‖𝔼 a, w 0 a * Φ₀ a‖ := by
      rw [hΦ₀e]
      refine hε.trans (le_of_eq (congrArg _ ?_))
      rw [htrans]
      refine Finset.expect_congr rfl fun x _ => ?_
      rw [Fin.prod_univ_succ]
      simp only [hW, he, piFinSuccAddEquiv_apply]
      ring
    have hε2 : ε ^ 2 ≤ gowersNorm s Φ₀ :=
      sq_le_gowersNorm_of_le_norm_expect_mul s Φ₀ hdual₀ (w 0) (hw 0) hε0.le hεw
    obtain ⟨P₀, hP₀, hP₀b⟩ := hinv 0 Φ₀ hΦ₀1 (ε ^ 2) (by positivity) hε2
    set u₀ : A 0 → ℂ := fun a => (AddCircle.toCircle (-P₀ a) : ℂ) with hu₀
    have hu₀1 : ∀ a, ‖u₀ a‖ ≤ 1 := fun a => (Circle.norm_coe _).le
    set Φ' : (∀ i : Fin n, A i.succ) → ℂ := fun y => 𝔼 a, u₀ a * Φt (a, y) with hΦ'
    have hΦ'1 : ∀ y, ‖Φ' y‖ ≤ 1 := fun y =>
      norm_expect_le_one _ fun a => norm_mul_le_one (hu₀1 a) (hΦt1 _)
    have hΦ'e : ∀ v : (∀ i : Fin n, A i.succ) → ℂ,
        𝔼 y, v y * Φ' y = 𝔼 z : A 0 × (∀ i : Fin n, A i.succ), (u₀ z.1 * v z.2) * Φt z := by
      intro v
      rw [expect_prod_type, Finset.expect_comm]
      refine Finset.expect_congr rfl fun y _ => ?_
      simp only [hΦ']
      rw [Finset.mul_expect]
      refine Finset.expect_congr rfl fun a _ => ?_
      ring
    have hdual' : ∀ v : (∀ i : Fin n, A i.succ) → ℂ,
        ‖𝔼 y, v y * Φ' y‖ ^ 2 ^ s ≤ ‖gowersAvg s v‖ := by
      intro v
      rw [hΦ'e]
      refine (hdualt _).trans ?_
      rw [gowersAvg_tensor, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_gowersAvg_le_one u₀ hu₀1)
    have hε' : c * (ε ^ 2) ^ D 0 ≤ ‖𝔼 y, Φ' y * ∏ i, w i.succ (y i)‖ := by
      refine hP₀b.trans (le_of_eq (congrArg _ ?_))
      calc 𝔼 a, Φ₀ a * (AddCircle.toCircle (-P₀ a) : ℂ) = 𝔼 a, u₀ a * Φ₀ a :=
            Finset.expect_congr rfl fun a _ => mul_comm _ _
        _ = 𝔼 y, W y * Φ' y := by rw [hΦ₀e u₀, hΦ'e W]
        _ = 𝔼 y, Φ' y * ∏ i, w i.succ (y i) :=
            Finset.expect_congr rfl fun y _ => mul_comm _ _
    have hε'0 : 0 < c * (ε ^ 2) ^ D 0 := by positivity
    obtain ⟨P', hP', hP'b⟩ := ih (fun i => A i.succ) (fun i => D i.succ) (fun i => hD i.succ)
      (fun i => hinv i.succ) Φ' hΦ'1 hdual' (fun i => w i.succ) (fun i => hw i.succ) _ hε'0 hε'
    refine ⟨Fin.cons P₀ P', fun i => Fin.cases hP₀ hP' i, ?_⟩
    have hB' : 0 ≤ ∏ i : Fin n, 2 * D i.succ :=
      Finset.prod_nonneg fun i _ => by linarith [hD i.succ]
    have hcn : 0 < c ^ (n + 1) := pow_pos hc0 _
    have hconst : (c ^ (n + 1) * ε) ^ (2 * D 0) ≤ c ^ n * (c * (ε ^ 2) ^ D 0) := by
      rw [Real.mul_rpow hcn.le hε0.le]
      have h1 : (c ^ (n + 1)) ^ (2 * D 0) ≤ c ^ (n + 1) := by
        calc (c ^ (n + 1)) ^ (2 * D 0) ≤ (c ^ (n + 1)) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge hcn (pow_le_one₀ hc0.le hc1)
                (by linarith [hD 0])
          _ = c ^ (n + 1) := Real.rpow_one _
      have h2 : ε ^ (2 * D 0) = (ε ^ 2) ^ D 0 := by
        rw [Real.rpow_mul hε0.le, Real.rpow_two]
      calc (c ^ (n + 1)) ^ (2 * D 0) * ε ^ (2 * D 0) ≤ c ^ (n + 1) * ε ^ (2 * D 0) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hε0.le _)
        _ = c ^ n * (c * (ε ^ 2) ^ D 0) := by rw [h2, pow_succ]; ring
    rw [Fin.prod_univ_succ (fun i => 2 * D i), Real.rpow_mul (by positivity)]
    refine (Real.rpow_le_rpow (by positivity) hconst hB').trans
      (hP'b.trans (le_of_eq (congrArg _ ?_)))
    rw [← expect_comp_addEquiv e.symm, expect_prod_type, Finset.expect_comm]
    refine Finset.expect_congr rfl fun y _ => ?_
    simp only [hΦ']
    rw [Finset.expect_mul]
    refine Finset.expect_congr rfl fun a _ => ?_
    simp only [he, piFinSuccAddEquiv_symm_apply, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ, hΦt, hu₀]
    ring

end

end B0069
