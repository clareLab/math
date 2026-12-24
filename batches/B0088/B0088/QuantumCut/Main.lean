module

public import B0088.Sparsification.Main
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Algebra.Star.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section

namespace B0088

open Finset Matrix
open scoped ComplexOrder

theorem swapOperator_mulVec {n d : ℕ} (i j : Fin n) (v : (Fin n → Fin d) → ℂ)
    (x : Fin n → Fin d) : (swapOperator n d i j *ᵥ v) x = v (x ∘ Equiv.swap i j) := by
  simp [swapOperator, mulVec, dotProduct]

theorem sum_comp_swap {n d : ℕ} (i j : Fin n) (F : (Fin n → Fin d) → ℂ) :
    ∑ x, F (x ∘ Equiv.swap i j) = ∑ x, F x :=
  (Equiv.arrowCongr (Equiv.swap i j).symm (Equiv.refl (Fin d))).sum_comp F

theorem comp_swap_comp_swap {n d : ℕ} (i j : Fin n) (x : Fin n → Fin d) :
    (x ∘ Equiv.swap i j) ∘ Equiv.swap i j = x := by
  ext k
  simp

theorem isHermitian_swapOperator {n d : ℕ} (i j : Fin n) :
    (swapOperator n d i j).IsHermitian := by
  refine IsHermitian.ext fun x y => ?_
  by_cases h : y = x ∘ Equiv.swap i j
  · have h' : x = y ∘ Equiv.swap i j := by rw [h, comp_swap_comp_swap]
    simp only [swapOperator, of_apply, eq_true h, eq_true h', ite_true, star_one]
  · have h' : ¬x = y ∘ Equiv.swap i j := fun h' => h (by rw [h', comp_swap_comp_swap])
    simp only [swapOperator, of_apply, eq_false h, eq_false h', ite_false, star_zero]

theorem isHermitian_quantumCutHamiltonian (n d : ℕ) (w : Fin n → Fin n → ℝ) :
    (quantumCutHamiltonian n d w).IsHermitian := by
  rw [isHermitian_iff_isSelfAdjoint]
  refine isSelfAdjoint_sum _ fun p _ => ?_
  rw [← isHermitian_iff_isSelfAdjoint]
  exact (isHermitian_one.sub (isHermitian_swapOperator p.1 p.2)).smul
    (Complex.conj_ofReal (w p.1 p.2))

theorem quadratic_one_sub_swapOperator {n d : ℕ} (i j : Fin n) (v : (Fin n → Fin d) → ℂ) :
    star v ⬝ᵥ ((1 - swapOperator n d i j) *ᵥ v) =
      ((2⁻¹ * ∑ x, ‖v (x ∘ Equiv.swap i j) - v x‖ ^ 2 : ℝ) : ℂ) := by
  set S := ∑ x, (starRingEnd ℂ) (v x) * (v x - v (x ∘ Equiv.swap i j)) with hS
  have h1 : star v ⬝ᵥ ((1 - swapOperator n d i j) *ᵥ v) = S := by
    simp only [hS, sub_mulVec, one_mulVec, dotProduct, Pi.star_apply, Pi.sub_apply,
      swapOperator_mulVec]
    rfl
  have h2 : S = ∑ x, (starRingEnd ℂ) (v (x ∘ Equiv.swap i j)) *
      (v (x ∘ Equiv.swap i j) - v x) := by
    rw [hS, ← sum_comp_swap i j
      (fun x => (starRingEnd ℂ) (v x) * (v x - v (x ∘ Equiv.swap i j)))]
    simp only [comp_swap_comp_swap]
  have h3 : ∀ x, ((‖v (x ∘ Equiv.swap i j) - v x‖ ^ 2 : ℝ) : ℂ) =
      (starRingEnd ℂ) (v x) * (v x - v (x ∘ Equiv.swap i j)) +
        (starRingEnd ℂ) (v (x ∘ Equiv.swap i j)) * (v (x ∘ Equiv.swap i j) - v x) := by
    intro x
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sub]
    ring
  have h4 : 2 * S = ∑ x, ((‖v (x ∘ Equiv.swap i j) - v x‖ ^ 2 : ℝ) : ℂ) := by
    rw [two_mul]
    nth_rewrite 2 [h2]
    rw [hS, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => (h3 x).symm
  rw [h1, Complex.ofReal_mul, Complex.ofReal_sum, ← h4]
  push_cast
  ring

theorem quadratic_quantumCutHamiltonian (n d : ℕ) (w : Fin n → Fin n → ℝ)
    (v : (Fin n → Fin d) → ℂ) :
    star v ⬝ᵥ (quantumCutHamiltonian n d w *ᵥ v) =
      ((∑ p ∈ univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
        w p.1 p.2 * (2⁻¹ * ∑ x, ‖v (x ∘ Equiv.swap p.1 p.2) - v x‖ ^ 2) : ℝ) : ℂ) := by
  rw [quantumCutHamiltonian, sum_mulVec, dotProduct_sum, Complex.ofReal_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [smul_mulVec, dotProduct_smul, quadratic_one_sub_swapOperator, smul_eq_mul]
  simp only [Complex.ofReal_mul]

theorem log_factorial_le (n : ℕ) : Real.log (n.factorial : ℝ) ≤ n * Real.log n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    simp
  have h1 : ((n.factorial : ℕ) : ℝ) ≤ ((n ^ n : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.factorial_le_pow n)
  have h2 : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  calc Real.log (n.factorial : ℝ) ≤ Real.log ((n ^ n : ℕ) : ℝ) := Real.log_le_log h2 h1
    _ = n * Real.log n := by rw [Nat.cast_pow, Real.log_pow]

theorem quantum_cut_sparsifiers : Statements.QuantumCutSparsifiers := by
  intro n hn w hw ε hε0 hε1
  classical
  set P : Finset (Fin n × Fin n) := univ.filter fun p => p.1 < p.2 with hP
  set e : Fin P.card ≃ P := P.equivFin.symm
  have hN : 1 < Fintype.card (Equiv.Perm (Fin n)) := by
    rw [Fintype.card_perm, Fintype.card_fin]
    exact lt_of_lt_of_le (by omega) (Nat.self_le_factorial n)
  obtain ⟨u, hu0, hus, huc, hud⟩ := exists_sparsifier hN hε0 hε1
    (fun l => Equiv.swap (e l).1.1 (e l).1.2) (fun l => w (e l).1.1 (e l).1.2) (fun l => hw _ _)
  set w' : Fin n → Fin n → ℝ := fun i j =>
    if h : (i, j) ∈ P then u (e.symm ⟨(i, j), h⟩) else 0 with hw'
  have hw'P : ∀ p (hp : p ∈ P), w' p.1 p.2 = u (e.symm ⟨p, hp⟩) := fun p hp => by
    simp only [hw']
    simp [hp]
  have hw'e : ∀ l, w' (e l).1.1 (e l).1.2 = u l := fun l => by
    rw [hw'P _ (e l).2]
    simp
  have hre : ∀ f : Fin n × Fin n → ℝ, ∑ p ∈ P, f p = ∑ l, f (e l).1 :=
    sum_finset_eq_sum_equivFin P
  refine ⟨w', fun i j => ?_, fun i j hij => ?_, ?_, fun dd => ?_⟩
  · simp only [hw']
    split_ifs
    exacts [hu0 _, le_rfl]
  · simp only [hw']
    split_ifs with h
    · apply hus
      simp [hij]
    · rfl
  · have hsub : (univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ w' p.1 p.2 ≠ 0) ⊆
        (univ.filter fun l => u l ≠ 0).image (fun l => (e l).1) := by
      intro p hp
      obtain ⟨hlt, hne⟩ := (mem_filter.mp hp).2
      have hpP : p ∈ P := mem_filter.mpr ⟨mem_univ _, hlt⟩
      refine mem_image.mpr ⟨e.symm ⟨p, hpP⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp⟩
      rwa [← hw'P p hpP]
    have hc : ((univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ w' p.1 p.2 ≠ 0).card : ℝ) ≤
        ((univ.filter fun l => u l ≠ 0).card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans card_image_le
    refine hc.trans (huc.trans ?_)
    rw [Fintype.card_perm, Fintype.card_fin, mul_assoc]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (log_factorial_le n)
      (by positivity)) (by positivity)
  · have hform : ∀ (c : ℝ) (v : (Fin n → Fin dd) → ℂ),
        star v ⬝ᵥ ((quantumCutHamiltonian n dd w' - c • quantumCutHamiltonian n dd w) *ᵥ v) =
          ((2⁻¹ * (∑ l, u l * ∑ x, ‖v (x ∘ ⇑(Equiv.swap (e l).1.1 (e l).1.2)) - v x‖ ^ 2) -
            c * (2⁻¹ * ∑ l, w (e l).1.1 (e l).1.2 *
              ∑ x, ‖v (x ∘ ⇑(Equiv.swap (e l).1.1 (e l).1.2)) - v x‖ ^ 2) : ℝ) : ℂ) := by
      intro c v
      rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul,
        quadratic_quantumCutHamiltonian, quadratic_quantumCutHamiltonian, ← hP, hre, hre,
        Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_inj]
      simp only [hw'e, mul_left_comm _ (2⁻¹ : ℝ), ← mul_sum]
    have hform' : ∀ (c : ℝ) (v : (Fin n → Fin dd) → ℂ),
        star v ⬝ᵥ ((c • quantumCutHamiltonian n dd w - quantumCutHamiltonian n dd w') *ᵥ v) =
          ((c * (2⁻¹ * ∑ l, w (e l).1.1 (e l).1.2 *
              ∑ x, ‖v (x ∘ ⇑(Equiv.swap (e l).1.1 (e l).1.2)) - v x‖ ^ 2) -
            2⁻¹ * (∑ l, u l * ∑ x, ‖v (x ∘ ⇑(Equiv.swap (e l).1.1 (e l).1.2)) - v x‖ ^ 2) :
              ℝ) : ℂ) := by
      intro c v
      rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul,
        quadratic_quantumCutHamiltonian, quadratic_quantumCutHamiltonian, ← hP, hre, hre,
        Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_inj]
      simp only [hw'e, mul_left_comm _ (2⁻¹ : ℝ), ← mul_sum]
    have hH := isHermitian_quantumCutHamiltonian n dd
    constructor
    · refine PosSemidef.of_dotProduct_mulVec_nonneg
        ((hH w').sub ((hH w).smul (star_trivial (1 - ε)))) fun v => ?_
      rw [hform, Complex.zero_le_real]
      have := (hud _ (isNegativeType_permutation v)).1
      beta_reduce at this
      linarith
    · refine PosSemidef.of_dotProduct_mulVec_nonneg
        (((hH w).smul (star_trivial (1 + ε))).sub (hH w')) fun v => ?_
      rw [hform', Complex.zero_le_real]
      have := (hud _ (isNegativeType_permutation v)).2
      beta_reduce at this
      linarith

end B0088
