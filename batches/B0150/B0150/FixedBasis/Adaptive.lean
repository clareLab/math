module

public import B0150.FixedBasis.State
public import B0077.Spectral.Entropy
public import B0077.States.Rank

@[expose] public section

namespace B0150

open B0077 Finset Matrix Real

open scoped ComplexOrder

theorem star_single_dotProduct_single (k l : Fin 2) :
    star (Pi.single k 1 : Fin 2 → ℂ) ⬝ᵥ Pi.single l 1 = if k = l then 1 else 0 := by
  fin_cases k <;> fin_cases l <;> simp [dotProduct]

theorem star_hadamardVector_dotProduct (k l : Fin 2) :
    star (hadamardVector k) ⬝ᵥ hadamardVector l = if k = l then 1 else 0 := by
  fin_cases k <;> fin_cases l
  · simp [hadamardVector, dotProduct]
    linear_combination (2 : ℂ) * inv_sqrt_two_mul_self
  · simp [hadamardVector, dotProduct]
  · simp [hadamardVector, dotProduct]
  · simp [hadamardVector, dotProduct]
    linear_combination (2 : ℂ) * inv_sqrt_two_mul_self

theorem inv_sqrt_two_mul_star_hadamardVector_add (k : Fin 2) :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (star (hadamardVector k 0) + star (hadamardVector k 1)) =
      if k = 0 then 1 else 0 := by
  fin_cases k
  · simp [hadamardVector]
    linear_combination (2 : ℂ) * inv_sqrt_two_mul_self
  · simp [hadamardVector]

theorem controlledHadamardBasis_orthonormal (n : ℕ) (x y : Fin (n + 1) → Fin 2) :
    star (productVector (D := fun _ => 2) (controlledHadamardBasis n x)) ⬝ᵥ
      productVector (D := fun _ => 2) (controlledHadamardBasis n y) =
        if x = y then 1 else 0 := by
  rw [dotProduct_productVector]
  by_cases h0 : x 0 = y 0
  · rw [← prod_ite_eq_ite_eq]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hc : i = 0 ∨ x 0 = 0
    · have hc' : i = 0 ∨ y 0 = 0 := by rw [← h0]; exact hc
      simp only [controlledHadamardBasis, hc, hc', ↓reduceIte]
      exact star_single_dotProduct_single (x i) (y i)
    · have hc' : ¬(i = 0 ∨ y 0 = 0) := by rw [← h0]; exact hc
      simp only [controlledHadamardBasis, hc, hc', ↓reduceIte]
      exact star_hadamardVector_dotProduct (x i) (y i)
  · rw [ite_eq_right fun h => h0 (congrFun h 0)]
    refine Finset.prod_eq_zero (Finset.mem_univ 0) ?_
    simp only [controlledHadamardBasis, true_or, ↓reduceIte]
    rw [star_single_dotProduct_single, ite_eq_right h0]

theorem star_productVector_controlledHadamardBasis_dotProduct (n : ℕ)
    (x : Fin (n + 1) → Fin 2) :
    star (productVector (D := fun _ => 2) (controlledHadamardBasis n x)) ⬝ᵥ
      controlledHadamardState n =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ∏ j : Fin n, (if x j.succ = 0 then 1 else 0) := by
  rw [star_productVector_dotProduct_controlledHadamardState]
  have hx : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
  rcases hx (x 0) with h | h
  · have e1 : ∀ j : Fin n, star (controlledHadamardBasis n x j.succ 0) =
        if x j.succ = 0 then 1 else 0 := fun j => by
      by_cases hj : x j.succ = 0
      · simp [controlledHadamardBasis, h, hj]
      · simp [controlledHadamardBasis, h, hj, Ne.symm hj]
    have e2 : star (controlledHadamardBasis n x 0 0) = 1 := by
      simp [controlledHadamardBasis, h]
    have e3 : star (controlledHadamardBasis n x 0 1) = 0 := by
      simp [controlledHadamardBasis, h]
    rw [Finset.prod_congr rfl fun j _ => e1 j, e2, e3]
    ring
  · have e1 : ∀ j : Fin n, ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
        (star (controlledHadamardBasis n x j.succ 0) +
          star (controlledHadamardBasis n x j.succ 1)) = if x j.succ = 0 then 1 else 0 :=
      fun j => by
        have hb : controlledHadamardBasis n x j.succ = hadamardVector (x j.succ) := by
          simp [controlledHadamardBasis, h, Fin.succ_ne_zero]
        rw [hb, inv_sqrt_two_mul_star_hadamardVector_add]
    have e2 : star (controlledHadamardBasis n x 0 0) = 0 := by
      simp [controlledHadamardBasis, h]
    have e3 : star (controlledHadamardBasis n x 0 1) = 1 := by
      simp [controlledHadamardBasis, h]
    rw [Finset.prod_congr rfl fun j _ => e1 j, e2, e3]
    ring

theorem norm_sq_star_productVector_controlledHadamardBasis_dotProduct (n : ℕ)
    (x : Fin (n + 1) → Fin 2) :
    ‖star (productVector (D := fun _ => 2) (controlledHadamardBasis n x)) ⬝ᵥ
      controlledHadamardState n‖ ^ 2 = if ∀ j : Fin n, x j.succ = 0 then 2⁻¹ else 0 := by
  rw [star_productVector_controlledHadamardBasis_dotProduct, Finset.prod_boole]
  simp only [Finset.mem_univ, true_implies]
  split_ifs
  · rw [mul_one, norm_inv_sqrt_two_sq]
  · simp

theorem sum_ite_forall_succ_eq_zero (n : ℕ) (g : ℝ → ℝ) (hg : g 0 = 0) (a : ℝ) :
    ∑ x : Fin (n + 1) → Fin 2, g (if ∀ j : Fin n, x j.succ = 0 then a else 0) = 2 * g a := by
  rw [← (Fin.consEquiv fun _ => Fin 2).sum_comp, Fintype.sum_prod_type]
  have e : ∀ (b : Fin 2) (y : Fin n → Fin 2),
      g (if ∀ j : Fin n, (Fin.consEquiv (fun _ => Fin 2) (b, y)) j.succ = 0 then a else 0) =
        if y = 0 then g a else 0 := by
    intro b y
    by_cases hy : y = 0
    · subst hy
      simp [Fin.consEquiv]
    · have hy' : ¬ ∀ j : Fin n, y j = 0 := fun h => hy (funext h)
      simp [Fin.consEquiv, hy, hy', hg]
  simp only [e, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fin.sum_univ_two]
  ring

theorem star_controlledHadamardState_dotProduct_self (n : ℕ) :
    star (controlledHadamardState n) ⬝ᵥ controlledHadamardState n = 1 := by
  have h := sum_norm_sq_inner_eq
    (fun x => productVector (D := fun _ => 2) (controlledHadamardBasis n x))
    (controlledHadamardBasis_orthonormal n) (controlledHadamardState n)
  have e : ∀ x : Fin (n + 1) → Fin 2, ((‖star ((fun x => productVector (D := fun _ => 2)
      (controlledHadamardBasis n x)) x) ⬝ᵥ controlledHadamardState n‖ ^ 2 : ℝ) : ℂ) =
        (((if ∀ j : Fin n, x j.succ = 0 then 2⁻¹ else 0 : ℝ)) : ℂ) := fun x =>
    congrArg (fun t : ℝ => (t : ℂ))
      (norm_sq_star_productVector_controlledHadamardBasis_dotProduct n x)
  rw [Finset.sum_congr rfl fun x _ => e x] at h
  have h2 := sum_ite_forall_succ_eq_zero n (fun t => t) rfl 2⁻¹
  rw [← h, ← Complex.ofReal_sum, h2]
  norm_num

theorem shannonEntropy_controlledHadamardBasis (n : ℕ) :
    shannonEntropy (fun x => ‖star (productVector (D := fun _ => 2) (controlledHadamardBasis n x))
      ⬝ᵥ controlledHadamardState n‖ ^ 2) = 1 := by
  have hl : log 2 ≠ 0 := (log_pos one_lt_two).ne'
  simp only [shannonEntropy, norm_sq_star_productVector_controlledHadamardBasis_dotProduct]
  rw [← Finset.sum_div, sum_ite_forall_succ_eq_zero n negMulLog negMulLog_zero 2⁻¹,
    div_eq_one_iff_eq hl]
  simp only [negMulLog, log_inv]
  ring

theorem vonNeumannEntropy_reducedState_controlledHadamardState_le (n : ℕ)
    (A : Finset (Fin (n + 1))) :
    vonNeumannEntropy (reducedState (D := fun _ => 2) (controlledHadamardState n) A) ≤ 1 := by
  have h := vonNeumannEntropy_le_logb_rank (R := 2)
    (posSemidef_reducedState (D := fun _ => 2) (controlledHadamardState n) A)
    (by rw [trace_reducedState, star_controlledHadamardState_dotProduct_self])
    (by
      rw [reducedState_eq_mul_conjTranspose, Matrix.rank_self_mul_conjTranspose,
        controlledHadamardState_eq_sum]
      exact rank_matricization_sum_productVector_le _ A)
  rwa [Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two] at h

end B0150
