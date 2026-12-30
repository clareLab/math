module

public import B0191.Hyperlinear.ExpandingCorners

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

variable {G : Type} {d : ℕ} {X : ComplexMatrix d}

theorem sqrt_sub_sq_aux {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (Real.sqrt x - Real.sqrt y) ^ 2 ≤ |x - y| := by
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith only [Real.sq_sqrt hx, Real.sq_sqrt hy,
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg x)]
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  nlinarith only [Real.sq_sqrt hx, Real.sq_sqrt hy,
    mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg y)]

theorem sqrt_sub_sq_bound {x y s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 ≤ s) :
    2 * s * (Real.sqrt x - Real.sqrt y) ^ 2 ≤ (x - y) ^ 2 +
      s ^ 2 * ((if x ≠ 0 then (1 : ℝ) else 0) + (if y ≠ 0 then 1 else 0)) ^ 2 := by
  have hh := mul_le_mul_of_nonneg_left (sqrt_sub_sq_aux hx hy) hs
  have ht := sq_nonneg (s - |x - y|)
  have hu := sq_abs (x - y)
  split_ifs with h₁ h₂ h₃
  · linarith only [hh, ht, hu, sq_nonneg s]
  · linarith only [hh, ht, hu]
  · linarith only [hh, ht, hu]
  simp [not_ne_iff.mp h₁, not_ne_iff.mp h₃]

theorem square_root_energy (S : Finset G) (U : G → UnitaryMatrix d)
    (hx : X.PosSemidef) {s : ℝ} (hs : 0 ≤ s) :
    2 * s * commutatorEnergy S U (cfc Real.sqrt X) ≤
      commutatorEnergy S U X + s ^ 2 * ((X.rank : ℝ) / d) := by
  let f (i) := if hx.1.eigenvalues i ≠ 0 then (1 : ℝ) else 0
  let u := fun g : S => (U g).val
  have he (i) : f i ^ 2 = f i := by unfold f; split <;> norm_num
  have ht := Spectral.sum_eigenbasisWeight_mul_sq_add_le (u := u)
    (fun g => (U g).property) hx.1 f
  simp only [he, Fintype.card_fin] at ht
  rw [commutatorEnergy_eq, commutatorEnergy_eq, Spectral.commutatorEnergy_cfc hx.1,
    Spectral.commutatorEnergy_eq_sum hx.1, rank_eq_sum_eigenvalues_support hx.1]
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left ht (sq_nonneg s)) _)
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun j _ => ?_
  have h := mul_le_mul_of_nonneg_left
    (sqrt_sub_sq_bound (hx.eigenvalues_nonneg i) (hx.eigenvalues_nonneg j) hs)
    (Spectral.eigenbasisWeight_nonneg hx.1 u g i j)
  unfold f u at *
  linarith only [h]

theorem square_root_mul_self (hx : X.PosSemidef) :
    cfc Real.sqrt X * cfc Real.sqrt X = X := by
  rw [← cfc_mul Real.sqrt Real.sqrt X (X.finite_real_spectrum.continuousOn _)
    (X.finite_real_spectrum.continuousOn _)]
  have he : X = cfc (fun x : ℝ => x) X := (cfc_id' ℝ X hx.1.isSelfAdjoint).symm
  conv_rhs => rw [he]
  rw [Spectral.cfc_eq_conj hx.1, Spectral.cfc_eq_conj hx.1]
  simp only [Real.mul_self_sqrt (hx.eigenvalues_nonneg _)]

end

end B0191
