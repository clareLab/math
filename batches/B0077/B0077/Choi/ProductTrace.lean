module

public import B0077.Spectral.SingularValue
public import B0077.Determinant.Unitary
public import B0077.Determinant.Permutation
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

namespace B0077

open Matrix Finset

variable {n q : ℕ}

theorem conjTranspose_productOperator (V : Fin n → Matrix (Fin q) (Fin q) ℂ) :
    (productOperator V)ᴴ = productOperator (fun i => (V i)ᴴ) := by
  ext y x
  simp [productOperator, conjTranspose_apply, star_prod]

theorem productOperator_mem_unitaryGroup {V : Fin n → Matrix (Fin q) (Fin q) ℂ}
    (hV : ∀ i, V i ∈ unitaryGroup (Fin q) ℂ) :
    productOperator V ∈ unitaryGroup (Fin n → Fin q) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_productOperator,
    productOperator_mul]
  have e : (fun i => V i * (V i)ᴴ) = fun _ => (1 : Matrix (Fin q) (Fin q) ℂ) := funext fun i => by
    have := mem_unitaryGroup_iff.mp (hV i)
    rwa [star_eq_conjTranspose] at this
  rw [e, productOperator_one]

theorem productOperator_diagonal (s : Fin n → Fin q → ℂ) :
    productOperator (fun i => diagonal (s i)) = diagonal (fun x => ∏ i, s i (x i)) := by
  ext y x
  by_cases h : y = x
  · subst h
    simp [productOperator]
  · rw [diagonal_apply_ne _ h]
    obtain ⟨t, ht⟩ : ∃ t, y t ≠ x t := not_forall.mp fun hc => h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ t) (diagonal_apply_ne _ ht)

theorem productOperator_smul (c : Fin n → ℂ) (V : Fin n → Matrix (Fin q) (Fin q) ℂ) :
    productOperator (fun i => c i • V i) = (∏ i, c i) • productOperator V := by
  ext y x
  simp [productOperator, Finset.prod_mul_distrib]

theorem productOperator_sum {κ : Type*} [Fintype κ] (V : Fin n → κ → Matrix (Fin q) (Fin q) ℂ) :
    productOperator (fun i => ∑ c, V i c) =
      ∑ b : Fin n → κ, productOperator (fun i => V i (b i)) := by
  ext y x
  simp only [productOperator, Matrix.sum_apply]
  exact Fintype.prod_sum (fun i c => V i c (y i) (x i))

theorem norm_sum_star_productOperator_mul_le {A B : Fin n → Matrix (Fin q) (Fin q) ℂ}
    (hA : ∀ i, A i ∈ unitaryGroup (Fin q) ℂ) (hB : ∀ i, B i ∈ unitaryGroup (Fin q) ℂ)
    {s : Fin n → Fin q → ℝ} (hs : ∀ i k, 0 ≤ s i k)
    {U : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ} (hU : U ∈ unitaryGroup (Fin n → Fin q) ℂ) :
    ‖∑ y, ∑ x, star (productOperator
      (fun i => A i * diagonal (fun k => (s i k : ℂ)) * (B i)ᴴ) y x) * U y x‖ ≤
        ∏ i, ∑ k, s i k := by
  set d : (Fin n → Fin q) → ℂ := fun x => ∏ i, (s i (x i) : ℂ) with hd
  have hP : productOperator (fun i => A i * diagonal (fun k => (s i k : ℂ)) * (B i)ᴴ) =
      productOperator A * diagonal d * (productOperator B)ᴴ := by
    rw [← productOperator_mul, ← productOperator_mul, productOperator_diagonal,
      ← conjTranspose_productOperator]
  have hX : (productOperator A)ᴴ * U * productOperator B ∈ unitaryGroup (Fin n → Fin q) ℂ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _
      (Unitary.star_mem (productOperator_mem_unitaryGroup hA)) hU)
      (productOperator_mem_unitaryGroup hB)
  have htr : ∀ P : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ,
      ∑ y, ∑ x, star (P y x) * U y x = (Pᴴ * U).trace := fun P => by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply]
    exact Finset.sum_comm
  have hcyc : (productOperator A * diagonal d * (productOperator B)ᴴ)ᴴ * U =
      productOperator B * ((diagonal d)ᴴ * (productOperator A)ᴴ * U) := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [htr, hP, hcyc, trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_assoc (productOperator A)ᴴ, diagonal_conjTranspose, Matrix.trace]
  simp only [Matrix.diag_apply, diagonal_mul]
  have hds : ∀ x, ‖star d x‖ = ∏ i, s i (x i) := fun x => by
    rw [Pi.star_apply, norm_star, hd]
    simp only [norm_prod, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hs _ _)]
  calc ‖∑ x, star d x * ((productOperator A)ᴴ * U * productOperator B) x x‖
      ≤ ∑ x, ‖star d x * ((productOperator A)ᴴ * U * productOperator B) x x‖ := norm_sum_le _ _
    _ ≤ ∑ x : Fin n → Fin q, ∏ i, s i (x i) := sum_le_sum fun x _ => by
        rw [norm_mul, hds]
        have h1 := norm_apply_le_one_of_mem_unitaryGroup hX x x
        have h2 : 0 ≤ ∏ i, s i (x i) := prod_nonneg fun i _ => hs i (x i)
        nlinarith
    _ = ∏ i, ∑ k, s i k := (Fintype.prod_sum (fun i k => s i k)).symm

theorem le_one_add_sqrt {s : Fin q → ℝ} (hsq : ∑ k, s k ^ 2 = q)
    (k : Fin q) : s k ≤ 1 + Real.sqrt (2 * q * (1 - (∑ l, s l) / q)) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Fin.pos k
  have e1 : ∑ l, (s l - 1) ^ 2 = ∑ l, s l ^ 2 - 2 * ∑ l, s l + q := by
    have e : ∀ l, (s l - 1) ^ 2 = s l ^ 2 - 2 * s l + 1 := fun l => by ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have e2 : ∑ l, (s l - 1) ^ 2 = 2 * q * (1 - (∑ l, s l) / q) := by
    rw [e1, hsq]
    field_simp
    ring
  have h2 : (s k - 1) ^ 2 ≤ 2 * q * (1 - (∑ l, s l) / q) :=
    e2 ▸ single_le_sum (fun l _ => sq_nonneg (s l - 1)) (mem_univ k)
  have h3 := Real.abs_le_sqrt h2
  linarith [le_abs_self (s k - 1)]

theorem sum_le_of_sum_sq_eq {s : Fin q → ℝ} (hsq : ∑ k, s k ^ 2 = q) : ∑ k, s k ≤ q := by
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := s)
  rw [hsq, Finset.card_univ, Fintype.card_fin] at h
  nlinarith [sq_nonneg (∑ k, s k - q), (Nat.cast_nonneg q : (0 : ℝ) ≤ q)]

theorem sum_sqrt_le_sqrt_mul_sum {a : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i) :
    ∑ i, Real.sqrt (a i) ≤ Real.sqrt (n * ∑ i, a i) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => Real.sqrt (a i)) (fun _ => 1)
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Real.sq_sqrt (ha _)] at h
  refine Real.le_sqrt_of_sq_le ?_
  linarith

theorem prod_one_add_sqrt_le_exp {f : Fin n → ℝ} (hf0 : ∀ i, 0 < f i) (hf1 : ∀ i, f i ≤ 1)
    {c : ℝ} (hc : 0 < c) (hcf : c ≤ ∏ i, f i) {t : ℝ} (hq : 0 ≤ t) :
    ∏ i, (1 + Real.sqrt (2 * t * (1 - f i))) ≤
      Real.exp (Real.sqrt (n * t * (-2 * Real.log c))) := by
  have h1 : ∀ i, 1 - f i ≤ -Real.log (f i) := fun i => by
    have := Real.log_le_sub_one_of_pos (hf0 i)
    linarith
  have h2 : ∑ i, (1 - f i) ≤ -Real.log c := by
    have hlog : Real.log c ≤ ∑ i, Real.log (f i) := by
      rw [← Real.log_prod (fun i _ => (hf0 i).ne')]
      exact Real.log_le_log hc hcf
    have := sum_le_sum fun i (_ : i ∈ univ) => h1 i
    simp only [sum_neg_distrib] at this
    linarith
  have h3 : ∀ i, 0 ≤ 2 * t * (1 - f i) := fun i =>
    mul_nonneg (by linarith) (by linarith [hf1 i])
  calc ∏ i, (1 + Real.sqrt (2 * t * (1 - f i)))
      ≤ ∏ i, Real.exp (Real.sqrt (2 * t * (1 - f i))) :=
        Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => by
          linarith [Real.add_one_le_exp (Real.sqrt (2 * t * (1 - f i)))]
    _ = Real.exp (∑ i, Real.sqrt (2 * t * (1 - f i))) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (Real.sqrt (n * t * (-2 * Real.log c))) := by
        refine Real.exp_le_exp.mpr ((sum_sqrt_le_sqrt_mul_sum h3).trans ?_)
        refine Real.sqrt_le_sqrt ?_
        rw [← Finset.mul_sum]
        have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ n * (2 * t))
        nlinarith

end B0077
