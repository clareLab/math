module

public import B0206.Polynomial.Transfer
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace B0206.Polynomial

open B0206.Base Finset Filter Topology
open scoped ContDiff

section Euclidean

variable {ι : Type} [Fintype ι]

theorem abs_apply_le_norm (x : EuclideanSpace ℝ ι) (i : ι) : |x i| ≤ ‖x‖ := by
  rw [EuclideanSpace.norm_eq]
  refine Real.abs_le_sqrt ?_
  have h := Finset.single_le_sum (f := fun j => ‖x.ofLp j‖ ^ 2)
    (fun j _ => by positivity) (Finset.mem_univ i)
  simpa [Real.norm_eq_abs, sq_abs] using h

theorem norm_le_of_abs_le {x y : EuclideanSpace ℝ ι} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, |y i| ≤ c * |x i|) : ‖y‖ ≤ c * ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← Real.sqrt_sq hc,
    ← Real.sqrt_mul (sq_nonneg c)]
  refine Real.sqrt_le_sqrt ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Real.norm_eq_abs, sq_abs]
  calc y.ofLp i ^ 2 = |y i| ^ 2 := (sq_abs _).symm
    _ ≤ (c * |x i|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    _ = c ^ 2 * x.ofLp i ^ 2 := by rw [mul_pow, sq_abs]

end Euclidean

variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤] (σ : Stratification 𝔤)
variable (D : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

instance finiteDimensional_homogeneousSpace (l : ℕ) :
    FiniteDimensional ℝ (homogeneousSpace σ D V l) := by
  unfold homogeneousSpace
  infer_instance

abbrev CoordinateIndex : Type :=
  Σ l : Fin (D + 1), Fin (Module.finrank ℝ (homogeneousSpace σ D V l))

noncomputable def polynomialBasis :
    Module.Basis (CoordinateIndex σ D V) ℝ (PolynomialSpace σ D V) :=
  Pi.basis fun l => Module.finBasis ℝ (homogeneousSpace σ D V l)

noncomputable def scaledEquiv (ρ : CoordinateIndex σ D V → ℝ) (hρ : ∀ i, ρ i ≠ 0) :
    PolynomialSpace σ D V ≃ₗ[ℝ] EuclideanSpace ℝ (CoordinateIndex σ D V) :=
  (polynomialBasis σ D V).equivFun ≪≫ₗ
    LinearEquiv.piCongrRight (fun i => LinearEquiv.smulOfNeZero ℝ ℝ (ρ i) (hρ i)) ≪≫ₗ
      (EuclideanSpace.equiv (CoordinateIndex σ D V) ℝ).symm.toLinearEquiv

variable {σ D V}

theorem scaledEquiv_apply (ρ : CoordinateIndex σ D V → ℝ) (hρ : ∀ i, ρ i ≠ 0)
    (q : PolynomialSpace σ D V) (i : CoordinateIndex σ D V) :
    scaledEquiv σ D V ρ hρ q i = ρ i * (polynomialBasis σ D V).repr q i := by
  simp [scaledEquiv]

theorem repr_scaledEquiv_symm (ρ : CoordinateIndex σ D V → ℝ) (hρ : ∀ i, ρ i ≠ 0)
    (x : EuclideanSpace ℝ (CoordinateIndex σ D V)) (i : CoordinateIndex σ D V) :
    (polynomialBasis σ D V).repr ((scaledEquiv σ D V ρ hρ).symm x) i = x i / ρ i := by
  have h := scaledEquiv_apply ρ hρ ((scaledEquiv σ D V ρ hρ).symm x) i
  rw [LinearEquiv.apply_symm_apply] at h
  rw [h]
  field_simp [hρ i]

theorem polynomialBasis_apply (i : CoordinateIndex σ D V) :
    polynomialBasis σ D V i = Pi.single i.1 (Module.finBasis ℝ _ i.2) := by
  classical
  rw [polynomialBasis, Pi.basis_apply]

theorem repr_polynomialBasis (q : PolynomialSpace σ D V) (i : CoordinateIndex σ D V) :
    (polynomialBasis σ D V).repr q i = (Module.finBasis ℝ _).repr (q i.1) i.2 := by
  rw [polynomialBasis, Pi.basis_repr]

theorem repr_polynomialDilation (s : ℝ) (q : PolynomialSpace σ D V) (i : CoordinateIndex σ D V) :
    (polynomialBasis σ D V).repr (polynomialDilation σ D s q) i =
      s ^ (i.1 : ℕ) * (polynomialBasis σ D V).repr q i := by
  rw [repr_polynomialBasis, repr_polynomialBasis, polynomialDilation_apply, map_smul,
    Finsupp.smul_apply, smul_eq_mul]

def scaleWeight (R c₀ : ℝ) (i : CoordinateIndex σ D V) : ℝ := c₀ * R ^ (i.1 : ℕ)

theorem scaleWeight_pos {R c₀ : ℝ} (hR : 1 ≤ R) (hc₀ : 0 < c₀) (i : CoordinateIndex σ D V) :
    0 < scaleWeight R c₀ i := by
  unfold scaleWeight
  have : 0 < R := by linarith
  positivity

theorem norm_scaledEquiv_le_of_lt {R c₀ : ℝ} (hR : 1 ≤ R) (hc₀ : 0 < c₀) {m : ℕ}
    (v : PolynomialSpace σ D V) (hv : ∀ l : Fin (D + 1), m ≤ (l : ℕ) → v l = 0) :
    ‖scaledEquiv σ D V (scaleWeight R c₀) (fun i => (scaleWeight_pos hR hc₀ i).ne') v‖ ≤
      c₀ * R ^ m / R *
        ‖scaledEquiv σ D V (fun _ => 1) (fun _ => one_ne_zero) v‖ := by
  have hR0 : 0 < R := by linarith
  refine norm_le_of_abs_le (by positivity) fun i => ?_
  rw [scaledEquiv_apply, scaledEquiv_apply, one_mul, abs_mul, abs_of_pos
    (scaleWeight_pos hR hc₀ i)]
  by_cases hi : m ≤ (i.1 : ℕ)
  · rw [repr_polynomialBasis, hv i.1 hi, map_zero, Finsupp.zero_apply]
    simp
  · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    unfold scaleWeight
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc₀.le
    rw [le_div_iff₀ hR0, ← pow_succ]
    exact pow_le_pow_right₀ hR (by omega)

noncomputable def transferDefect (h : CoordinateSpace 𝔤) : ℝ :=
  ∑ i, ‖scaledEquiv σ D V (fun _ => 1) (fun _ => one_ne_zero)
    (transfer σ D h 1 (polynomialBasis σ D V i) - polynomialBasis σ D V i)‖

theorem transfer_polynomialBasis_sub_eq_zero (h2 : 2 ≤ σ.step) (h : CoordinateSpace 𝔤)
    (i : CoordinateIndex σ D V) (l : Fin (D + 1)) (hl : (i.1 : ℕ) ≤ l) :
    (transfer σ D h 1 (polynomialBasis σ D V i) - polynomialBasis σ D V i) l = 0 := by
  classical
  rw [polynomialBasis_apply, Pi.sub_apply]
  rcases (Fin.le_iff_val_le_val.2 hl).lt_or_eq with hlt | heq
  · rw [transfer_one_single_of_lt σ h2 h hlt, Pi.single_eq_of_ne hlt.ne', sub_zero]
  · subst heq
    rw [transfer_one_single_self σ h2 h, Pi.single_eq_same, sub_self]

noncomputable def transferMatrix (ρ : CoordinateIndex σ D V → ℝ) (hρ : ∀ i, ρ i ≠ 0)
    (h : CoordinateSpace 𝔤) (s : ℝ) :
    EuclideanSpace ℝ (CoordinateIndex σ D V) →ₗ[ℝ] EuclideanSpace ℝ (CoordinateIndex σ D V) :=
  (scaledEquiv σ D V ρ hρ).toLinearMap ∘ₗ transfer σ D h s ∘ₗ
    (scaledEquiv σ D V ρ hρ).symm.toLinearMap

theorem transferMatrix_comp (_h2 : 2 ≤ σ.step) (ρ : CoordinateIndex σ D V → ℝ)
    (hρ : ∀ i, ρ i ≠ 0) (h₁ h₂ : CoordinateSpace 𝔤) (s₁ s₂ : ℝ) :
    transferMatrix ρ hρ h₁ s₁ ∘ₗ transferMatrix ρ hρ h₂ s₂ =
      transferMatrix ρ hρ (σ.coordinateMul h₂ (σ.coordinateDilation s₂ h₁)) (s₁ * s₂) := by
  rw [transferMatrix, transferMatrix, transferMatrix, ← transfer_comp σ]
  ext x
  simp

theorem transferMatrix_zero_one (h2 : 2 ≤ σ.step) (ρ : CoordinateIndex σ D V → ℝ)
    (hρ : ∀ i, ρ i ≠ 0) : transferMatrix ρ hρ 0 1 = LinearMap.id := by
  rw [transferMatrix, transfer_zero_one σ h2]
  ext x
  simp

theorem norm_transferMatrix_le (h2 : 2 ≤ σ.step) {R c₀ : ℝ} (hR : 1 ≤ R) (hc₀ : 0 < c₀)
    (h : CoordinateSpace 𝔤) (hdef : transferDefect (σ := σ) (D := D) (V := V) h ≤ R) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (x : EuclideanSpace ℝ (CoordinateIndex σ D V)) :
    ‖transferMatrix (scaleWeight R c₀) (fun i => (scaleWeight_pos hR hc₀ i).ne') h s x‖ ≤
      2 * ‖x‖ := by
  have hR0 : 0 < R := by linarith
  set ρ := scaleWeight (σ := σ) (D := D) (V := V) R c₀ with hρdef
  have hρ : ∀ i, ρ i ≠ 0 := fun i => (scaleWeight_pos hR hc₀ i).ne'
  set S := scaledEquiv σ D V ρ hρ with hS
  set S₁ := scaledEquiv σ D V (fun _ => 1) (fun _ => one_ne_zero) with hS₁
  set β := polynomialBasis σ D V with hβ
  set q := S.symm x with hq
  set N : PolynomialSpace σ D V →ₗ[ℝ] PolynomialSpace σ D V :=
    transfer σ D h 1 - LinearMap.id with hN
  have hx : S q = x := LinearEquiv.apply_symm_apply _ _
  have hstep1 : ‖S (transfer σ D h s q)‖ ≤ ‖S (transfer σ D h 1 q)‖ := by
    rw [transfer_eq_polynomialDilation, LinearMap.comp_apply]
    refine (norm_le_of_abs_le (c := 1) zero_le_one fun i => ?_).trans (one_mul _).le
    rw [scaledEquiv_apply, scaledEquiv_apply, repr_polynomialDilation, one_mul, abs_mul,
      abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hs0 _)]
    have hp : s ^ (i.1 : ℕ) ≤ 1 := pow_le_one₀ hs0 hs1
    calc _ ≤ |ρ i| * (1 * |(β.repr (transfer σ D h 1 q)) i|) := by gcongr
      _ = _ := by ring
  have hNq : N q = ∑ i, β.repr q i • N (β i) := by
    conv_lhs => rw [← β.sum_repr q]
    rw [map_sum]
    simp only [map_smul]
  have hstep2 : ‖S (N q)‖ ≤ ‖x‖ * (transferDefect (σ := σ) (D := D) (V := V) h / R) := by
    rw [hNq, map_sum, transferDefect, Finset.sum_div, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [map_smul, norm_smul, Real.norm_eq_abs]
    have hblock := norm_scaledEquiv_le_of_lt (σ := σ) (D := D) (V := V) hR hc₀ (m := i.1)
      (N (β i)) (fun l hl => transfer_polynomialBasis_sub_eq_zero h2 h i l hl)
    have hrepr : β.repr q i = x i / ρ i := repr_scaledEquiv_symm ρ hρ x i
    have hρi : 0 < ρ i := scaleWeight_pos hR hc₀ i
    have hxi := abs_apply_le_norm x i
    rw [hrepr, abs_div, abs_of_pos hρi]
    have e : c₀ * R ^ (i.1 : ℕ) = ρ i := rfl
    rw [e] at hblock
    calc |x i| / ρ i * ‖S (N (β i))‖ ≤ |x i| / ρ i * (ρ i / R * ‖S₁ (N (β i))‖) :=
          mul_le_mul_of_nonneg_left hblock (by positivity)
      _ = |x i| * (‖S₁ (N (β i))‖ / R) := by field_simp
      _ ≤ ‖x‖ * (‖S₁ (N (β i))‖ / R) := mul_le_mul_of_nonneg_right hxi (by positivity)
      _ = ‖x‖ * (‖S₁ (transfer σ D h 1 (β i) - β i)‖ / R) := rfl
  have hsplit : S (transfer σ D h 1 q) = x + S (N q) := by
    rw [hN, LinearMap.sub_apply, LinearMap.id_apply, map_sub, hx]
    abel
  have hratio : transferDefect (σ := σ) (D := D) (V := V) h / R ≤ 1 :=
    (div_le_one hR0).2 hdef
  change ‖S (transfer σ D h s q)‖ ≤ 2 * ‖x‖
  calc ‖S (transfer σ D h s q)‖ ≤ ‖S (transfer σ D h 1 q)‖ := hstep1
    _ ≤ ‖x‖ + ‖S (N q)‖ := by rw [hsplit]; exact norm_add_le _ _
    _ ≤ ‖x‖ + ‖x‖ * 1 := by
        have := mul_le_mul_of_nonneg_left hratio (norm_nonneg x)
        linarith
    _ = 2 * ‖x‖ := by ring

end B0206.Polynomial
