module

public import B0206.Polynomial.Bump
public import B0206.Polynomial.Norm

@[expose] public section

namespace B0206.Polynomial

open B0206.Base Finset Filter Topology Metric
open scoped ContDiff Nat

variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤] (σ : Stratification 𝔤)
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable (D : ℕ) (g : CoordinateSpace 𝔤 → V)

noncomputable def scaledTaylor (ζ : CoordinateSpace 𝔤) (τ : ℝ) : PolynomialSpace σ D V :=
  taylor σ D (fun y => g (σ.coordinateMul ζ (σ.coordinateDilation τ y)))

variable {D g}

theorem iteratedFDeriv_real_apply_const {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (G : ℝ → W) (k : ℕ) (a t : ℝ) :
    iteratedFDeriv ℝ k G a (fun _ => t) = t ^ k • iteratedFDeriv ℝ k G a (fun _ => 1) := by
  have e : (fun _ : Fin k => t) = fun i => t • (fun _ : Fin k => (1 : ℝ)) i := by
    funext i
    simp
  rw [e, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

theorem sub_toFunction_taylor_coordinateDilation {F : CoordinateSpace 𝔤 → V}
    (hF : ContDiff ℝ ∞ F) (τ : ℝ) (x : CoordinateSpace 𝔤) :
    F (σ.coordinateDilation τ x) - toFunction σ D (taylor σ D F) (σ.coordinateDilation τ x) =
      τ ^ (D + 1) • (((D ! : ℝ)⁻¹) • ∫ u in (0 : ℝ)..1, (1 - u) ^ D •
        iteratedFDeriv ℝ (D + 1) (fun t => F (σ.coordinateDilation t x)) (u * τ)
          (fun _ => 1)) := by
  set G : ℝ → V := fun t => F (σ.coordinateDilation t x) with hGdef
  have hG : ContDiff ℝ ∞ G := hF.comp (contDiff_coordinateDilation_left σ x)
  have hT := map_add_eq_sum_add_integral_iteratedFDeriv (f := G) (x := 0) (y := τ) (n := D)
    fun t _ => hG.contDiffAt.of_le (by exact_mod_cast le_top)
  rw [zero_add] at hT
  have h1 : toFunction σ D (taylor σ D F) (σ.coordinateDilation τ x) =
      ∑ k ∈ range (D + 1), (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k G 0 (fun _ => τ) := by
    rw [toFunction_coordinateDilation, ← Fin.sum_univ_eq_sum_range (fun k =>
      (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k G 0 (fun _ => τ))]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [taylor_apply_coe, radialComponent_jet_eq_iteratedFDeriv σ hF x l
      (Nat.lt_succ_iff.1 l.2), iteratedFDeriv_real_apply_const G l 0 τ, smul_comm]
  have h2 : ∫ u in (0 : ℝ)..1, (1 - u) ^ D • iteratedFDeriv ℝ (D + 1) G (0 + u • τ)
      (fun _ => τ) = τ ^ (D + 1) • ∫ u in (0 : ℝ)..1, (1 - u) ^ D •
        iteratedFDeriv ℝ (D + 1) G (u * τ) (fun _ => 1) := by
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [zero_add, smul_eq_mul]
    rw [iteratedFDeriv_real_apply_const G (D + 1) (u * τ) τ, smul_comm]
  have hGτ : G τ = F (σ.coordinateDilation τ x) := rfl
  rw [← hGτ, h1, hT, h2, add_sub_cancel_left, smul_comm]

variable (g)

noncomputable def radialFunction : ℝ × (CoordinateSpace 𝔤 × CoordinateSpace 𝔤) → V :=
  fun p => g (σ.coordinateMul p.2.2 (σ.coordinateDilation p.1 p.2.1))

noncomputable def remainderIntegrand (D : ℕ) :
    ℝ × (ℝ × (CoordinateSpace 𝔤 × CoordinateSpace 𝔤)) → V :=
  fun p => (1 - p.1) ^ D • iteratedFDeriv ℝ (D + 1) (radialFunction σ g)
    (p.1 * p.2.1, p.2.2) (fun _ => (1, 0))

noncomputable def remainder (D : ℕ) : ℝ × (CoordinateSpace 𝔤 × CoordinateSpace 𝔤) → V :=
  fun p => ((D ! : ℝ)⁻¹) • ∫ u in (0 : ℝ)..1, remainderIntegrand σ g D (u, p)

variable {g}

omit [FiniteDimensional ℝ V] in
theorem contDiff_radialFunction (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (radialFunction σ g) := by
  have h0 : ContDiff ℝ ∞ (fun p : ℝ × (CoordinateSpace 𝔤 × CoordinateSpace 𝔤) =>
      (p.1, p.2.1)) := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have h1 := (contDiff_coordinateDilation σ).comp h0
  simp only [Function.comp_def] at h1
  have h3 := hg.comp (contDiff_coordinateMul_comp σ (contDiff_snd.comp contDiff_snd) h1)
  simp only [Function.comp_def] at h3
  exact h3

omit [FiniteDimensional ℝ V] in
theorem contDiff_remainderIntegrand (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (remainderIntegrand σ g D) := by
  have hW := (contDiff_radialFunction σ hg).iteratedFDeriv_right (m := ∞) (i := D + 1)
    (by simp)
  have hpt : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × (CoordinateSpace 𝔤 × CoordinateSpace 𝔤)) =>
      (p.1 * p.2.1, p.2.2)) :=
    (contDiff_fst.mul (contDiff_fst.comp contDiff_snd)).prodMk (contDiff_snd.comp contDiff_snd)
  have happ := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (D + 1) =>
    ℝ × (CoordinateSpace 𝔤 × CoordinateSpace 𝔤)) V (fun _ => (1, 0))).contDiff.comp
      (hW.comp hpt)
  exact ((contDiff_const.sub contDiff_fst).pow D).smul happ

theorem contDiff_remainder (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (remainder σ g D) :=
  (contDiff_intervalIntegral (contDiff_remainderIntegrand σ hg)).const_smul _

omit [FiniteDimensional ℝ V] in
theorem iteratedFDeriv_radial_eq (hg : ContDiff ℝ ∞ g) (x ζ : CoordinateSpace 𝔤) (a : ℝ) :
    iteratedFDeriv ℝ (D + 1) (fun t => g (σ.coordinateMul ζ (σ.coordinateDilation t x))) a
        (fun _ => 1) =
      iteratedFDeriv ℝ (D + 1) (radialFunction σ g) (a, (x, ζ)) (fun _ => (1, 0)) := by
  have h := iteratedFDeriv_slice_left (contDiff_radialFunction σ hg) (x, ζ) (D + 1) a
  have e : (fun t => g (σ.coordinateMul ζ (σ.coordinateDilation t x))) =
      fun t => radialFunction σ g (t, (x, ζ)) := rfl
  rw [e, h]
  rfl

theorem sub_taylor_eq_remainder (hg : ContDiff ℝ ∞ g) (ζ : CoordinateSpace 𝔤) (τ : ℝ)
    (x : CoordinateSpace 𝔤) :
    g (σ.coordinateMul ζ (σ.coordinateDilation τ x)) - toFunction σ D
        (taylor σ D (fun w => g (σ.coordinateMul ζ w))) (σ.coordinateDilation τ x) =
      τ ^ (D + 1) • remainder σ g D (τ, (x, ζ)) := by
  have hF : ContDiff ℝ ∞ (fun w => g (σ.coordinateMul ζ w)) :=
    hg.comp (contDiff_coordinateMul_left σ ζ)
  rw [sub_toFunction_taylor_coordinateDilation σ hF τ x]
  congr 2
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp only [remainderIntegrand]
  rw [← iteratedFDeriv_radial_eq σ hg x ζ (u * τ)]

variable (h2 : 2 ≤ σ.step)
include h2

theorem scaledTaylor_eq_zero (hg0 : ∀ ζ, 1 ≤ σ.coordinateDist 0 ζ → g =ᶠ[𝓝 ζ] 0)
    {ζ : CoordinateSpace 𝔤} (hζ : 1 ≤ σ.coordinateDist 0 ζ) (τ : ℝ) :
    scaledTaylor σ D g ζ τ = 0 := by
  refine taylor_eq_zero σ ?_
  have hc : Continuous (fun y => σ.coordinateMul ζ (σ.coordinateDilation τ y)) :=
    (contDiff_affine σ ζ τ).continuous
  have ht := hc.tendsto 0
  simp only [map_zero, σ.coordinateMul_zero_right h2] at ht
  exact ht.eventually (hg0 ζ hζ)

omit h2 in
theorem scaledTaylor_zero_apply (hg : ContDiff ℝ ∞ g) (ζ : CoordinateSpace 𝔤) (τ : ℝ) :
    (scaledTaylor σ D g ζ τ 0 : CoordinateSpace 𝔤 → V) 0 = g (σ.coordinateMul ζ 0) := by
  have hF : ContDiff ℝ ∞ (fun y => g (σ.coordinateMul ζ (σ.coordinateDilation τ y))) :=
    hg.comp (contDiff_affine σ ζ τ)
  rw [scaledTaylor, taylor_apply_coe, Fin.val_zero,
    radialComponent_jet_eq_iteratedFDeriv σ hF 0 0 (Nat.zero_le D)]
  simp

omit h2 in
theorem scaledTaylor_coordinateMul_sub_transfer (hg : ContDiff ℝ ∞ g) (ζ h : CoordinateSpace 𝔤)
    (τ s : ℝ) : scaledTaylor σ D g (σ.coordinateMul ζ (σ.coordinateDilation τ h)) (τ * s) -
      transfer σ D h s (scaledTaylor σ D g ζ τ) =
        taylor σ D (fun y => τ ^ (D + 1) •
          remainder σ g D (τ, (σ.coordinateMul h (σ.coordinateDilation s y), ζ))) := by
  have hF : ContDiff ℝ ∞ (fun w => g (σ.coordinateMul ζ w)) :=
    hg.comp (contDiff_coordinateMul_left σ ζ)
  have e1 : (fun y => g (σ.coordinateMul (σ.coordinateMul ζ (σ.coordinateDilation τ h))
      (σ.coordinateDilation (τ * s) y))) = fun y => g (σ.coordinateMul ζ
        (σ.coordinateDilation τ (σ.coordinateMul h (σ.coordinateDilation s y)))) := by
    funext y
    rw [coordinateDilation_coordinateMul, coordinateDilation_coordinateDilation,
      σ.coordinateMul_assoc]
  have e2 : scaledTaylor σ D g ζ τ = polynomialDilation σ D τ
      (taylor σ D (fun w => g (σ.coordinateMul ζ w))) :=
    taylor_comp_coordinateDilation σ hF τ
  have e3 : transfer σ D h s (scaledTaylor σ D g ζ τ) = taylor σ D (fun y => toFunction σ D
      (taylor σ D (fun w => g (σ.coordinateMul ζ w)))
        (σ.coordinateDilation τ (σ.coordinateMul h (σ.coordinateDilation s y)))) := by
    rw [e2, transfer_apply, toFunction_polynomialDilation]
  have hA : ContDiff ℝ ∞ (fun y => σ.coordinateDilation τ
      (σ.coordinateMul h (σ.coordinateDilation s y))) :=
    (σ.coordinateDilation τ).contDiff.comp (contDiff_affine σ h s)
  have hP : ContDiff ℝ ∞ (fun y => toFunction σ D
      (taylor σ D (fun w => g (σ.coordinateMul ζ w)))
        (σ.coordinateDilation τ (σ.coordinateMul h (σ.coordinateDilation s y)))) :=
    (contDiff_toFunction σ _).comp hA
  have hQ : ContDiff ℝ ∞ (fun y => g (σ.coordinateMul ζ
      (σ.coordinateDilation τ (σ.coordinateMul h (σ.coordinateDilation s y))))) :=
    hF.comp hA
  rw [scaledTaylor, e1, e3, ← taylor_sub σ hQ hP]
  congr 1
  funext y
  simp only [Pi.sub_apply]
  exact sub_taylor_eq_remainder σ hg ζ τ _

end B0206.Polynomial
