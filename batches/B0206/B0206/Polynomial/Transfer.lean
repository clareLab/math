module

public import B0206.Polynomial.Taylor
public import B0206.Base.Carnot.HomogeneousStructure
public import B0206.Base.Carnot.LeftInvariantField

@[expose] public section

namespace B0206.Polynomial

open B0206.Base Finset Filter Topology
open scoped ContDiff Nat

variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤] (σ : Stratification 𝔤)
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem coordinateDilation_coordinateMul (r : ℝ) (a b : CoordinateSpace 𝔤) :
    σ.coordinateDilation r (σ.coordinateMul a b) =
      σ.coordinateMul (σ.coordinateDilation r a) (σ.coordinateDilation r b) := by
  simp only [Stratification.coordinateDilation_apply, Stratification.coordinateMul,
    LinearEquiv.symm_apply_apply, σ.dilation_bchProduct]

theorem coordinateDilation_coordinateDilation (r t : ℝ) (x : CoordinateSpace 𝔤) :
    σ.coordinateDilation r (σ.coordinateDilation t x) = σ.coordinateDilation (r * t) x := by
  simp only [Stratification.coordinateDilation_apply, LinearEquiv.symm_apply_apply,
    σ.dilation_dilation]

theorem coordinateDilation_zero_left (x : CoordinateSpace 𝔤) : σ.coordinateDilation 0 x = 0 := by
  simp [coordinateDilation_eq_sum]

theorem contDiff_coordinateMul_left (h : CoordinateSpace 𝔤) :
    ContDiff ℝ ∞ (fun y => σ.coordinateMul h y) := by
  have h1 : ContDiff ℝ ∞ (fun y : CoordinateSpace 𝔤 => (h, y)) :=
    contDiff_const.prodMk contDiff_id
  have h3 := (σ.contDiff_coordinateMul (n := ∞)).comp h1
  simp only [Function.comp_def] at h3
  exact h3

theorem contDiff_affine (h : CoordinateSpace 𝔤) (s : ℝ) :
    ContDiff ℝ ∞ (fun y => σ.coordinateMul h (σ.coordinateDilation s y)) := by
  have h1 : ContDiff ℝ ∞ (fun y : CoordinateSpace 𝔤 => (h, σ.coordinateDilation s y)) :=
    contDiff_const.prodMk (σ.coordinateDilation s).contDiff
  have h3 := (σ.contDiff_coordinateMul (n := ∞)).comp h1
  simp only [Function.comp_def] at h3
  exact h3

theorem contDiff_toFunction_affine {D : ℕ} (q : PolynomialSpace σ D V) (h : CoordinateSpace 𝔤)
    (s : ℝ) :
    ContDiff ℝ ∞ (fun y => toFunction σ D q (σ.coordinateMul h (σ.coordinateDilation s y))) :=
  (contDiff_toFunction σ q).comp (contDiff_affine σ h s)

theorem taylor_add {D : ℕ} {F G : CoordinateSpace 𝔤 → V} (hF : ContDiff ℝ ∞ F)
    (hG : ContDiff ℝ ∞ G) : taylor σ D (F + G) = taylor σ D F + taylor σ D G := by
  rw [taylor, jet_add hF hG, map_add]
  rfl

theorem isPolynomialCurve_homogeneousSpace_coordinateMul {D : ℕ} {l : ℕ}
    {p : CoordinateSpace 𝔤 → V} (hp : p ∈ homogeneousSpace σ D V l) (h y : CoordinateSpace 𝔤) :
    IsPolynomialCurve l (fun t => p (σ.coordinateMul h (σ.coordinateDilation t y))) := by
  obtain ⟨J, rfl⟩ := exists_eq_radialComponent σ hp
  simp only [radialComponent, jetTerm]
  refine isPolynomialCurve_sum _ fun i hi => ?_
  have hw : weight σ i = l := (Finset.mem_filter.1 hi).2
  refine ((IsPolynomialCurve.multilinear (d := fun k => ((i.2 k : ℕ) + 1))
    (fun k => isPolynomialCurve_coordinateLayerProjection_coordinateMul σ h y (i.2 k))
    (J i.1)).smul _).mono ?_
  rw [← hw]
  rfl

theorem isPolynomialCurve_toFunction_affine {D : ℕ} (q : PolynomialSpace σ D V)
    (h : CoordinateSpace 𝔤) (s : ℝ) (y : CoordinateSpace 𝔤) :
    IsPolynomialCurve D (fun t => toFunction σ D q
      (σ.coordinateMul h (σ.coordinateDilation s (σ.coordinateDilation t y)))) := by
  have e : ∀ t : ℝ, σ.coordinateDilation s (σ.coordinateDilation t y) =
      σ.coordinateDilation t (σ.coordinateDilation s y) := fun t => by
    rw [coordinateDilation_coordinateDilation, coordinateDilation_coordinateDilation, mul_comm]
  simp only [e, toFunction_apply]
  exact isPolynomialCurve_sum _ fun l _ =>
    (isPolynomialCurve_homogeneousSpace_coordinateMul σ (q l).2 h _).mono
      (Nat.lt_succ_iff.1 l.2)

noncomputable def transfer (D : ℕ) (h : CoordinateSpace 𝔤) (s : ℝ) :
    PolynomialSpace σ D V →ₗ[ℝ] PolynomialSpace σ D V where
  toFun q := taylor σ D (fun y => toFunction σ D q (σ.coordinateMul h (σ.coordinateDilation s y)))
  map_add' q r := by
    have e : (fun y => toFunction σ D (q + r) (σ.coordinateMul h (σ.coordinateDilation s y))) =
        (fun y => toFunction σ D q (σ.coordinateMul h (σ.coordinateDilation s y))) +
          (fun y => toFunction σ D r (σ.coordinateMul h (σ.coordinateDilation s y))) := by
      funext y
      simp
    rw [e, taylor_add σ (contDiff_toFunction_affine σ q h s) (contDiff_toFunction_affine σ r h s)]
  map_smul' c q := by
    have e : (fun y => toFunction σ D (c • q) (σ.coordinateMul h (σ.coordinateDilation s y))) =
        c • (fun y => toFunction σ D q (σ.coordinateMul h (σ.coordinateDilation s y))) := by
      funext y
      simp
    rw [e, taylor_smul σ (contDiff_toFunction_affine σ q h s)]
    rfl

theorem transfer_apply {D : ℕ} (h : CoordinateSpace 𝔤) (s : ℝ) (q : PolynomialSpace σ D V) :
    transfer σ D h s q =
      taylor σ D (fun y => toFunction σ D q (σ.coordinateMul h (σ.coordinateDilation s y))) :=
  rfl

theorem toFunction_transfer {D : ℕ} (h : CoordinateSpace 𝔤) (s : ℝ) (q : PolynomialSpace σ D V) :
    toFunction σ D (transfer σ D h s q) =
      fun y => toFunction σ D q (σ.coordinateMul h (σ.coordinateDilation s y)) :=
  toFunction_taylor_of_isPolynomialCurve σ (contDiff_toFunction_affine σ q h s)
    (isPolynomialCurve_toFunction_affine σ q h s)

variable (h2 : 2 ≤ σ.step)
include h2

omit h2 in
theorem transfer_comp {D : ℕ} (h₁ h₂ : CoordinateSpace 𝔤) (s₁ s₂ : ℝ) :
    transfer σ D (V := V) h₁ s₁ ∘ₗ transfer σ D h₂ s₂ =
      transfer σ D (σ.coordinateMul h₂ (σ.coordinateDilation s₂ h₁)) (s₁ * s₂) := by
  refine LinearMap.ext fun q => ?_
  rw [LinearMap.comp_apply, transfer_apply σ h₁, toFunction_transfer, transfer_apply]
  congr 1
  funext y
  dsimp only
  rw [coordinateDilation_coordinateMul, coordinateDilation_coordinateDilation,
    σ.coordinateMul_assoc, mul_comm]

theorem transfer_zero_one {D : ℕ} : transfer σ D (V := V) 0 1 = LinearMap.id := by
  refine LinearMap.ext fun q => ?_
  rw [transfer_apply, LinearMap.id_apply]
  have e : (fun y => toFunction σ D q (σ.coordinateMul 0 (σ.coordinateDilation 1 y))) =
      toFunction σ D q := by
    funext y
    rw [coordinateDilation_one, σ.coordinateMul_zero_left h2]
  rw [e, taylor_toFunction]

omit h2 in
theorem transfer_eq_polynomialDilation {D : ℕ} (h : CoordinateSpace 𝔤) (s : ℝ) :
    transfer σ D (V := V) h s = polynomialDilation σ D s ∘ₗ transfer σ D h 1 := by
  refine LinearMap.ext fun q => ?_
  rw [LinearMap.comp_apply, transfer_apply, transfer_apply]
  rw [← taylor_comp_coordinateDilation σ
    (contDiff_toFunction_affine σ q h 1)]
  simp only [coordinateDilation_one]

theorem tendsto_coordinateMul_coordinateDilation_inv (h y : CoordinateSpace 𝔤) :
    Tendsto (fun t : ℝ => σ.coordinateMul (σ.coordinateDilation t⁻¹ h) y) atTop (𝓝 y) := by
  have h1 : Tendsto (fun t : ℝ => σ.coordinateDilation t⁻¹ h) atTop (𝓝 0) := by
    have hc := ((contDiff_coordinateDilation_left σ h).continuous.tendsto 0)
    rw [coordinateDilation_zero_left σ h] at hc
    exact hc.comp tendsto_inv_atTop_zero
  have h2' := ((σ.continuous_coordinateMul).tendsto ((0 : CoordinateSpace 𝔤), y)).comp
    (h1.prodMk_nhds tendsto_const_nhds)
  rw [σ.coordinateMul_zero_left h2] at h2'
  exact h2'

theorem radialComponent_transfer_single {D : ℕ} (h : CoordinateSpace 𝔤) (m : Fin (D + 1))
    (p : homogeneousSpace σ D V m) (y : CoordinateSpace 𝔤) :
    radialComponent σ m (jet D (fun y => (p : CoordinateSpace 𝔤 → V) (σ.coordinateMul h y))) y =
        (p : CoordinateSpace 𝔤 → V) y ∧
      ∀ k, (m : ℕ) < k → k ≤ D → radialComponent σ k
        (jet D (fun y => (p : CoordinateSpace 𝔤 → V) (σ.coordinateMul h y))) y = 0 := by
  have hpm := p.2
  have hfs : ContDiff ℝ ∞ (fun y => (p : CoordinateSpace 𝔤 → V) (σ.coordinateMul h y)) :=
    (contDiff_of_mem_homogeneousSpace σ hpm).comp (contDiff_coordinateMul_left σ h)
  have hpoly := (isPolynomialCurve_homogeneousSpace_coordinateMul σ hpm h y).mono
    (Nat.lt_succ_iff.1 m.2)
  refine eq_of_tendsto_atTop D m (Nat.lt_succ_iff.1 m.2)
    (fun k => radialComponent σ k
      (jet D (fun y => (p : CoordinateSpace 𝔤 → V) (σ.coordinateMul h y))) y)
    (fun t => (p : CoordinateSpace 𝔤 → V) (σ.coordinateMul (σ.coordinateDilation t⁻¹ h) y))
    _ (fun t ht => ?_) (((contDiff_of_mem_homogeneousSpace σ hpm).continuous.tendsto y).comp
      (tendsto_coordinateMul_coordinateDilation_inv σ h2 h y))
  rw [← coordinateDilation_expansion_of_isPolynomialCurve σ hfs hpoly t,
    ← homogeneousSpace_coordinateDilation σ hpm, coordinateDilation_coordinateMul,
    coordinateDilation_coordinateDilation, mul_inv_cancel₀ ht.ne', coordinateDilation_one]

omit h2 in
theorem transfer_one_single {D : ℕ} (h : CoordinateSpace 𝔤) (m : Fin (D + 1))
    (p : homogeneousSpace σ D V m) :
    transfer σ D h 1 (Pi.single m p) =
      taylor σ D (fun y => (p : CoordinateSpace 𝔤 → V) (σ.coordinateMul h y)) := by
  classical
  rw [transfer_apply]
  congr 1
  funext y
  rw [coordinateDilation_one, toFunction_apply,
    Finset.sum_eq_single m (fun b _ hb => by simp [hb])
      (fun hm => absurd (Finset.mem_univ m) hm)]
  simp

theorem transfer_one_single_self {D : ℕ} (h : CoordinateSpace 𝔤) (m : Fin (D + 1))
    (p : homogeneousSpace σ D V m) : transfer σ D h 1 (Pi.single m p) m = p := by
  rw [transfer_one_single σ h m p]
  apply Subtype.ext
  funext y
  rw [taylor_apply_coe]
  exact (radialComponent_transfer_single σ h2 h m p y).1

theorem transfer_one_single_of_lt {D : ℕ} (h : CoordinateSpace 𝔤) {m l : Fin (D + 1)}
    (hml : m < l) (p : homogeneousSpace σ D V m) : transfer σ D h 1 (Pi.single m p) l = 0 := by
  rw [transfer_one_single σ h m p]
  apply Subtype.ext
  funext y
  rw [taylor_apply_coe]
  exact (radialComponent_transfer_single σ h2 h m p y).2 l hml (Nat.lt_succ_iff.1 l.2)

end B0206.Polynomial
