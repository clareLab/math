module

public import B0127.Positivity.GNS
public import B0127.Positivity.Rational
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace B0127

open MonoidAlgebra FreeStarAlgebra Filter Topology
open scoped ComplexOrder

variable {W : Type} {ρs : Set (FreeStarAlgebra W)} {tr : Bool}

def intTerm (z : ℤ) (u : ℕ) (s : List W) : Poly W :=
  if 0 ≤ z then Poly.rep z.toNat [(u, s)] else Poly.rep (-z).toNat [(u + 2, s)]

theorem val_intTerm (z : ℤ) (u : ℕ) (s : List W) :
    (intTerm z u s).val = (z : ℂ) • (Complex.I ^ u • word s) := by
  unfold intTerm
  split_ifs with h
  · rw [Poly.val_rep, Poly.val_cons, Poly.val_nil, add_zero]
    congr 1
    exact_mod_cast Int.toNat_of_nonneg h
  · rw [Poly.val_rep, Poly.val_cons, Poly.val_nil, add_zero, pow_add, Complex.I_sq, mul_neg_one,
      neg_smul, smul_neg, ← neg_smul]
    congr 1
    have h' : ((-z).toNat : ℤ) = -z := Int.toNat_of_nonneg (by omega)
    have h'' : (((-z).toNat : ℕ) : ℂ) = -(z : ℂ) := by exact_mod_cast h'
    rw [h'', neg_neg]

namespace State

variable (φ : FreeStarAlgebra W →ₗ[ℂ] ℂ) (hφ : ∀ c ∈ quadraticModule ⊤ ρs tr, 0 ≤ φ c)
  (hstar : ∀ a, φ (star a) = star (φ a))
include hφ hstar

theorem map_word_mul_mul_word {ρ : FreeStarAlgebra W} (hρ : ρ ∈ ρs) (s s' : List W) :
    φ (word s * ρ * word s') = 0 := by
  set w := φ (word s * ρ * word s')
  have hu : ∀ u : ℕ, 0 ≤ Complex.I ^ u * w + star (Complex.I ^ u * w) := fun u => by
    have h := hφ _ (quadraticModule.generator_mem (Or.inr (Or.inl ⟨u, s, s', ρ, hρ, rfl⟩)))
    rwa [map_add, hstar, map_smul, smul_eq_mul] at h
  have h0 := hu 0
  have h1 := hu 1
  have h2 := hu 2
  have h3 := hu 3
  rw [pow_zero, one_mul] at h0
  rw [pow_one] at h1
  rw [Complex.I_sq, neg_one_mul, star_neg, ← neg_add, neg_nonneg] at h2
  rw [pow_succ, Complex.I_sq, neg_one_mul, neg_mul, star_neg, ← neg_add, neg_nonneg] at h3
  have e0 := le_antisymm h2 h0
  have e1 := le_antisymm h3 h1
  apply Complex.ext
  · have := congrArg Complex.re e0
    simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.zero_re] at this
    simp only [Complex.zero_re]
    linarith
  · have := congrArg Complex.re e1
    simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.zero_re, Complex.mul_re,
      Complex.I_re, Complex.I_im] at this
    simp only [Complex.zero_im]
    linarith

theorem map_mul_mul {ρ : FreeStarAlgebra W} (hρ : ρ ∈ ρs) (a b : FreeStarAlgebra W) :
    φ (a * ρ * b) = 0 := by
  have hb : ∀ (s : List W) (b : FreeStarAlgebra W), φ (word s * ρ * b) = 0 := fun s b => by
    induction b using induction_word with
    | zero => rw [mul_zero, map_zero]
    | add x y hx hy => rw [mul_add, map_add, hx, hy, add_zero]
    | smul_word c s' =>
      rw [mul_smul_comm, map_smul, map_word_mul_mul_word φ hφ hstar hρ, smul_zero]
  induction a using induction_word with
  | zero => rw [zero_mul, zero_mul, map_zero]
  | add x y hx hy => rw [add_mul, add_mul, map_add, hx, hy, add_zero]
  | smul_word c s => rw [smul_mul_assoc, smul_mul_assoc, map_smul, hb, smul_zero]

omit hφ in
theorem map_star_mul_self_im (b : FreeStarAlgebra W) : (φ (star b * b)).im = 0 := by
  have h := hstar (star b * b)
  rw [star_mul, star_star] at h
  exact (Complex.conj_eq_iff_im.mp h.symm)

omit hφ hstar in
theorem expand (F : Finset (FreeMonoid W)) (c : F → ℂ) :
    φ (star (∑ m : F, c m • word (FreeMonoid.toList m.1)) *
      ∑ m : F, c m • word (FreeMonoid.toList m.1)) =
        ∑ m : F, ∑ m' : F, (star (c m) * c m') *
          φ (star (word (FreeMonoid.toList m.1)) * word (FreeMonoid.toList m'.1)) := by
  rw [star_sum, Finset.sum_mul_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun m' _ => ?_
  rw [star_smul, smul_mul_smul_comm, map_smul, smul_eq_mul]

omit hstar in
theorem nonneg_scaled (p : Poly W) (r : ℝ) :
    0 ≤ φ (star (Complex.ofReal r • p.val) * (Complex.ofReal r • p.val)) := by
  rw [star_smul, smul_mul_smul_comm, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
  exact hφ _ (quadraticModule.smul_mem (quadraticModule.generator_mem (Or.inl ⟨p, rfl⟩))
    (Subfield.mem_top _) (mul_self_nonneg _))

omit hφ hstar in
theorem approx_eq (F : Finset (FreeMonoid W)) (c : F → ℂ) (N : ℕ) :
    ∃ p : Poly W, ∑ m : F, (((⌊((N : ℝ) + 1) * (c m).re⌋ / ((N : ℝ) + 1) : ℝ) : ℂ) +
      ((⌊((N : ℝ) + 1) * (c m).im⌋ / ((N : ℝ) + 1) : ℝ) : ℂ) * Complex.I) •
        word (FreeMonoid.toList m.1) = Complex.ofReal ((N : ℝ) + 1)⁻¹ • p.val := by
  refine ⟨(Finset.univ : Finset F).toList.flatMap fun m =>
    intTerm ⌊((N : ℝ) + 1) * (c m).re⌋ 0 (FreeMonoid.toList m.1) ++
      intTerm ⌊((N : ℝ) + 1) * (c m).im⌋ 1 (FreeMonoid.toList m.1), ?_⟩
  rw [List.flatMap, Poly.val_sum, List.map_map]
  rw [show ((Finset.univ : Finset F).toList.map (Poly.val ∘ fun m =>
      intTerm ⌊((N : ℝ) + 1) * (c m).re⌋ 0 (FreeMonoid.toList m.1) ++
        intTerm ⌊((N : ℝ) + 1) * (c m).im⌋ 1 (FreeMonoid.toList m.1))).sum =
      ∑ m : F, Poly.val (intTerm ⌊((N : ℝ) + 1) * (c m).re⌋ 0 (FreeMonoid.toList m.1) ++
        intTerm ⌊((N : ℝ) + 1) * (c m).im⌋ 1 (FreeMonoid.toList m.1)) from
    Finset.sum_map_toList _ _]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Poly.val_append, val_intTerm, val_intTerm, pow_zero, one_smul, pow_one, smul_smul,
    ← add_smul, smul_smul]
  congr 1
  push_cast
  ring

theorem nonneg (b : FreeStarAlgebra W) : 0 ≤ φ (star b * b) := by
  refine Complex.le_def.mpr ⟨?_, ?_⟩
  swap
  · rw [Complex.zero_im, map_star_mul_self_im φ hstar]
  rw [Complex.zero_re]
  set F := b.coeff.support
  let e : (F → ℂ) → FreeStarAlgebra W := fun c => ∑ m : F, c m • word (FreeMonoid.toList m.1)
  have hb : b = e fun m => b.coeff m.1 := by
    conv_lhs => rw [eq_sum_smul_word b]
    exact (Finset.sum_coe_sort F fun m => b.coeff m • word (FreeMonoid.toList m)).symm
  let g : (F → ℂ) → ℝ := fun c => (φ (star (e c) * e c)).re
  have hg : Continuous g := by
    have : g = fun c => (∑ m : F, ∑ m' : F, (star (c m) * c m') *
        φ (star (word (FreeMonoid.toList m.1)) * word (FreeMonoid.toList m'.1))).re := by
      funext c
      exact congrArg Complex.re (expand φ F c)
    rw [this]
    fun_prop
  let cN : ℕ → F → ℂ := fun N m => ((⌊((N : ℝ) + 1) * (b.coeff m.1).re⌋ / ((N : ℝ) + 1) : ℝ) :
    ℂ) + ((⌊((N : ℝ) + 1) * (b.coeff m.1).im⌋ / ((N : ℝ) + 1) : ℝ) : ℂ) * Complex.I
  have hcN : ∀ N, 0 ≤ g (cN N) := fun N => by
    obtain ⟨p, hp⟩ := approx_eq F (fun m => b.coeff m.1) N
    have h := nonneg_scaled φ hφ p ((N : ℝ) + 1)⁻¹
    rw [← hp] at h
    exact (Complex.le_def.mp h).1
  have hfloor : ∀ (N : ℕ) (x : ℝ), |⌊((N : ℝ) + 1) * x⌋ / ((N : ℝ) + 1) - x| ≤
      1 / ((N : ℝ) + 1) := fun N x => by
    have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have h1 := Int.floor_le (((N : ℝ) + 1) * x)
    have h2 := Int.lt_floor_add_one (((N : ℝ) + 1) * x)
    rw [show ⌊((N : ℝ) + 1) * x⌋ / ((N : ℝ) + 1) - x =
        (⌊((N : ℝ) + 1) * x⌋ - ((N : ℝ) + 1) * x) / ((N : ℝ) + 1) by
      rw [sub_div, mul_div_cancel_left₀ _ hN.ne'], abs_div, abs_of_pos hN]
    refine div_le_div_of_nonneg_right ?_ hN.le
    rw [abs_le]
    constructor <;> linarith
  have hconv : Tendsto cN atTop (𝓝 fun m => b.coeff m.1) := by
    refine tendsto_pi_nhds.mpr fun m => ?_
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have hlim : Tendsto (fun N : ℕ => 2 * (1 / ((N : ℝ) + 1))) atTop (𝓝 (2 * 0)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul 2
    rw [mul_zero] at hlim
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) hlim
    set z := b.coeff m.1
    have hz : cN N m - z = ((⌊((N : ℝ) + 1) * z.re⌋ / ((N : ℝ) + 1) - z.re : ℝ) : ℂ) +
        ((⌊((N : ℝ) + 1) * z.im⌋ / ((N : ℝ) + 1) - z.im : ℝ) : ℂ) * Complex.I := by
      conv_lhs => rw [← Complex.re_add_im z]
      simp only [cN, z]
      push_cast
      ring
    rw [hz]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, two_mul]
    exact add_le_add (hfloor N z.re) (hfloor N z.im)
  have hlim := (hg.tendsto _).comp hconv
  rw [hb]
  exact ge_of_tendsto' hlim hcN

variable (hidem : ∀ w, gen w * gen w - gen w ∈ ρs)
include hidem

theorem word_bound (s : List W) (b : FreeStarAlgebra W) :
    (φ (star (word s * b) * (word s * b))).re ≤ (φ (star b * b)).re := by
  induction s with
  | nil => rw [word_nil, one_mul]
  | cons g v ih =>
    refine le_trans ?_ ih
    rw [word_cons, mul_assoc]
    have e : ∀ y : FreeStarAlgebra W, star y * y = star (gen g * y) * (gen g * y) +
        star ((1 - gen g) * y) * ((1 - gen g) * y) - (star y * (gen g * gen g - gen g) * y +
          star y * (gen g * gen g - gen g) * y) := fun y => by
      simp only [star_mul, star_sub, star_one, star_gen]
      noncomm_ring
    have h0 := map_mul_mul φ hφ hstar (hidem g) (star (word v * b)) (word v * b)
    have h1 := (Complex.le_def.mp (nonneg φ hφ hstar ((1 - gen g) * (word v * b)))).1
    rw [e (word v * b), map_sub, map_add, map_add, h0, add_zero, sub_zero, Complex.add_re]
    rw [Complex.zero_re] at h1
    linarith

theorem bound (a : FreeStarAlgebra W) : ∃ r : ℝ, 0 ≤ r ∧ ∀ b,
    (φ (star (a * b) * (a * b))).re ≤ r * (φ (star b * b)).re := by
  induction a using induction_word with
  | zero => exact ⟨0, le_rfl, fun b => by simp⟩
  | add x y hx hy =>
    obtain ⟨r1, hr1, h1⟩ := hx
    obtain ⟨r2, hr2, h2⟩ := hy
    refine ⟨2 * (r1 + r2), by positivity, fun b => ?_⟩
    have e : star ((x + y) * b) * ((x + y) * b) + star ((x - y) * b) * ((x - y) * b) =
        star (x * b) * (x * b) + star (x * b) * (x * b) +
          (star (y * b) * (y * b) + star (y * b) * (y * b)) := by
      simp only [star_mul, star_add, star_sub]
      noncomm_ring
    have h := congrArg (fun z => (φ z).re) e
    simp only [map_add, Complex.add_re] at h
    have h3 := (Complex.le_def.mp (nonneg φ hφ hstar ((x - y) * b))).1
    rw [Complex.zero_re] at h3
    nlinarith [h1 b, h2 b, (Complex.le_def.mp (nonneg φ hφ hstar b)).1]
  | smul_word c s =>
    refine ⟨Complex.normSq c, Complex.normSq_nonneg c, fun b => ?_⟩
    rw [smul_mul_assoc, star_smul, smul_mul_smul_comm, map_smul, smul_eq_mul, Complex.star_def,
      mul_comm ((starRingEnd ℂ) c), Complex.mul_conj, Complex.re_ofReal_mul]
    exact mul_le_mul_of_nonneg_left (word_bound φ hφ hstar hidem s b) (Complex.normSq_nonneg c)

noncomputable def toBoundedState : BoundedState (FreeStarAlgebra W) where
  toLinearMap := φ
  nonneg := nonneg φ hφ hstar
  map_star := hstar
  bound := bound φ hφ hstar hidem

universe w

theorem rep_eq_zero {ρ : FreeStarAlgebra W} (hρ : ρ ∈ ρs) :
    (toBoundedState φ hφ hstar hidem).rep.{w} ρ = 0 := by
  set s := toBoundedState φ hφ hstar hidem
  ext x
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih y =>
    rw [s.rep_apply_coe, zero_apply, ← norm_eq_zero,
      UniformSpace.Completion.norm_coe, BoundedState.leftMul_apply,
      BoundedState.preGNS_norm_def, BoundedState.ofPreGNS_toPreGNS, star_mul, ← mul_assoc,
      mul_assoc (star _), ← mul_assoc]
    show √(φ (star (s.ofPreGNS y) * star ρ * ρ * s.ofPreGNS y)).re = 0
    rw [map_mul_mul φ hφ hstar hρ, Complex.zero_re, Real.sqrt_zero]

end State

end B0127
