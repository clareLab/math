module

public import B0092.Rigidity.Lattice
public import B0092.Rigidity.Character

@[expose] public section

namespace B0092

open Finset NumberField Real

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem abs_le_distToNearestInt {s : ℝ} (hs : |s| ≤ 1 / 2) : |s| ≤ distToNearestInt s := by
  unfold distToNearestInt
  by_cases hm : round s = 0
  · rw [hm, Int.cast_zero, sub_zero]
  · have h1 : (1 : ℝ) ≤ |(round s : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hm
    have h2 := abs_sub_abs_le_abs_sub (round s : ℝ) s
    rw [abs_sub_comm (round s : ℝ) s] at h2
    linarith

theorem re_sq_le_norm_sq (z : ℂ) : z.re ^ 2 ≤ ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  nlinarith [sq_nonneg z.im]

theorem im_sq_le_norm_sq (z : ℂ) : z.im ^ 2 ≤ ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  nlinarith [sq_nonneg z.re]

theorem latticeCoord_zero (l : Module.Free.ChooseBasisIndex ℤ (𝓞 K)) :
    latticeCoord l (0 : (K →+* ℂ) → ℂ) = 0 := by
  simp [latticeCoord]

theorem latticeCoord_cube (l : Module.Free.ChooseBasisIndex ℤ (𝓞 K))
    (u : Fin n → (K →+* ℂ) → ℂ) (x : Fin n → Bool) :
    latticeCoord l (∑ j, if x j then u j else 0) =
      ∑ j, if x j then latticeCoord l (u j) else 0 := by
  rw [latticeCoord_sum]
  refine sum_congr rfl fun j _ => ?_
  split_ifs
  · rfl
  · exact latticeCoord_zero l

omit [NumberField K] in
theorem re_sum_ite (c : Fin n → ℂ) (x : Fin n → Bool) :
    (∑ j, if x j then c j else 0).re = cubeSum (fun j => (c j).re) x := by
  rw [Complex.re_sum]
  unfold cubeSum
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

omit [NumberField K] in
theorem im_sum_ite (c : Fin n → ℂ) (x : Fin n → Bool) :
    (∑ j, if x j then c j else 0).im = cubeSum (fun j => (c j).im) x := by
  rw [Complex.im_sum]
  unfold cubeSum
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

omit [NumberField K] in
theorem cubeSum_smul (t : ℝ) (θ : Fin n → ℝ) (x : Fin n → Bool) :
    cubeSum (fun j => t * θ j) x = t * cubeSum θ x := by
  unfold cubeSum
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem sum_coord_sq_le {C η : ℝ}
    (hC : ∀ (l : Module.Free.ChooseBasisIndex ℤ (𝓞 K)) (z : (K →+* ℂ) → ℂ),
      ‖latticeCoord l z‖ ^ 2 ≤ C ^ 2 * meanSqNorm z)
    (u : Fin n → (K →+* ℂ) → ℂ) (y : (K →+* ℂ) → ℂ) (lam : (Fin n → Bool) → 𝓞 K)
    (hη : 2 * π ^ 2 * (C ^ 2 * η) ≤ 1 / 2)
    (hrow : (∑ x : Fin n → Bool, meanSqNorm ((∑ j, if x j then u j else 0) - y -
      canonicalEmbedding K (lam x : K))) / 2 ^ n ≤ η)
    (l : Module.Free.ChooseBasisIndex ℤ (𝓞 K)) :
    ∑ j, (distToNearestInt (latticeCoord l (u j)).re ^ 2 + (latticeCoord l (u j)).im ^ 2) ≤
      4 * π ^ 2 * (C ^ 2 * η) := by
  classical
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  set ξ : (Fin n → Bool) → (K →+* ℂ) → ℂ :=
    fun x => (∑ j, if x j then u j else 0) - y - canonicalEmbedding K (lam x : K) with hξ
  change (∑ x, meanSqNorm (ξ x)) / 2 ^ n ≤ η at hrow
  have hη0 : 0 ≤ η :=
    le_trans (div_nonneg (sum_nonneg fun x _ => meanSqNorm_nonneg _) h2n.le) hrow
  set c : Fin n → ℂ := fun j => latticeCoord l (u j) with hc
  set b := latticeCoord l y
  choose k hk using fun x => exists_int_latticeCoord (lam x) l
  have hcoord : ∀ x, latticeCoord l (ξ x) = (∑ j, if x j then c j else 0) - b - k x := by
    intro x
    rw [hξ, latticeCoord_sub, latticeCoord_sub, latticeCoord_cube, hk x]
  have havg : ∀ g : (Fin n → Bool) → ℝ, (∀ x, g x ≤ C ^ 2 * meanSqNorm (ξ x)) →
      (∑ x, g x) / 2 ^ n ≤ C ^ 2 * η := by
    intro g hg
    calc (∑ x, g x) / 2 ^ n ≤ (∑ x, C ^ 2 * meanSqNorm (ξ x)) / 2 ^ n :=
          (div_le_div_iff_of_pos_right h2n).mpr (sum_le_sum fun x _ => hg x)
      _ = C ^ 2 * ((∑ x, meanSqNorm (ξ x)) / 2 ^ n) := by rw [← mul_sum, mul_div_assoc]
      _ ≤ C ^ 2 * η := mul_le_mul_of_nonneg_left hrow (sq_nonneg C)
  have hre : ∑ j, distToNearestInt (c j).re ^ 2 ≤ 2 * π ^ 2 * (C ^ 2 * η) := by
    refine sum_distToNearestInt_sq_le (fun j => (c j).re) b.re k hη (havg _ fun x => ?_)
    have e : cubeSum (fun j => (c j).re) x - b.re - k x = (latticeCoord l (ξ x)).re := by
      rw [hcoord x, Complex.sub_re, Complex.sub_re, re_sum_ite, Complex.intCast_re]
    rw [e]
    exact (re_sq_le_norm_sq _).trans (hC l (ξ x))
  have him : ∑ j, (c j).im ^ 2 ≤ 2 * π ^ 2 * (C ^ 2 * η) := by
    set M := ∑ j, |(c j).im| with hM
    have hM0 : 0 ≤ M := sum_nonneg fun _ _ => abs_nonneg _
    set t : ℝ := 1 / (1 + 2 * M) with ht
    have htpos : 0 < t := by positivity
    have ht1 : t ≤ 1 := by
      rw [ht, div_le_one (by positivity)]
      linarith
    have htj : ∀ j, |t * (c j).im| ≤ 1 / 2 := by
      intro j
      have hj : |(c j).im| ≤ M :=
        single_le_sum (f := fun j => |(c j).im|) (fun _ _ => abs_nonneg _) (mem_univ j)
      rw [abs_mul, abs_of_pos htpos, ht, div_mul_eq_mul_div, one_mul,
        div_le_iff₀ (by positivity)]
      linarith
    have ht2 : t ^ 2 ≤ 1 := by nlinarith
    have hCη : 0 ≤ C ^ 2 * η := mul_nonneg (sq_nonneg C) hη0
    have hη' : 2 * π ^ 2 * (t ^ 2 * (C ^ 2 * η)) ≤ 1 / 2 := by
      have : t ^ 2 * (C ^ 2 * η) ≤ C ^ 2 * η := by nlinarith
      nlinarith [pi_pos]
    have h := sum_distToNearestInt_sq_le (fun j => t * (c j).im) (t * b.im) (fun _ => 0) hη' ?_
    · have h2 : ∀ j, (t * (c j).im) ^ 2 ≤ distToNearestInt (t * (c j).im) ^ 2 := fun j => by
        rw [← sq_abs (t * (c j).im)]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_distToNearestInt (htj j)) 2
      have h3 := (sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin n))) => h2 j).trans h
      have e : ∑ j, (t * (c j).im) ^ 2 = t ^ 2 * ∑ j, (c j).im ^ 2 := by
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by ring
      rw [e] at h3
      have ht2pos : 0 < t ^ 2 := by positivity
      have h4 : t ^ 2 * ∑ j, (c j).im ^ 2 ≤ t ^ 2 * (2 * π ^ 2 * (C ^ 2 * η)) := by linarith
      exact le_of_mul_le_mul_left h4 ht2pos
    · have hg : ∀ x, (cubeSum (fun j => t * (c j).im) x - t * b.im - ((0 : ℤ) : ℝ)) ^ 2 ≤
          t ^ 2 * (C ^ 2 * meanSqNorm (ξ x)) := by
        intro x
        have e : cubeSum (fun j => t * (c j).im) x - t * b.im - ((0 : ℤ) : ℝ) =
            t * (latticeCoord l (ξ x)).im := by
          rw [hcoord x, Complex.sub_im, Complex.sub_im, im_sum_ite, Complex.intCast_im,
            cubeSum_smul, Int.cast_zero]
          ring
        rw [e, mul_pow]
        exact mul_le_mul_of_nonneg_left ((im_sq_le_norm_sq _).trans (hC l (ξ x)))
          (sq_nonneg t)
      calc (∑ x, (cubeSum (fun j => t * (c j).im) x - t * b.im - ((0 : ℤ) : ℝ)) ^ 2) / 2 ^ n ≤
          (∑ x, t ^ 2 * (C ^ 2 * meanSqNorm (ξ x))) / 2 ^ n :=
            (div_le_div_iff_of_pos_right h2n).mpr (sum_le_sum fun x _ => hg x)
        _ = t ^ 2 * (C ^ 2 * ((∑ x, meanSqNorm (ξ x)) / 2 ^ n)) := by
            rw [← mul_sum, ← mul_sum]
            ring
        _ ≤ t ^ 2 * (C ^ 2 * η) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrow (sq_nonneg C))
              (sq_nonneg t)
  rw [sum_add_distrib]
  linarith

end B0092
