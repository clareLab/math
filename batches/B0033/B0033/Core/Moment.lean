module

public import B0033.Core.ThreePoint.Average

@[expose] public section

namespace B0033

open Matrix
open scoped MatrixOrder ComplexOrder

noncomputable section

variable {n N : ℕ} [NeZero N]

def reflOf (p : ZMod N → Mat n) (x : ZMod N) : Mat n := p x + p x - 1

omit [NeZero N] in
theorem pointwise_eps (hn : 0 < n) {a b c : Mat n} (ha : IsStarProjection a)
    (hb : IsStarProjection b) (hc : IsStarProjection c) :
    3 * hs ((a + a - 1) * (b + b - 1) - (c + c - 1)) =
      96 * ntr ((1 - (3 : ℂ)⁻¹ • (a + b + c)) * f0 ((3 : ℂ)⁻¹ • (a + b + c))) - 12 +
        12 * ntr (a + b + c) - 8 * ((pairP a b c).re / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hX := trace_refl_dist ha.isIdempotentElem.eq hb.isIdempotentElem.eq
    hc.isIdempotentElem.eq ha.isSelfAdjoint hb.isSelfAdjoint hc.isSelfAdjoint
  have hW := trace_cubic ha.isIdempotentElem.eq hb.isIdempotentElem.eq hc.isIdempotentElem.eq
  rw [one_sub_mul_f0_third]
  unfold hs ntr
  rw [hX, trace_smul, hW, Fintype.card_fin, smul_eq_mul]
  have e12 : (12 : ℂ)⁻¹ = ((1 / 12 : ℝ) : ℂ) := by push_cast; ring
  rw [e12, Complex.re_ofReal_mul]
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, mul_zero]
  field_simp
  ring

theorem eps_refl (hn : 0 < n) (p : ZMod N → Mat n) (hp : ∀ x, IsStarProjection (p x)) :
    avg₂ (fun x y => hs (reflOf p x * reflOf p y - reflOf p (x + y))) =
      4 * ntr (dev p) - 8 * hs (dev p) + 32 * sig p := by
  have hpt : ∀ x y, hs (reflOf p x * reflOf p y - reflOf p (x + y)) =
      32 * ntr ((1 - triM p x y) * f0 (triM p x y)) - 4 + 4 * ntr (p x + p y + p (x + y)) -
        8 / 3 * ((pairP (p x) (p y) (p (x + y))).re / n) := by
    intro x y
    have h := pointwise_eps hn (hp x) (hp y) (hp (x + y))
    unfold reflOf triM
    linarith
  simp only [hpt]
  have hH : ∀ x, (p x).IsHermitian := fun x => (hp x).isSelfAdjoint
  rw [avg₂_sub, avg₂_add, avg₂_sub, avg₂_mul, avg₂_const, avg₂_mul, avg₂_ntr_triple_sum, avg₂_mul,
    avg₂_pairP, ntr_avg_sq hn hH, ntr_avg_eq hn]
  unfold sig
  ring

omit [NeZero N] in
theorem hs_unitary_mul {U Z : Mat n} (hU : Uᴴ * U = 1) : hs (U * Z) = hs Z := by
  unfold hs
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul]

theorem avg₂_hs_sub_le (R : ZMod N → Mat n) (hR : ∀ x, (R x)ᴴ = R x) (hR2 : ∀ x, R x * R x = 1) :
    avg₂ (fun x y => hs (R (2 * x + y) - R y)) ≤
      4 * avg₂ (fun x y => hs (R x * R y - R (x + y))) := by
  have hpt : ∀ x y, hs (R (2 * x + y) - R y) ≤
      2 * hs (R x * R (x + y) - R (x + (x + y))) + 2 * hs (R x * R y - R (x + y)) := by
    intro x y
    have e : R (2 * x + y) - R y =
        -(R x * R (x + y) - R (x + (x + y))) + R x * (R (x + y) - R x * R y) := by
      rw [show x + (x + y) = 2 * x + y by ring, Matrix.mul_sub, ← Matrix.mul_assoc, hR2,
        Matrix.one_mul]
      abel
    rw [e]
    have h1 := hs_add_le (-(R x * R (x + y) - R (x + (x + y)))) (R x * (R (x + y) - R x * R y))
    rw [hs_neg, hs_unitary_mul (U := R x) (by rw [hR, hR2])] at h1
    have h2 : hs (R (x + y) - R x * R y) = hs (R x * R y - R (x + y)) := by
      rw [← hs_neg, neg_sub]
    linarith
  have h := avg₂_le hpt
  rw [avg₂_add, avg₂_mul, avg₂_mul, avg₂_shear (fun x z => hs (R x * R z - R (x + z)))] at h
  linarith

theorem avg₂_hs_sub_eq (hN : Odd N) (hn : 0 < n) (R : ZMod N → Mat n) (hR : ∀ x, (R x)ᴴ = R x)
    (hR2 : ∀ x, R x * R x = 1) :
    avg₂ (fun x y => hs (R (2 * x + y) - R y)) = 2 - 2 * hs (avg R) := by
  rw [avg₂_double hN (fun u v => hs (R u - R v))]
  have hpt : ∀ u v, hs (R u - R v) = 2 - ntr (R u * R v) - ntr (R v * R u) := by
    intro u v
    unfold hs
    rw [conjTranspose_sub, hR, hR]
    have e : (R u - R v) * (R u - R v) = R u * R u - R u * R v - R v * R u + R v * R v := by
      noncomm_ring
    rw [e, hR2, hR2, ntr_add, ntr_sub, ntr_sub, ntr_one hn]
    ring
  simp only [hpt]
  rw [avg₂_sub, avg₂_sub, avg₂_const, avg₂_comm (fun u v => ntr (R u * R v)), ← ntr_avg_mul]
  have hA : (avg R).IsHermitian := avg_isHermitian hR
  unfold hs
  rw [hA.eq]
  ring

theorem avg_reflOf (p : ZMod N → Mat n) : avg (reflOf p) = (2 : ℂ) • dev p := by
  have e : reflOf p = fun x => (p x + p x) - (1 : Mat n) := rfl
  rw [e, avg_sub, avg_add, avg_const]
  unfold dev
  module

theorem two_add_hs_dev_le (hN : Odd N) (hn : 0 < n) (p : ZMod N → Mat n)
    (hp : ∀ x, IsStarProjection (p x)) :
    2 + 24 * hs (dev p) ≤ 16 * ntr (dev p) + 128 * sig p := by
  have hR : ∀ x, (reflOf p x)ᴴ = reflOf p x := fun x => refl_conjTranspose (hp x).isSelfAdjoint
  have hR2 : ∀ x, reflOf p x * reflOf p x = 1 := fun x => refl_sq (hp x).isIdempotentElem.eq
  have h4 := avg₂_hs_sub_le (reflOf p) hR hR2
  have h5 := avg₂_hs_sub_eq hN hn (reflOf p) hR hR2
  have h3 := eps_refl hn p hp
  have hhs : hs (avg (reflOf p)) = 4 * hs (dev p) := by
    rw [avg_reflOf, show (2 : ℂ) = ((2 : ℝ) : ℂ) by push_cast; rfl, hs_smul_real]
    norm_num
  rw [h5, h3, hhs] at h4
  linarith

end

end B0033
