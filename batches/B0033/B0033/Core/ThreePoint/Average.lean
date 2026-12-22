module

public import B0033.Core.ScaledMap
public import B0033.Core.ThreePoint.Exact
public import B0033.Core.ThreePoint.Lower
public import B0033.Core.Words

@[expose] public section

namespace B0033

open Matrix
open scoped MatrixOrder ComplexOrder

noncomputable section

variable {n r N : ℕ} [NeZero N]

theorem avg₂_add (f g : ZMod N → ZMod N → ℝ) :
    avg₂ (fun x y => f x y + g x y) = avg₂ f + avg₂ g := by
  simp only [avg₂, Finset.sum_add_distrib, mul_add]

theorem avg₂_sub (f g : ZMod N → ZMod N → ℝ) :
    avg₂ (fun x y => f x y - g x y) = avg₂ f - avg₂ g := by
  simp only [avg₂, Finset.sum_sub_distrib, mul_sub]

theorem avg₂_mul (c : ℝ) (f : ZMod N → ZMod N → ℝ) :
    avg₂ (fun x y => c * f x y) = c * avg₂ f := by
  simp only [avg₂, ← Finset.mul_sum]
  ring

theorem avg₂_fst (φ : ZMod N → ℝ) : avg₂ (fun x _ => φ x) = avgR φ := by
  have hN := natCast_pos_real (N := N)
  simp only [avg₂, avgR, Finset.sum_const, card_zmod, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  field_simp

theorem avg₂_snd (φ : ZMod N → ℝ) : avg₂ (fun _ y => φ y) = avgR φ := by
  have hN := natCast_pos_real (N := N)
  simp only [avg₂, avgR, Finset.sum_const, card_zmod, nsmul_eq_mul]
  field_simp

theorem avg₂_const (c : ℝ) : avg₂ (fun _ _ : ZMod N => c) = c := by
  rw [avg₂_fst, avgR_const]

theorem avg₂_le {f g : ZMod N → ZMod N → ℝ} (h : ∀ x y, f x y ≤ g x y) : avg₂ f ≤ avg₂ g := by
  simp only [avg₂]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => h x y) (by positivity)

theorem avg₂_nonneg {f : ZMod N → ZMod N → ℝ} (h : ∀ x y, 0 ≤ f x y) : 0 ≤ avg₂ f :=
  (avg₂_const 0).symm.le.trans (avg₂_le h)

theorem sum_add_left (x : ZMod N) {M : Type*} [AddCommMonoid M] (g : ZMod N → M) :
    ∑ y, g (x + y) = ∑ y, g y :=
  Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)

theorem avg₂_add_snd (φ : ZMod N → ℝ) : avg₂ (fun x y => φ (x + y)) = avgR φ := by
  rw [← avg₂_snd]
  simp only [avg₂]
  congr 1
  exact Finset.sum_congr rfl fun x _ => sum_add_left x φ

theorem avg₂_comm (f : ZMod N → ZMod N → ℝ) : avg₂ (fun x y => f y x) = avg₂ f := by
  simp only [avg₂]
  rw [Finset.sum_comm]

theorem avg₂_shear (f : ZMod N → ZMod N → ℝ) : avg₂ (fun x y => f x (x + y)) = avg₂ f := by
  simp only [avg₂]
  congr 1
  exact Finset.sum_congr rfl fun x _ => sum_add_left x (f x)

theorem avg₂_shear_swap (f : ZMod N → ZMod N → ℝ) : avg₂ (fun x y => f y (x + y)) = avg₂ f := by
  simp only [avg₂]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  exact Fintype.sum_equiv (Equiv.addRight y) _ _ (fun _ => rfl)

theorem avg₂_double (hN : Odd N) (f : ZMod N → ZMod N → ℝ) :
    avg₂ (fun x y => f (2 * x + y) y) = avg₂ f := by
  rw [← avg₂_comm f, ← avg₂_comm (fun x y => f (2 * x + y) y)]
  simp only [avg₂]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [sum_two_mul hN (fun u => f (u + y) y)]
  exact Fintype.sum_equiv (Equiv.addRight y) _ _ (fun _ => rfl)

omit [NeZero N] in
theorem ntr_sum {α : Type*} (s : Finset α) (X : α → Mat n) :
    ntr (∑ a ∈ s, X a) = ∑ a ∈ s, ntr (X a) := by
  unfold ntr
  rw [trace_sum, Complex.re_sum, Finset.sum_div]

theorem ntr_avg_mul (p q : ZMod N → Mat n) :
    ntr (avg p * avg q) = avg₂ (fun x y => ntr (p x * q y)) := by
  unfold avg avg₂
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_natCast_complex,
    ← Complex.ofReal_mul, ntr_smul_real, Finset.sum_mul, ntr_sum]
  simp only [Finset.mul_sum, ntr_sum]
  ring_nf

def triM (p : ZMod N → Mat n) (x y : ZMod N) : Mat n := (3 : ℂ)⁻¹ • (p x + p y + p (x + y))

def sig (p : ZMod N → Mat n) : ℝ :=
  avg₂ fun x y => ntr ((1 - triM p x y) * f0 (triM p x y))

omit [NeZero N] in
theorem triM_nonneg {p : ZMod N → Mat n} (hp : ∀ x, IsStarProjection (p x)) (x y : ZMod N) :
    0 ≤ triM p x y := by
  have h : (0 : ℂ) ≤ (3 : ℂ)⁻¹ := by
    rw [show (3 : ℂ)⁻¹ = ((3⁻¹ : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.zero_le_real.mpr (by norm_num)
  exact smul_nonneg_complex (add_nonneg (add_nonneg (hp x).nonneg (hp y).nonneg)
    (hp (x + y)).nonneg) h

omit [NeZero N] in
theorem triM_le_one {p : ZMod N → Mat n} (hp : ∀ x, IsStarProjection (p x)) (x y : ZMod N) :
    triM p x y ≤ 1 := by
  have h : (0 : ℂ) ≤ (3 : ℂ)⁻¹ := by
    rw [show (3 : ℂ)⁻¹ = ((3⁻¹ : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.zero_le_real.mpr (by norm_num)
  rw [← sub_nonneg]
  have e : (1 : Mat n) - triM p x y =
      (3 : ℂ)⁻¹ • ((1 - p x) + (1 - p y) + (1 - p (x + y))) := by
    unfold triM
    module
  rw [e]
  exact smul_nonneg_complex (add_nonneg (add_nonneg (hp x).one_sub_nonneg (hp y).one_sub_nonneg)
    (hp (x + y)).one_sub_nonneg) h

theorem sig_nonneg {p : ZMod N → Mat n} (hp : ∀ x, IsStarProjection (p x)) : 0 ≤ sig p := by
  unfold sig
  refine avg₂_nonneg fun x y => ?_
  unfold ntr
  exact div_nonneg (trace_re_nonneg (one_sub_mul_f0_nonneg (triM_nonneg hp x y)
    (triM_le_one hp x y))) (Nat.cast_nonneg n)

theorem avg_isHermitian {p : ZMod N → Mat n} (hp : ∀ x, (p x).IsHermitian) :
    (avg p).IsHermitian := by
  unfold avg
  rw [inv_natCast_complex]
  have hs : (∑ x, p x).IsHermitian := isSelfAdjoint_sum _ fun x _ => hp x
  exact hs.smul (Complex.conj_ofReal _)

theorem dev_isHermitian {p : ZMod N → Mat n} (hp : ∀ x, (p x).IsHermitian) :
    (dev p).IsHermitian := by
  unfold dev
  rw [half_smul_one]
  exact (avg_isHermitian hp).sub (isHermitian_one.smul (Complex.conj_ofReal _))

theorem ntr_avg_sq (hn : 0 < n) {p : ZMod N → Mat n} (hp : ∀ x, (p x).IsHermitian) :
    ntr (avg p * avg p) = hs (dev p) + ntr (dev p) + 1 / 4 := by
  have e : avg p = dev p + (((1 / 2 : ℝ) : ℂ) • (1 : Mat n)) := by
    unfold dev
    rw [half_smul_one]
    abel
  have hD := dev_isHermitian hp
  rw [e]
  have e2 : (dev p + (((1 / 2 : ℝ) : ℂ) • (1 : Mat n))) * (dev p + (((1 / 2 : ℝ) : ℂ) • 1)) =
      dev p * dev p + ((1 : ℝ) : ℂ) • dev p + (((1 / 4 : ℝ) : ℂ) • (1 : Mat n)) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one]
    push_cast
    module
  rw [e2, ntr_add, ntr_add, ntr_smul_real, ntr_smul_real, ntr_one hn, one_mul, mul_one]
  unfold hs
  rw [hD.eq]

theorem ntr_avg_eq {p : ZMod N → Mat n} (hn : 0 < n) : ntr (avg p) = ntr (dev p) + 1 / 2 := by
  unfold dev
  rw [ntr_sub, ntr_half hn]
  ring

theorem avg₂_ntr_triple_sum (p : ZMod N → Mat n) :
    avg₂ (fun x y => ntr (p x + p y + p (x + y))) = 3 * ntr (avg p) := by
  simp only [ntr_add]
  rw [avg₂_add, avg₂_add, avg₂_fst, avg₂_snd, avg₂_add_snd (fun x => ntr (p x)), ← ntr_avg]
  ring

theorem avg₂_pairP (p : ZMod N → Mat n) :
    avg₂ (fun x y => (pairP (p x) (p y) (p (x + y))).re / n) = 3 * ntr (avg p * avg p) := by
  have e : ∀ x y, (pairP (p x) (p y) (p (x + y))).re / n =
      ntr (p x * p y) + ntr (p x * p (x + y)) + ntr (p y * p (x + y)) := by
    intro x y
    unfold pairP ntr
    rw [Complex.add_re, Complex.add_re, add_div, add_div]
  simp only [e]
  rw [avg₂_add, avg₂_add, avg₂_shear (fun x z => ntr (p x * p z)),
    avg₂_shear_swap (fun y z => ntr (p y * p z)), ← ntr_avg_mul]
  ring

theorem avg_upper (hn : 0 < n) (p : ZMod N → Mat n) (hp : ∀ x, IsStarProjection (p x)) :
    avg₂ (fun x y => ntr (g0 (triM p x y))) =
      1 / 4 + 3 / 4 * ntr (dev p) + 3 / 2 * hs (dev p) - sig p := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpt : ∀ x y, ntr (g0 (triM p x y)) =
      1 / 4 * (1 - ntr (p x + p y + p (x + y)) + 2 * ((pairP (p x) (p y) (p (x + y))).re / n)) -
        ntr ((1 - triM p x y) * f0 (triM p x y)) := by
    intro x y
    rw [g0_eq_f0_sub, ntr_sub]
    congr 1
    unfold triM
    rw [f0_third]
    have h := trace_sub_one_sq (hp x).isIdempotentElem.eq (hp y).isIdempotentElem.eq
      (hp (x + y)).isIdempotentElem.eq
    rw [Fintype.card_fin] at h
    unfold ntr
    rw [trace_smul, h, smul_eq_mul]
    have e4 : (4 : ℂ)⁻¹ = ((1 / 4 : ℝ) : ℂ) := by push_cast; ring
    rw [e4, Complex.re_ofReal_mul]
    simp only [Complex.add_re, Complex.sub_re, Complex.natCast_re, Complex.mul_re,
      Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    field_simp
  simp only [hpt]
  have hH : ∀ x, (p x).IsHermitian := fun x => (hp x).isSelfAdjoint
  rw [avg₂_sub, avg₂_mul, avg₂_add, avg₂_sub, avg₂_const, avg₂_ntr_triple_sum, avg₂_mul, avg₂_pairP,
    ntr_avg_sq hn hH, ntr_avg_eq hn]
  unfold sig
  ring

theorem triple_defect (B : ScaledMap n r N) (x y : ZMod N) :
    (triple B.F x y 0 + triple B.F x y 1 - triple B.F x y 2).rank ≤ 2 * r := by
  simp only [triple, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [show B.F x + B.F y - B.F (x + y) = -(B.F (x + y) - B.F x - B.F y) by abel, rank_neg]
  exact B.defect x y

theorem sum_triple {M : Type*} [AddCommMonoid M] {N' : ℕ} (F : ZMod N' → Mat n)
    (φ : Mat n → M) (x y : ZMod N') :
    ∑ w, φ (triple F x y w) = φ (F x) + φ (F y) + φ (F (x + y)) := by
  rw [Fin.sum_univ_three]
  rfl

omit [NeZero N] in
theorem ma_triple (F : ZMod N → Mat n) (x y : ZMod N) : ma (triple F x y) = triM (pa F) x y := by
  unfold ma triM pa
  rw [sum_triple F (fun X => rnd (gA X))]

omit [NeZero N] in
theorem mb_triple (F : ZMod N → Mat n) (x y : ZMod N) : mb (triple F x y) = triM (pb F) x y := by
  unfold mb triM pb
  rw [sum_triple F (fun X => rnd (gA Xᴴ))]

omit [NeZero N] in
theorem trace_pv_triple (F : ZMod N → Mat n) (x y : ZMod N) :
    (trace (pv (triple F x y))).re =
      3 * n - ((trace (pb F x)).re + (trace (pb F y)).re + (trace (pb F (x + y))).re) := by
  unfold pv pb
  rw [trace_blockDiagonal, sum_triple F (fun X => trace (1 - rnd (gA Xᴴ)))]
  simp only [trace_sub, trace_one, Fintype.card_fin, Complex.add_re, Complex.sub_re,
    Complex.natCast_re]
  ring

theorem ScaledMap.pointwise_lower (B : ScaledMap n r N) (x y : ZMod N) :
    -1 - 2 * (r / n : ℝ) - 101 / 8 * (ntr (gK (B.F x)) + ntr (gK (B.F y)) +
        ntr (gK (B.F (x + y)))) + (ntr (pb B.F x) + ntr (pb B.F y) + ntr (pb B.F (x + y))) ≤
      ntr (g0 (triM (pa B.F) x y)) + ntr (g0 (triM (pb B.F) x y)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast B.pos
  set T := triple B.F x y with hT
  have h1 := three_point_lower T (triple_defect B x y)
  have h2 := three_point_offdiag T
  have h3 := three_point_round T
  have h4 := congrArg Complex.re (three_point_exact T)
  have hK : ∑ w, (trace (gK (T w))).re = (trace (gK (B.F x))).re + (trace (gK (B.F y))).re +
      (trace (gK (B.F (x + y)))).re := sum_triple B.F (fun X => (trace (gK X)).re) x y
  have hc := trace_pv_triple B.F x y
  rw [ma_triple, mb_triple] at h4
  rw [← hT] at hc
  simp only [Complex.add_re, Complex.sub_re, Complex.natCast_re] at h4
  rw [hK] at h2 h3
  have h3' := (abs_le.mp h3).2
  have key : -(n : ℝ) - 2 * r - 101 / 8 * ((trace (gK (B.F x))).re + (trace (gK (B.F y))).re +
      (trace (gK (B.F (x + y)))).re) + ((trace (pb B.F x)).re + (trace (pb B.F y)).re +
      (trace (pb B.F (x + y))).re) ≤
      (trace (g0 (triM (pa B.F) x y))).re + (trace (g0 (triM (pb B.F) x y))).re := by
    linarith
  have h := div_le_div_of_nonneg_right key hn'.le
  simp only [add_div, sub_div, neg_div, mul_div_assoc, div_self hn'.ne'] at h
  unfold ntr
  linarith

theorem ScaledMap.avg_lower (B : ScaledMap n r N) (hN : Odd N) :
    1 / 2 - 204 * (r / n : ℝ) + 3 * ntr (dev (pb B.F)) ≤
      avg₂ (fun x y => ntr (g0 (triM (pa B.F) x y)) + ntr (g0 (triM (pb B.F) x y))) := by
  have hle := avg₂_le fun x y => B.pointwise_lower x y
  have hK := B.avg_gK_le hN
  rw [avg₂_add, avg₂_sub, avg₂_sub, avg₂_const, avg₂_const, avg₂_mul, avg₂_add, avg₂_add,
    avg₂_fst, avg₂_snd, avg₂_add_snd (fun x => ntr (gK (B.F x))), avg₂_add, avg₂_add, avg₂_fst,
    avg₂_snd, avg₂_add_snd (fun x => ntr (pb B.F x)), ← ntr_avg (pb B.F),
    ntr_avg_eq B.pos] at hle
  linarith

omit [NeZero N] in
theorem pa_isStarProjection (F : ZMod N → Mat n) (x : ZMod N) : IsStarProjection (pa F x) :=
  rnd_isStarProjection _

omit [NeZero N] in
theorem pb_isStarProjection (F : ZMod N → Mat n) (x : ZMod N) : IsStarProjection (pb F x) :=
  rnd_isStarProjection _

theorem ScaledMap.slack (B : ScaledMap n r N) (hN : Odd N) :
    sig (pa B.F) + sig (pb B.F) ≤ 204 * (r / n : ℝ) + 3 / 4 * ntr (dev (pa B.F)) -
      9 / 4 * ntr (dev (pb B.F)) + 3 / 2 * (hs (dev (pa B.F)) + hs (dev (pb B.F))) := by
  have h := B.avg_lower hN
  rw [avg₂_add, avg_upper B.pos _ (pa_isStarProjection B.F),
    avg_upper B.pos _ (pb_isStarProjection B.F)] at h
  linarith

end

end B0033
