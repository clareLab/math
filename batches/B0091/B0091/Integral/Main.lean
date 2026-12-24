module

public import B0033.Group
public import B0091.Integral.Image
public import B0091.Integral.Height
public import B0091.Statements.Main

@[expose] public section

namespace B0091

open Matrix

universe u v w

variable {m : Type v} {n : Type w} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

omit [DecidableEq m] [DecidableEq n] in
theorem log_imageCard_le {p : ℕ} (hp : p.Prime) (k : ℕ) (T : Matrix m n ℤ) :
    Real.log (imageCard (p ^ k) T) ≤ k * rationalRank T * Real.log p := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h := imageCard_le (p ^ k) T
  have hlp : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  rcases Nat.eq_zero_or_pos (imageCard (p ^ k) T) with h0 | h0
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact mul_nonneg (by positivity) hlp
  · calc Real.log (imageCard (p ^ k) T) ≤ Real.log (((p ^ k) ^ rationalRank T : ℕ) : ℝ) :=
          Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast h)
      _ = k * rationalRank T * Real.log p := by
          push_cast
          rw [← pow_mul, Real.log_pow]
          push_cast
          ring

omit [DecidableEq m] in
theorem sub_log_imageCard_le {p : ℕ} (hp : p.Prime) (k : ℕ) (T : Matrix m n ℤ) :
    k * rationalRank T * Real.log p - Real.log (imageCard (p ^ k) T) ≤
      (determinantalDivisor (rationalRank T) T).natAbs.factorization p * Real.log p := by
  obtain ⟨e, he, hnd⟩ := exists_minor_not_dvd T hp
  have h := pow_le_imageCard_mul hp k T e.1 e.2 he _ hnd
  set a := (determinantalDivisor (rationalRank T) T).natAbs.factorization p
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hN : 0 < imageCard (p ^ k) T := by
    rcases Nat.eq_zero_or_pos (imageCard (p ^ k) T) with h0 | h0
    · rw [h0, zero_mul] at h
      have := pow_pos hp.pos (k * rationalRank T)
      omega
    · exact h0
  have hlog : Real.log ((p ^ (k * rationalRank T) : ℕ) : ℝ) ≤
      Real.log ((imageCard (p ^ k) T * p ^ a : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast pow_pos hp.pos _) (by exact_mod_cast h)
  push_cast at hlog
  have hN' : (imageCard (p ^ k) T : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [Real.log_pow, Real.log_mul hN' (pow_ne_zero _ hp0.ne'), Real.log_pow] at hlog
  push_cast at hlog
  linarith

theorem sum_factorization_mul_log_le (d : ℕ) (S : Finset ℕ) :
    ∑ p ∈ S, (d.factorization p : ℝ) * Real.log p ≤ Real.log d := by
  classical
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum]
  have hnn : ∀ p, 0 ≤ (d.factorization p : ℝ) * Real.log p :=
    fun p => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)
  calc ∑ p ∈ S, (d.factorization p : ℝ) * Real.log p
      ≤ ∑ p ∈ S ∪ d.factorization.support, (d.factorization p : ℝ) * Real.log p :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun p _ _ => hnn p
    _ = ∑ p ∈ d.factorization.support, (d.factorization p : ℝ) * Real.log p := by
        refine (Finset.sum_subset Finset.subset_union_right fun p _ hp => ?_).symm
        rw [Finsupp.notMem_support_iff.1 hp, Nat.cast_zero, zero_mul]

omit [DecidableEq m] [DecidableEq n] in
theorem log_determinantalDivisor_eq (T : Matrix m n ℤ) :
    Real.log (determinantalDivisor (rationalRank T) T : ℝ) =
      Real.log ((determinantalDivisor (rationalRank T) T).natAbs : ℝ) := by
  rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg]
  exact_mod_cast determinantalDivisor_nonneg _ T

omit [DecidableEq m] in
theorem sum_le_log_determinantalDivisor {G : Type u} [Group G] [Fintype G]
    (F : G → Matrix m n ℤ) (S : Finset ℕ) (k : ℕ → ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∑ p ∈ S, max 0 ((∑ x, Real.log (imageCard (p ^ k p) (F x))) /
        (120009 * (Fintype.card G : ℝ)) -
      (∑ x, ∑ y, Real.log (imageCard (p ^ k p) (F (x * y) - F x - F y))) /
        (Fintype.card G : ℝ) ^ 2) ≤
    (∑ x, ∑ y, Real.log (determinantalDivisor (rationalRank (F (x * y) - F x - F y))
        (F (x * y) - F x - F y) : ℝ)) / (Fintype.card G : ℝ) ^ 2 := by
  set g : ℝ := (Fintype.card G : ℝ) with hgdef
  have hg : 0 < g := by
    have : 0 < Fintype.card G := Fintype.card_pos
    rw [hgdef]
    exact_mod_cast this
  set D : G → G → Matrix m n ℤ := fun x y => F (x * y) - F x - F y
  have hrank : (g * ∑ x, (rationalRank (F x) : ℝ)) ≤
      120009 * ∑ x, ∑ y, (rationalRank (D x y) : ℝ) := by
    have h := B0033.near_additive_finite_groups.{u, 0, w, v} G ℚ (n → ℚ) (m → ℚ)
      (fun x => ((F x).map (Int.cast : ℤ → ℚ)).mulVecLin)
    have e : ∀ x y, ((F (x * y)).map (Int.cast : ℤ → ℚ)).mulVecLin -
        ((F x).map (Int.cast : ℤ → ℚ)).mulVecLin - ((F y).map (Int.cast : ℤ → ℚ)).mulVecLin =
        ((D x y).map (Int.cast : ℤ → ℚ)).mulVecLin := by
      intro x y
      apply LinearMap.ext
      intro v
      funext i
      simp [D, Matrix.mulVec, dotProduct, Finset.sum_sub_distrib, sub_mul]
    have hD : ∀ x y, Module.finrank ℚ (LinearMap.range (((F (x * y)).map
        (Int.cast : ℤ → ℚ)).mulVecLin - ((F x).map (Int.cast : ℤ → ℚ)).mulVecLin -
          ((F y).map (Int.cast : ℤ → ℚ)).mulVecLin)) = rationalRank (D x y) := by
      intro x y
      rw [e x y]
      rfl
    have h' : Fintype.card G * ∑ x, rationalRank (F x) ≤
        120009 * ∑ x, ∑ y, rationalRank (D x y) := by
      refine h.trans_eq ?_
      congr 1
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hD x y
    rw [hgdef]
    exact_mod_cast h'
  let δ : ℕ → Matrix m n ℤ → ℝ := fun p T =>
    k p * rationalRank T * Real.log p - Real.log (imageCard (p ^ k p) T)
  have hbr : ∀ p ∈ S, max 0 ((∑ x, Real.log (imageCard (p ^ k p) (F x))) / (120009 * g) -
      (∑ x, ∑ y, Real.log (imageCard (p ^ k p) (D x y))) / g ^ 2) ≤
      (∑ x, ∑ y, δ p (D x y)) / g ^ 2 := by
    intro p hp
    have hpp := hS p hp
    have hlp : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    have hδ : ∀ T, 0 ≤ δ p T := fun T => by
      have := log_imageCard_le hpp (k p) T
      simp only [δ]
      linarith
    refine max_le (div_nonneg (Finset.sum_nonneg fun x _ =>
      Finset.sum_nonneg fun y _ => hδ _) (pow_pos hg 2).le) ?_
    have hF : ∑ x, Real.log (imageCard (p ^ k p) (F x)) ≤
        k p * Real.log p * ∑ x, (rationalRank (F x) : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ => by
        have := log_imageCard_le hpp (k p) (F x)
        linarith
    have hkl : 0 ≤ (k p : ℝ) * Real.log p := mul_nonneg (Nat.cast_nonneg _) hlp
    have hsum : ∑ x, ∑ y, δ p (D x y) = k p * Real.log p *
        (∑ x, ∑ y, (rationalRank (D x y) : ℝ)) -
          ∑ x, ∑ y, Real.log (imageCard (p ^ k p) (D x y)) := by
      simp only [δ, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [hsum, sub_div]
    have h1 : (∑ x, Real.log (imageCard (p ^ k p) (F x))) / (120009 * g) ≤
        k p * Real.log p * (∑ x, ∑ y, (rationalRank (D x y) : ℝ)) / g ^ 2 := by
      rw [div_le_div_iff₀ (mul_pos (by norm_num) hg) (pow_pos hg 2)]
      have h3 := mul_le_mul_of_nonneg_left hrank hkl
      have h2 := mul_le_mul_of_nonneg_right hF (sq_nonneg g)
      nlinarith [mul_le_mul_of_nonneg_right h3 hg.le]
    linarith
  calc _ ≤ ∑ p ∈ S, (∑ x, ∑ y, δ p (D x y)) / g ^ 2 := Finset.sum_le_sum hbr
    _ = (∑ x, ∑ y, ∑ p ∈ S, δ p (D x y)) / g ^ 2 := by
        simp only [div_eq_mul_inv, ← Finset.sum_mul]
        congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ ≤ _ := by
        refine div_le_div_of_nonneg_right ?_ (pow_pos hg 2).le
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        rw [log_determinantalDivisor_eq]
        refine le_trans (Finset.sum_le_sum fun p hp => sub_log_imageCard_le (hS p hp) (k p) _) ?_
        exact sum_factorization_mul_log_le _ S

omit [DecidableEq m] in
theorem le_factorization_mul_log {G : Type u} [Group G] [Fintype G] (F : G → Matrix m n ℤ)
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    max 0 ((∑ x, Real.log (imageCard (p ^ k) (F x))) / (120009 * (Fintype.card G : ℝ)) -
      (∑ x, ∑ y, Real.log (imageCard (p ^ k) (F (x * y) - F x - F y))) /
        (Fintype.card G : ℝ) ^ 2) ≤
    (∑ x, ∑ y, ((determinantalDivisor (rationalRank (F (x * y) - F x - F y))
        (F (x * y) - F x - F y)).natAbs.factorization p : ℝ)) * Real.log p /
      (Fintype.card G : ℝ) ^ 2 := by
  set g : ℝ := (Fintype.card G : ℝ) with hgdef
  have hg : 0 < g := by
    have : 0 < Fintype.card G := Fintype.card_pos
    rw [hgdef]
    exact_mod_cast this
  set D : G → G → Matrix m n ℤ := fun x y => F (x * y) - F x - F y
  have hrank : (g * ∑ x, (rationalRank (F x) : ℝ)) ≤
      120009 * ∑ x, ∑ y, (rationalRank (D x y) : ℝ) := by
    have h := B0033.near_additive_finite_groups.{u, 0, w, v} G ℚ (n → ℚ) (m → ℚ)
      (fun x => ((F x).map (Int.cast : ℤ → ℚ)).mulVecLin)
    have e : ∀ x y, ((F (x * y)).map (Int.cast : ℤ → ℚ)).mulVecLin -
        ((F x).map (Int.cast : ℤ → ℚ)).mulVecLin - ((F y).map (Int.cast : ℤ → ℚ)).mulVecLin =
        ((D x y).map (Int.cast : ℤ → ℚ)).mulVecLin := by
      intro x y
      apply LinearMap.ext
      intro v
      funext i
      simp [D, Matrix.mulVec, dotProduct, Finset.sum_sub_distrib, sub_mul]
    have hD : ∀ x y, Module.finrank ℚ (LinearMap.range (((F (x * y)).map
        (Int.cast : ℤ → ℚ)).mulVecLin - ((F x).map (Int.cast : ℤ → ℚ)).mulVecLin -
          ((F y).map (Int.cast : ℤ → ℚ)).mulVecLin)) = rationalRank (D x y) := by
      intro x y
      rw [e x y]
      rfl
    have h' : Fintype.card G * ∑ x, rationalRank (F x) ≤
        120009 * ∑ x, ∑ y, rationalRank (D x y) := by
      refine h.trans_eq ?_
      congr 1
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hD x y
    rw [hgdef]
    exact_mod_cast h'
  let δ : Matrix m n ℤ → ℝ := fun T =>
    k * rationalRank T * Real.log p - Real.log (imageCard (p ^ k) T)
  have hlp : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  have hδ : ∀ T, 0 ≤ δ T := fun T => by
    have := log_imageCard_le hp k T
    simp only [δ]
    linarith
  have hbr : max 0 ((∑ x, Real.log (imageCard (p ^ k) (F x))) / (120009 * g) -
      (∑ x, ∑ y, Real.log (imageCard (p ^ k) (D x y))) / g ^ 2) ≤
      (∑ x, ∑ y, δ (D x y)) / g ^ 2 := by
    refine max_le (div_nonneg (Finset.sum_nonneg fun x _ =>
      Finset.sum_nonneg fun y _ => hδ _) (pow_pos hg 2).le) ?_
    have hF : ∑ x, Real.log (imageCard (p ^ k) (F x)) ≤
        k * Real.log p * ∑ x, (rationalRank (F x) : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ => by
        have := log_imageCard_le hp k (F x)
        linarith
    have hkl : 0 ≤ (k : ℝ) * Real.log p := mul_nonneg (Nat.cast_nonneg _) hlp
    have hsum : ∑ x, ∑ y, δ (D x y) = k * Real.log p *
        (∑ x, ∑ y, (rationalRank (D x y) : ℝ)) -
          ∑ x, ∑ y, Real.log (imageCard (p ^ k) (D x y)) := by
      simp only [δ, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [hsum, sub_div]
    have h1 : (∑ x, Real.log (imageCard (p ^ k) (F x))) / (120009 * g) ≤
        k * Real.log p * (∑ x, ∑ y, (rationalRank (D x y) : ℝ)) / g ^ 2 := by
      rw [div_le_div_iff₀ (mul_pos (by norm_num) hg) (pow_pos hg 2)]
      have h3 := mul_le_mul_of_nonneg_left hrank hkl
      have h2 := mul_le_mul_of_nonneg_right hF (sq_nonneg g)
      nlinarith [mul_le_mul_of_nonneg_right h3 hg.le]
    linarith
  refine hbr.trans (div_le_div_of_nonneg_right ?_ (pow_pos hg 2).le)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun y _ => sub_log_imageCard_le hp k _

theorem log_determinantalDivisor_le_height {G : Type u} [Group G] [Fintype G]
    (F : G → Matrix m n ℤ) :
    (∑ x, ∑ y, Real.log (determinantalDivisor (rationalRank (F (x * y) - F x - F y))
        (F (x * y) - F x - F y) : ℝ)) / (Fintype.card G : ℝ) ^ 2 ≤
      9 * (∑ x, Real.log (1 + ((F x).map (Int.cast : ℤ → ℝ))ᵀ *
        (F x).map (Int.cast : ℤ → ℝ)).det / 2) / (Fintype.card G : ℝ) := by
  have hg : (0 : ℝ) < Fintype.card G := by
    have : 0 < Fintype.card G := Fintype.card_pos
    exact_mod_cast this
  set h : Matrix m n ℤ → ℝ := fun T =>
    Real.log (1 + (T.map (Int.cast : ℤ → ℝ))ᵀ * T.map (Int.cast : ℤ → ℝ)).det / 2 with hh
  have hshift : ∀ x, ∑ y, h (F (x * y)) = ∑ z, h (F z) := fun x =>
    Fintype.sum_equiv (Equiv.mulLeft x) _ _ fun _ => rfl
  have hle : ∑ x, ∑ y, Real.log (determinantalDivisor (rationalRank (F (x * y) - F x - F y))
      (F (x * y) - F x - F y) : ℝ) ≤ ∑ x, ∑ y, (3 * h (F (x * y)) + 3 * h (F x) + 3 * h (F y)) :=
    Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
      (log_determinantalDivisor_le _).trans (height_sub_sub_le _ _ _)
  have heq : ∑ x, ∑ y, (3 * h (F (x * y)) + 3 * h (F x) + 3 * h (F y)) =
      9 * (Fintype.card G : ℝ) * ∑ z, h (F z) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hshift, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    ring
  rw [div_le_div_iff₀ (by positivity) hg]
  calc _ ≤ (9 * (Fintype.card G : ℝ) * ∑ z, h (F z)) * Fintype.card G :=
        mul_le_mul_of_nonneg_right (hle.trans heq.le) hg.le
    _ = _ := by
        simp only [hh]
        ring

theorem integral_near_additive_finite_groups :
    Statements.IntegralNearAdditiveFiniteGroups.{u, v, w} := by
  intro G _ _ m n _ _ _ _ F S k hS D N d h g B
  exact ⟨fun p hp => le_factorization_mul_log F (hS p hp) (k p),
    log_determinantalDivisor_le_height F⟩

end B0091
