module

public import B0192.SkewLaurent.ConstantTerm
public import B0192.Hughes.UnitClosure

@[expose] public section

noncomputable section

namespace B0192.SkewLaurentSeries

variable {D : Type*} [DivisionRing D]

def oneAddX : SkewLaurentSeries D 1 := 1 + single 1 1

theorem oneAddX_constant : (oneAddX (D := D)).HasConstantTerm 1 := by
  have h : (single 1 1 : SkewLaurentSeries D 1).HasConstantTerm 0 :=
    ⟨fun i hi => by rw [coeff_single, ite_eq_right (by omega)],
      by rw [coeff_single, ite_eq_right (by decide)]⟩
  simpa [oneAddX] using (HasConstantTerm.one.add h)

theorem oneAddX_ne_zero : (oneAddX (D := D)) ≠ 0 := by
  intro h
  have he := (oneAddX_constant (D := D)).2
  rw [h, coeff_zero] at he
  exact zero_ne_one he

theorem coeff_oneAddX_pow (n : ℕ) :
    (oneAddX (D := D) ^ n).coeff n = 1 ∧
      ∀ k : ℤ, (n : ℤ) < k → (oneAddX (D := D) ^ n).coeff k = 0 := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero]
    exact ⟨by rw [coeff_one, ite_eq_left rfl],
      fun k hk => by rw [coeff_one, ite_eq_right hk.ne']⟩
  | succ n ih =>
    have h (k : ℤ) : (oneAddX (D := D) ^ (n + 1)).coeff k =
        (oneAddX (D := D) ^ n).coeff k + (oneAddX (D := D) ^ n).coeff (k - 1) := by
      rw [pow_succ', oneAddX, add_mul, one_mul, coeff_add, coeff_single_mul, one_mul, one_zpow]
      rfl
    constructor
    · rw [h, Nat.cast_succ, ih.2 _ (by omega), add_sub_cancel_right, ih.1, zero_add]
    · intro k hk
      rw [h, ih.2 _ (by omega), ih.2 _ (by omega), add_zero]

def oneAddXHom : Multiplicative ℤ →* SkewLaurentSeries D 1 where
  toFun n := oneAddX ^ n.toAdd
  map_one' := by rw [toAdd_one, zpow_zero]
  map_mul' m n := by rw [toAdd_mul, zpow_add₀ oneAddX_ne_zero]

theorem commute_oneAddXHom (e : D) (n : ℤ) :
    C (1 : RingAut D) (((1 : RingAut D) ^ n) e) * oneAddXHom (.ofAdd n) =
      oneAddXHom (.ofAdd n) * C 1 e := by
  have h : Commute (C 1 e) oneAddX := by
    refine (Commute.one_right _).add_right ?_
    have he := C_mul_zpowHom (σ := 1) e 1
    rw [zpowHom_apply, one_zpow] at he
    exact he
  rw [one_zpow]
  exact h.zpow_right₀ n

end B0192.SkewLaurentSeries

namespace B0192.SkewLaurentPolynomial

variable {D : Type*} [DivisionRing D]

def translate : SkewLaurentPolynomial D 1 →+* SkewLaurentSeries D 1 :=
  lift (SkewLaurentSeries.C 1) SkewLaurentSeries.oneAddXHom
    SkewLaurentSeries.commute_oneAddXHom

theorem translate_single (e : D) (n : ℤ) :
    translate (single e n) = SkewLaurentSeries.C 1 e * SkewLaurentSeries.oneAddX ^ n := by
  rw [translate, lift_single]
  rfl

theorem translate_injective : Function.Injective (translate (D := D)) := by
  classical
  refine (injective_iff_map_eq_zero _).mpr fun p hp => ?_
  by_contra hn
  obtain ⟨s, hs⟩ := eq_sum_single p
  let t := s.filter (fun j => p.coeff j ≠ 0)
  have he : p = ∑ n ∈ t, single (p.coeff n) n := by
    refine hs.trans (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro n h h'
    have hz : p.coeff n = 0 := not_not.mp fun hne => h' (Finset.mem_filter.mpr ⟨h, hne⟩)
    rw [hz]
    exact ext fun k => by rw [coeff_single, coeff_zero, ite_self]
  have ht : t.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h => hn (by simpa [h] using he)
  let a := t.min' ht
  let b := t.max' ht
  have hb : b ∈ t := t.max'_mem ht
  have hu (j : ℤ) (hj : j ∈ t) : (SkewLaurentSeries.oneAddX (D := D) ^ (j - a)) =
      SkewLaurentSeries.oneAddX ^ (j - a).toNat := by
    have h : a ≤ j := t.min'_le j hj
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  have hc (j : ℤ) (hj : j ∈ t) :
      (translate (single (p.coeff j) j) * SkewLaurentSeries.oneAddX ^ (-a)).coeff (b - a) =
        p.coeff j * (SkewLaurentSeries.oneAddX (D := D) ^ (j - a).toNat).coeff (b - a) := by
    rw [translate_single, mul_assoc, ← zpow_add₀ SkewLaurentSeries.oneAddX_ne_zero,
      ← sub_eq_add_neg, hu j hj, SkewLaurentSeries.C_apply, SkewLaurentSeries.coeff_single_mul,
      sub_zero, zpow_zero]
    rfl
  have hz : (translate p * SkewLaurentSeries.oneAddX ^ (-a)).coeff (b - a) = 0 := by
    rw [hp, zero_mul, SkewLaurentSeries.coeff_zero]
  rw [he, map_sum, Finset.sum_mul, SkewLaurentSeries.coeff_sum,
    Finset.sum_eq_single_of_mem b hb (fun j hj hne => by
      have h₁ : a ≤ j := t.min'_le j hj
      have h₂ : j ≤ b := t.le_max' j hj
      rw [hc j hj, (SkewLaurentSeries.coeff_oneAddX_pow _).2 _ (by omega), mul_zero]),
    hc b hb] at hz
  have htop := (SkewLaurentSeries.coeff_oneAddX_pow (D := D) (b - a).toNat).1
  rw [Int.toNat_of_nonneg (sub_nonneg.mpr (t.min'_le b hb))] at htop
  rw [htop, mul_one] at hz
  exact (Finset.mem_filter.mp hb).2 hz

end B0192.SkewLaurentPolynomial
