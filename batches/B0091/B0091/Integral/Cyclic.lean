module

public import B0091.Integral.Minor
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import B0091.Statements.Main

@[expose] public section

namespace B0091

open Matrix

section Carry

variable {m : ℕ} [NeZero m]

theorem sum_zmod_val {R : Type*} [AddCommMonoid R] (g : ℕ → R) :
    ∑ x : ZMod m, g x.val = ∑ a ∈ Finset.range m, g a :=
  Finset.sum_nbij' (fun x => x.val) (fun a => (a : ZMod m))
    (fun x _ => Finset.mem_range.2 (ZMod.val_lt x)) (fun _ _ => Finset.mem_univ _)
    (fun x _ => ZMod.natCast_zmod_val x)
    (fun _ ha => ZMod.val_cast_of_lt (Finset.mem_range.1 ha)) fun _ _ => rfl

theorem val_add_sub_val_sub_val (x y : ZMod m) :
    ((x + y).val : ℤ) - x.val - y.val = if m ≤ x.val + y.val then -(m : ℤ) else 0 := by
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  rw [ZMod.val_add]
  split_ifs with h
  · have h1 : (x.val + y.val) % m = x.val + y.val - m := by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    push_cast [Nat.cast_sub h]
    ring
  · rw [Nat.mod_eq_of_lt (by omega)]
    push_cast
    ring

theorem card_carry :
    ∑ x : ZMod m, ∑ y : ZMod m, (if m ≤ x.val + y.val then (1 : ℝ) else 0) =
      m * (m - 1) / 2 := by
  have hin : ∀ a ∈ Finset.range m,
      ∑ b ∈ Finset.range m, (if m ≤ a + b then (1 : ℝ) else 0) = a := by
    intro a ha
    have ha' := Finset.mem_range.1 ha
    rw [Finset.sum_boole]
    have hf : (Finset.range m).filter (fun b => m ≤ a + b) = Finset.Ico (m - a) m := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [hf, Nat.card_Ico, Nat.sub_sub_self ha'.le]
  have h2 : (∑ a ∈ Finset.range m, (a : ℝ)) * 2 = m * (m - 1) := by
    have := Finset.sum_range_id_mul_two m
    have hm : 1 ≤ m := NeZero.one_le
    have : ((∑ a ∈ Finset.range m, a : ℕ) : ℝ) * 2 = ((m * (m - 1) : ℕ) : ℝ) := by
      exact_mod_cast this
    push_cast [Nat.cast_sub hm] at this
    exact this
  calc ∑ x : ZMod m, ∑ y : ZMod m, (if m ≤ x.val + y.val then (1 : ℝ) else 0)
      = ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, (if m ≤ a + b then (1 : ℝ) else 0) := by
        exact (sum_zmod_val (fun a => ∑ y : ZMod m, if m ≤ a + y.val then (1 : ℝ) else 0)).trans
          (Finset.sum_congr rfl fun a _ =>
            sum_zmod_val (fun b => if m ≤ a + b then (1 : ℝ) else 0))
    _ = ∑ a ∈ Finset.range m, (a : ℝ) := Finset.sum_congr rfl hin
    _ = m * (m - 1) / 2 := by linarith

theorem sum_carry (φ : ℤ → ℝ) (h0 : φ 0 = 0) :
    ∑ x : ZMod m, ∑ y : ZMod m, φ (((x + y).val : ℤ) - x.val - y.val) =
      m * (m - 1) / 2 * φ (-(m : ℤ)) := by
  rw [← card_carry, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [val_add_sub_val_sub_val]
  split_ifs <;> simp [h0]

end Carry

section Scalar

variable {n : ℕ}

theorem rationalRank_smul_one {c : ℤ} (hc : c ≠ 0) :
    rationalRank (c • (1 : Matrix (Fin n) (Fin n) ℤ)) = n := by
  unfold rationalRank
  have e : (c • (1 : Matrix (Fin n) (Fin n) ℤ)).map (Int.cast : ℤ → ℚ) =
      (c : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
    ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.one_apply]
    split_ifs <;> simp
  rw [e, rank_of_isUnit, Fintype.card_fin]
  rw [isUnit_iff_isUnit_det, det_smul, det_one, mul_one]
  exact (pow_ne_zero _ (Int.cast_ne_zero.2 hc)).isUnit

theorem rationalRank_zero : rationalRank (0 : Matrix (Fin n) (Fin n) ℤ) = 0 := by
  unfold rationalRank
  rw [Matrix.map_zero _ Int.cast_zero, rank_zero]

theorem determinantalDivisor_zero_eq_one {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (T : Matrix α β ℤ) : determinantalDivisor 0 T = 1 := by
  have h := determinantalDivisor_dvd 0 T
    (Function.Embedding.ofIsEmpty, Function.Embedding.ofIsEmpty)
  rw [det_isEmpty] at h
  exact Int.eq_one_of_dvd_one (determinantalDivisor_nonneg 0 T) h

theorem determinantalDivisor_smul_one (k : ℕ) :
    determinantalDivisor n ((-(k : ℤ)) • (1 : Matrix (Fin n) (Fin n) ℤ)) = (k : ℤ) ^ n := by
  set M := (-(k : ℤ)) • (1 : Matrix (Fin n) (Fin n) ℤ)
  have hdvd : (k : ℤ) ^ n ∣ determinantalDivisor n M := by
    refine Finset.dvd_gcd fun e _ => ?_
    have hs : ((-(k : ℤ)) • (1 : Matrix (Fin n) (Fin n) ℤ)).submatrix e.1 e.2 =
        (-(k : ℤ)) • (1 : Matrix (Fin n) (Fin n) ℤ).submatrix e.1 e.2 := by
      ext i j
      rfl
    change _ ∣ (((-(k : ℤ)) • (1 : Matrix (Fin n) (Fin n) ℤ)).submatrix e.1 e.2).det
    rw [hs, det_smul, Fintype.card_fin, neg_pow]
    exact Dvd.intro_left ((-1) ^ n * ((1 : Matrix (Fin n) (Fin n) ℤ).submatrix e.1 e.2).det)
      (by ring)
  have h1 : determinantalDivisor n M ∣ (-(k : ℤ)) ^ n := by
    have := determinantalDivisor_dvd n M (Function.Embedding.refl _, Function.Embedding.refl _)
    change _ ∣ M.det at this
    rwa [det_smul, det_one, mul_one, Fintype.card_fin] at this
  have h2 : determinantalDivisor n M ∣ (k : ℤ) ^ n := by
    rw [neg_pow] at h1
    have h3 := dvd_mul_of_dvd_right h1 ((-1 : ℤ) ^ n)
    rwa [← mul_assoc, ← mul_pow, show (-1 : ℤ) * -1 = 1 by norm_num, one_pow, one_mul] at h3
  exact Int.dvd_antisymm (determinantalDivisor_nonneg _ _) (by positivity) h2 hdvd

end Scalar
section Cyclic

variable {m n : ℕ} [NeZero m]

omit [NeZero m] in
theorem smul_one_sub (x y : ZMod m) :
    ((x + y).val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) - (x.val : ℤ) • 1 - (y.val : ℤ) • 1 =
      (((x + y).val : ℤ) - x.val - y.val) • 1 := by
  rw [sub_smul, sub_smul]

theorem map_intCast_smul_one {R : Type*} [Ring R] (c : ℤ) :
    (c • (1 : Matrix (Fin n) (Fin n) ℤ)).map (Int.cast : ℤ → R) =
      (c : R) • (1 : Matrix (Fin n) (Fin n) R) := by
  ext i j
  rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.one_apply]
  split_ifs <;> simp

theorem cyclic_rank :
    (∑ x : ZMod m, ∑ y : ZMod m, ((((x + y).val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) -
        (x.val : ℤ) • 1 - (y.val : ℤ) • 1).map (Int.cast : ℤ → ℚ)).rank : ℝ) / (m : ℝ) ^ 2 =
      (m - 1) / (2 * m) * n := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have h := sum_carry (m := m) (fun c => (rationalRank (c • (1 : Matrix (Fin n) (Fin n) ℤ)) : ℝ))
    (by simp [rationalRank_zero])
  simp only [← smul_one_sub] at h
  change (∑ x : ZMod m, ∑ y : ZMod m, (rationalRank (((x + y).val : ℤ) •
    (1 : Matrix (Fin n) (Fin n) ℤ) - (x.val : ℤ) • 1 - (y.val : ℤ) • 1) : ℝ)) / (m : ℝ) ^ 2 = _
  rw [h, rationalRank_smul_one (neg_ne_zero.2 (by exact_mod_cast NeZero.ne m))]
  field_simp

theorem cyclic_determinantalDivisor :
    (∑ x : ZMod m, ∑ y : ZMod m, Real.log (determinantalDivisor (rationalRank
        (((x + y).val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) - (x.val : ℤ) • 1 - (y.val : ℤ) • 1))
        (((x + y).val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) - (x.val : ℤ) • 1 -
          (y.val : ℤ) • 1) : ℝ)) / (m : ℝ) ^ 2 = (m - 1) / (2 * m) * n * Real.log m := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have h := sum_carry (m := m) (fun c => Real.log (determinantalDivisor
    (rationalRank (c • (1 : Matrix (Fin n) (Fin n) ℤ))) (c • (1 : Matrix (Fin n) (Fin n) ℤ)) : ℝ))
    (by simp [rationalRank_zero, determinantalDivisor_zero_eq_one])
  simp only [← smul_one_sub] at h
  rw [h, rationalRank_smul_one (neg_ne_zero.2 (by exact_mod_cast NeZero.ne m)),
    determinantalDivisor_smul_one]
  push_cast
  rw [Real.log_pow]
  field_simp

theorem cyclic_height :
    (∑ x : ZMod m, Real.log (1 + (((x.val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)).map
        (Int.cast : ℤ → ℝ))ᵀ * ((x.val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)).map
          (Int.cast : ℤ → ℝ)).det / 2) / m ≤ n * Real.log m := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have hterm : ∀ x : ZMod m, Real.log (1 + (((x.val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)).map
      (Int.cast : ℤ → ℝ))ᵀ * ((x.val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)).map
        (Int.cast : ℤ → ℝ)).det / 2 ≤ n * Real.log m := by
    intro x
    have hx : (x.val : ℝ) + 1 ≤ m := by exact_mod_cast ZMod.val_lt x
    have hx0 : (0 : ℝ) ≤ x.val := Nat.cast_nonneg _
    have e : 1 + (((x.val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)).map (Int.cast : ℤ → ℝ))ᵀ *
        ((x.val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)).map (Int.cast : ℤ → ℝ) =
        (1 + (x.val : ℝ) * x.val) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      rw [map_intCast_smul_one, transpose_smul, transpose_one, smul_mul_smul_comm,
        Matrix.mul_one, add_smul, one_smul]
      simp only [Int.cast_natCast]
    rw [e, det_smul, det_one, mul_one, Fintype.card_fin, Real.log_pow]
    have hl : Real.log (1 + (x.val : ℝ) * x.val) ≤ 2 * Real.log m :=
      calc Real.log (1 + (x.val : ℝ) * x.val) ≤ Real.log ((m : ℝ) ^ 2) :=
            Real.log_le_log (by positivity) (by nlinarith)
        _ = 2 * Real.log m := by rw [Real.log_pow]; norm_num
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    nlinarith
  rw [div_le_iff₀ hmpos]
  calc ∑ x : ZMod m, _ ≤ ∑ _x : ZMod m, (n : ℝ) * Real.log m :=
        Finset.sum_le_sum fun x _ => hterm x
    _ = n * Real.log m * m := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        ring

theorem imageCard_eq_one_of_dvd {q : ℕ} (T : Matrix (Fin n) (Fin n) ℤ)
    (hT : ∀ i j, (q : ℤ) ∣ T i j) : imageCard q T = 1 := by
  have h0 : T.map (Int.cast : ℤ → ZMod q) = 0 := by
    ext i j
    simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using hT i j
  unfold imageCard
  rw [h0, Matrix.mulVecLin_zero, LinearMap.range_zero]
  exact Nat.card_unique

theorem imageCard_unit_smul_one {p k a : ℕ} (hp : p.Prime) (ha : ¬ p ∣ a) :
    imageCard (p ^ k) ((a : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) = (p ^ k) ^ n := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hcop : Nat.Coprime a (p ^ k) :=
    Nat.Coprime.pow_right k (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 ha))
  set u := ZMod.unitOfCoprime a hcop
  have htop : LinearMap.range (((a : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)).map
      (Int.cast : ℤ → ZMod (p ^ k))).mulVecLin = ⊤ := by
    rw [LinearMap.range_eq_top, map_intCast_smul_one]
    intro w
    refine ⟨((u⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) • w, ?_⟩
    rw [Matrix.mulVecLin_apply, smul_mulVec, Matrix.one_mulVec, smul_smul]
    have : ((a : ℤ) : ZMod (p ^ k)) = (u : ZMod (p ^ k)) := by
      rw [ZMod.coe_unitOfCoprime, Int.cast_natCast]
    rw [this, Units.mul_inv, one_smul]
  unfold imageCard
  rw [htop, Nat.card_congr (LinearEquiv.ofTop
      (⊤ : Submodule (ZMod (p ^ k)) (Fin n → ZMod (p ^ k))) rfl).toEquiv,
    Nat.card_fun, Nat.card_zmod, Nat.card_fin]

theorem dvd_val_iff {p : ℕ} (hpm : p ∣ m) (x : ZMod m) :
    p ∣ x.val ↔ ZMod.castHom hpm (ZMod p) x = 0 := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]

theorem two_mul_card_not_dvd {p : ℕ} (hp : p.Prime) (hpm : p ∣ m) :
    m ≤ 2 * (Finset.univ.filter fun x : ZMod m => ¬ p ∣ x.val).card := by
  have : Fact p.Prime := ⟨hp⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod m)))
    (fun x : ZMod m => p ∣ x.val)
  rw [Finset.card_univ, ZMod.card] at hsplit
  have hle : (Finset.univ.filter fun x : ZMod m => p ∣ x.val).card ≤
      (Finset.univ.filter fun x : ZMod m => ¬ p ∣ x.val).card := by
    refine Finset.card_le_card_of_injOn (fun x => x + 1) (fun x hx => ?_)
      (fun x _ y _ h => add_right_cancel h)
    have hx' : p ∣ x.val := by simpa using hx
    have hy : ¬ p ∣ (x + 1).val := by
      rw [dvd_val_iff hpm] at hx' ⊢
      rw [map_add, map_one, hx', zero_add]
      exact one_ne_zero
    simpa using hy
  omega

theorem cyclic_sum_lower :
    (n : ℝ) * Real.log m / 240018 ≤
      ∑ p ∈ m.primeFactors, max 0 ((∑ x : ZMod m, Real.log (imageCard (p ^ m.factorization p)
        ((x.val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)))) / (120009 * m) -
        (∑ x : ZMod m, ∑ y : ZMod m, Real.log (imageCard (p ^ m.factorization p)
          (((x + y).val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) - (x.val : ℤ) • 1 -
            (y.val : ℤ) • 1))) / (m : ℝ) ^ 2) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have hlogm : Real.log m = ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * Real.log p := by
    rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  rw [hlogm, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_le_sum fun p hp => ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpm := Nat.dvd_of_mem_primeFactors hp
  set k := m.factorization p
  have hqm : p ^ k ∣ m := Nat.ordProj_dvd m p
  have hlp : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  have hD : ∀ x y : ZMod m, Real.log (imageCard (p ^ k)
      (((x + y).val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) - (x.val : ℤ) • 1 -
        (y.val : ℤ) • 1)) = 0 := by
    intro x y
    rw [smul_one_sub, imageCard_eq_one_of_dvd, Nat.cast_one, Real.log_one]
    intro i j
    rw [Matrix.smul_apply, smul_eq_mul]
    apply Dvd.dvd.mul_right
    rw [val_add_sub_val_sub_val]
    split_ifs
    · exact dvd_neg.2 (Int.natCast_dvd_natCast.2 hqm)
    · exact dvd_zero _
  have hF : (m : ℝ) / 2 * (n * (k * Real.log p)) ≤
      ∑ x : ZMod m,
        Real.log (imageCard (p ^ k) ((x.val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ))) := by
    have hU := two_mul_card_not_dvd hpp hpm
    have hnn : (0 : ℝ) ≤ n * (k * Real.log p) :=
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hlp)
    have hU' : (m : ℝ) / 2 ≤ (Finset.univ.filter fun x : ZMod m => ¬ p ∣ x.val).card := by
      have : (m : ℝ) ≤ 2 * (Finset.univ.filter fun x : ZMod m => ¬ p ∣ x.val).card := by
        exact_mod_cast hU
      linarith
    calc (m : ℝ) / 2 * (n * (k * Real.log p))
        ≤ (Finset.univ.filter fun x : ZMod m => ¬ p ∣ x.val).card * (n * (k * Real.log p)) :=
          mul_le_mul_of_nonneg_right hU' hnn
      _ = ∑ x ∈ Finset.univ.filter fun x : ZMod m => ¬ p ∣ x.val,
            Real.log (imageCard (p ^ k) ((x.val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ))) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [Finset.mem_filter] at hx
          rw [imageCard_unit_smul_one hpp hx.2]
          push_cast
          rw [← pow_mul, Real.log_pow]
          push_cast
          ring
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun x _ _ => Real.log_natCast_nonneg _
  refine le_max_of_le_right ?_
  rw [show (∑ x : ZMod m, ∑ y : ZMod m, Real.log (imageCard (p ^ k)
      (((x + y).val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) - (x.val : ℤ) • 1 -
        (y.val : ℤ) • 1))) = 0 from Finset.sum_eq_zero fun x _ =>
          Finset.sum_eq_zero fun y _ => hD x y, zero_div, sub_zero,
    le_div_iff₀ (mul_pos (by norm_num) hmpos)]
  nlinarith

theorem integral_near_additive_cyclic : Statements.IntegralNearAdditiveCyclic := by
  intro m n _ F D N d h
  exact ⟨cyclic_sum_lower, cyclic_determinantalDivisor, cyclic_height, cyclic_rank⟩

theorem integral_near_additive_no_rank_bound :
    ¬ ∃ C : ℝ, ∀ (m n : ℕ) [NeZero m], 2 ≤ m → 1 ≤ n →
      ∀ (F : ZMod m → Matrix (Fin n) (Fin n) ℤ) (S : Finset ℕ) (k : ℕ → ℕ),
        (∀ p ∈ S, p.Prime) →
      let D : ZMod m → ZMod m → Matrix (Fin n) (Fin n) ℤ := fun x y => F (x + y) - F x - F y
      let N : ℕ → Matrix (Fin n) (Fin n) ℤ → ℝ := fun q T =>
        Real.log (Nat.card (LinearMap.range (T.map (Int.cast : ℤ → ZMod q)).mulVecLin))
      ∑ p ∈ S, max 0 ((∑ x, N (p ^ k p) (F x)) / (120009 * m) -
          (∑ x, ∑ y, N (p ^ k p) (D x y)) / (m : ℝ) ^ 2) ≤
        C * ((∑ x, ∑ y, ((D x y).map (Int.cast : ℤ → ℚ)).rank : ℝ) / (m : ℝ) ^ 2) := by
  rintro ⟨C, hC⟩
  obtain ⟨j, hj⟩ := exists_nat_gt (240018 * |C| / Real.log 2)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm : 2 ≤ 2 ^ (j + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have : NeZero (2 ^ (j + 1)) := ⟨by positivity⟩
  have h := hC (2 ^ (j + 1)) 1 hm le_rfl
    (fun x => (x.val : ℤ) • (1 : Matrix (Fin 1) (Fin 1) ℤ))
    (2 ^ (j + 1)).primeFactors (2 ^ (j + 1)).factorization
    fun p hp => Nat.prime_of_mem_primeFactors hp
  dsimp only at h
  have h1 := cyclic_sum_lower (m := 2 ^ (j + 1)) (n := 1)
  have h4 := cyclic_rank (m := 2 ^ (j + 1)) (n := 1)
  have key := h1.trans (h.trans_eq (congrArg (fun t => C * t) h4))
  set M : ℝ := ((2 ^ (j + 1) : ℕ) : ℝ) with hMdef
  have hM : (2 : ℝ) ≤ M := by
    rw [hMdef]
    exact_mod_cast hm
  have hlog : Real.log M = (j + 1 : ℕ) * Real.log 2 := by
    rw [hMdef]
    push_cast
    rw [Real.log_pow]
    push_cast
    ring
  have ht0 : 0 ≤ (M - 1) / (2 * M) := div_nonneg (by linarith) (by linarith)
  have ht1 : (M - 1) / (2 * M) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hCt : C * ((M - 1) / (2 * M) * ((1 : ℕ) : ℝ)) ≤ |C| := by
    rw [Nat.cast_one, mul_one]
    calc C * ((M - 1) / (2 * M)) ≤ |C| * ((M - 1) / (2 * M)) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) ht0
      _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left ht1 (abs_nonneg C)
      _ = |C| := mul_one _
  have hk := key.trans hCt
  rw [hlog, Nat.cast_one, one_mul] at hk
  rw [div_lt_iff₀ hl2] at hj
  push_cast at hk
  nlinarith

end Cyclic

end B0091
