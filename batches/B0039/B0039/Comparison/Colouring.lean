module

public import B0039.Comparison.DemandBound
public import B0039.Comparison.PairLaws
public import B0039.Info.EntropyMix

@[expose] public section

namespace B0039

open Real

noncomputable section

section Tools

theorem qq_eq_two_pow (k : ℕ) : qq k = (2 : ℝ) ^ k := by
  unfold qq
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow, Nat.cast_ofNat]

theorem var_le_sq {A : Type*} [Fintype A] (μ : A → ℝ) (hμ : ∑ a, μ a = 1) (g : A → ℝ) :
    ∑ a, μ a * (g a - ∑ b, μ b * g b) ^ 2 ≤ ∑ a, μ a * g a ^ 2 := by
  have e : ∀ mm : ℝ, ∑ a, μ a * (g a - mm) ^ 2 =
      ∑ a, μ a * g a ^ 2 - 2 * mm * ∑ a, μ a * g a + mm ^ 2 * ∑ a, μ a := by
    intro mm
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [e, hμ]
  nlinarith [sq_nonneg (∑ b, μ b * g b)]

theorem exists_le_avg {α : Type*} [Fintype α] [Nonempty α] (w F : α → ℝ) (hw : ∀ a, 0 < w a)
    (hw1 : ∑ a, w a = 1) {B : ℝ} (hB : ∑ a, w a * F a ≤ B) : ∃ a, F a ≤ B := by
  by_contra hcon
  push Not at hcon
  have h : ∑ a, w a * B < ∑ a, w a * F a :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ =>
      mul_lt_mul_of_pos_left (hcon a) (hw a)
  rw [← Finset.sum_mul, hw1, one_mul] at h
  linarith

theorem colour_fail {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ) {c : ι → ℝ}
    (hc0 : ∀ i, 0 ≤ c i) {E : ℝ} (hE : 0 ≤ E) (hcE : ∀ i, c i ≤ E)
    (hcs : 1 / 2 ≤ ∑ i, c i) (hcs1 : ∑ i, c i ≤ 1) (z : LampVal k) :
    ∑ κ : ι → LampVal k, (∏ _i : ι, 1 / qq k) *
      (if ∑ i, c i * (if κ i = z then 1 else 0) < 1 / (4 * qq k) then 1 else 0) ≤
        16 * qq k * E := by
  have hq := qq_pos k
  have hμ0 : ∀ _a : LampVal k, (0 : ℝ) ≤ 1 / qq k := fun _ => by positivity
  have hμ1 : ∑ _a : LampVal k, 1 / qq k = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_one_div_cancel hq.ne'
  have ht : 0 < 1 / (4 * qq k) := by positivity
  have cheb := chebyshev_gen (ι := ι) (A := LampVal k) (fun _ => 1 / qq k) hμ0 hμ1
    (fun i a => c i * (if a = z then 1 else 0)) ht
  have hmean : ∀ i, ∑ a : LampVal k, 1 / qq k * (c i * (if a = z then 1 else 0)) =
      c i / qq k := by
    intro i
    rw [Finset.sum_eq_single z]
    · simp only [ite_true]
      ring
    · intro b _ hb
      simp [hb]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hvar : ∀ i, ∑ a : LampVal k, 1 / qq k * (c i * (if a = z then 1 else 0) -
      ∑ b : LampVal k, 1 / qq k * (c i * (if b = z then 1 else 0))) ^ 2 ≤ 1 / qq k * c i ^ 2 := by
    intro i
    refine (var_le_sq (fun _ => 1 / qq k) hμ1
      (fun a => c i * (if a = z then 1 else 0))).trans (le_of_eq ?_)
    rw [Finset.sum_eq_single z]
    · simp
    · intro b _ hb
      simp [hb]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hsumc2 : ∑ i, 1 / qq k * c i ^ 2 ≤ 1 / qq k * E := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∑ i, c i ^ 2 ≤ ∑ i, E * c i := Finset.sum_le_sum fun i _ => by
          have h1 := hcE i
          have h2 := hc0 i
          nlinarith
      _ = E * ∑ i, c i := by rw [Finset.mul_sum]
      _ ≤ E * 1 := mul_le_mul_of_nonneg_left hcs1 hE
      _ = E := mul_one E
  have hR : (∑ i, ∑ a : LampVal k, 1 / qq k * (c i * (if a = z then 1 else 0) -
      ∑ b : LampVal k, 1 / qq k * (c i * (if b = z then 1 else 0))) ^ 2) /
        (1 / (4 * qq k)) ^ 2 ≤ 16 * qq k * E := by
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hvar i
    have h2 : (1 / (4 * qq k)) ^ 2 = 1 / (16 * qq k ^ 2) := by
      field_simp
      ring
    rw [h2, div_le_iff₀ (by positivity)]
    have h3 : 16 * qq k * E * (1 / (16 * qq k ^ 2)) = 1 / qq k * E := by
      field_simp
    linarith
  have hcq : 1 / (2 * qq k) ≤ (∑ i, c i) / qq k := by
    rw [div_le_div_iff₀ (by positivity) hq]
    nlinarith
  have h2t : 1 / (2 * qq k) = 2 * (1 / (4 * qq k)) := by
    field_simp
    ring
  have hLHS : ∀ κ : ι → LampVal k, (∏ _i : ι, 1 / qq k) *
      (if ∑ i, c i * (if κ i = z then 1 else 0) < 1 / (4 * qq k) then 1 else 0) ≤
      (∏ _i : ι, 1 / qq k) * (if 1 / (4 * qq k) ≤ |∑ i, (c i * (if κ i = z then 1 else 0) -
        ∑ a : LampVal k, 1 / qq k * (c i * (if a = z then 1 else 0)))| then 1 else 0) := by
    intro κ
    refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ => by positivity)
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      apply h2
      rw [Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ => hmean i, ← Finset.sum_div,
        abs_of_neg (by linarith)]
      linarith
    · norm_num
    · exact le_rfl
  calc ∑ κ : ι → LampVal k, (∏ _i : ι, 1 / qq k) *
        (if ∑ i, c i * (if κ i = z then 1 else 0) < 1 / (4 * qq k) then 1 else 0)
      ≤ ∑ κ : ι → LampVal k, (∏ _i : ι, 1 / qq k) *
          (if 1 / (4 * qq k) ≤ |∑ i, (c i * (if κ i = z then 1 else 0) -
            ∑ a : LampVal k, 1 / qq k * (c i * (if a = z then 1 else 0)))| then 1 else 0) :=
        Finset.sum_le_sum fun κ _ => hLHS κ
    _ ≤ _ := cheb
    _ ≤ 16 * qq k * E := hR

theorem fail_small {k : ℕ} {s : ℝ} (hk : (k : ℝ) ≤ s / 4) (hs : 24 ≤ s) :
    16 * qq k ^ 2 * (2 : ℝ) ^ (-(3 * s / 4)) ≤ 1 / 4 := by
  have e1 : qq k ^ 2 = (2 : ℝ) ^ ((2 * k : ℕ) : ℝ) := by
    rw [qq_eq_two_pow, Real.rpow_natCast, ← pow_mul, mul_comm]
  have e2 : (2 : ℝ) ^ ((2 * k : ℕ) : ℝ) * (2 : ℝ) ^ (-(3 * s / 4)) =
      (2 : ℝ) ^ (((2 * k : ℕ) : ℝ) + -(3 * s / 4)) := (Real.rpow_add two_pos _ _).symm
  have h3 : ((2 * k : ℕ) : ℝ) + -(3 * s / 4) ≤ -6 := by
    push_cast
    linarith
  have h4 : (2 : ℝ) ^ (((2 * k : ℕ) : ℝ) + -(3 * s / 4)) ≤ (2 : ℝ) ^ (-6 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) h3
  have h5 : (2 : ℝ) ^ (-6 : ℝ) = 1 / 64 := by
    rw [Real.rpow_neg two_pos.le, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [e1, mul_assoc, e2]
  linarith

end Tools

section Colour

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

def xiD (D : Matrix Ω Ω ℝ) (a : Ω × Ω) : ℝ := -Real.logb 2 (D a.1 a.2)

def pairLaw (ν : Ω → ℝ) (D : Matrix Ω Ω ℝ) (a : Ω × Ω) : ℝ := ν a.1 * D a.1 a.2

def varXi (ν : Ω → ℝ) (D : Matrix Ω Ω ℝ) : ℝ :=
  ∑ a, pairLaw ν D a * (xiD D a - kEnt ν D) ^ 2

def badMass (D : Matrix Ω Ω ℝ) {r : ℕ} (θ : ℝ) (u : Fin r → Ω) : ℝ :=
  ∑ u' : Fin r → Ω, (∏ i, D (u i) (u' i)) *
    (if ∑ i, xiD D (u i, u' i) < θ then 1 else 0)

def smallW (D : Matrix Ω Ω ℝ) {r : ℕ} (E : ℝ) (u u' : Fin r → Ω) : ℝ :=
  (∏ i, D (u i) (u' i)) * (if (∏ i, D (u i) (u' i)) ≤ E then 1 else 0)

omit [DecidableEq Ω] in
theorem isLaw_pairLaw {ν : Ω → ℝ} (hν : IsLaw ν) {D : Matrix Ω Ω ℝ} (hD : IsStoch D) :
    IsLaw (pairLaw ν D) := by
  refine ⟨fun a => mul_nonneg (hν.1 _) (hD.1 _ _), ?_⟩
  unfold pairLaw
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, hD.2, mul_one]
  exact hν.2

omit [DecidableEq Ω] in
theorem mean_xiD (ν : Ω → ℝ) (D : Matrix Ω Ω ℝ) :
    ∑ a, pairLaw ν D a * xiD D a = kEnt ν D := by
  unfold pairLaw xiD kEnt entropy
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Real.negMulLog, Real.logb]
  ring

omit [DecidableEq Ω] in
theorem badMass_nonneg {D : Matrix Ω Ω ℝ} (hD : IsStoch D) {r : ℕ} (θ : ℝ) (u : Fin r → Ω) :
    0 ≤ badMass D θ u :=
  Finset.sum_nonneg fun u' _ => mul_nonneg (Finset.prod_nonneg fun i _ => hD.1 _ _)
    (by split_ifs <;> norm_num)

omit [DecidableEq Ω] in
theorem bad_mass_le {ν : Ω → ℝ} (hν : IsLaw ν) {D : Matrix Ω Ω ℝ} (hD : IsStoch D)
    (hh : 0 < kEnt ν D) {r : ℕ} (hr : 0 < r) :
    ∑ u : Fin r → Ω, resLaw ν u * badMass D (3 * ((r : ℝ) * kEnt ν D) / 4) u ≤
      16 * varXi ν D / (r * kEnt ν D ^ 2) := by
  have hμ := isLaw_pairLaw hν hD
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hrh : 0 < (r : ℝ) * kEnt ν D := mul_pos hr' hh
  have ht : 0 < (r : ℝ) * kEnt ν D / 4 := by linarith
  have cheb : ∑ v : Fin r → Ω × Ω, (∏ i, pairLaw ν D (v i)) *
      (if (r : ℝ) * kEnt ν D / 4 ≤ |∑ i, (xiD D (v i) - kEnt ν D)| then 1 else 0) ≤
        (∑ _i : Fin r, ∑ a, pairLaw ν D a * (xiD D a - kEnt ν D) ^ 2) /
          ((r : ℝ) * kEnt ν D / 4) ^ 2 := by
    have h := chebyshev_gen (ι := Fin r) (A := Ω × Ω) (pairLaw ν D) hμ.1 hμ.2
      (fun _ => xiD D) ht
    simp only [mean_xiD] at h
    exact h
  have e1 : ∑ u : Fin r → Ω, resLaw ν u * badMass D (3 * ((r : ℝ) * kEnt ν D) / 4) u =
      ∑ v : Fin r → Ω × Ω, (∏ i, pairLaw ν D (v i)) *
        (if ∑ i, xiD D (v i) < 3 * ((r : ℝ) * kEnt ν D) / 4 then 1 else 0) := by
    unfold badMass
    calc ∑ u : Fin r → Ω, resLaw ν u * ∑ u' : Fin r → Ω, (∏ i, D (u i) (u' i)) *
          (if ∑ i, xiD D (u i, u' i) < 3 * ((r : ℝ) * kEnt ν D) / 4 then 1 else 0)
        = ∑ q : (Fin r → Ω) × (Fin r → Ω), resLaw ν q.1 * ((∏ i, D (q.1 i) (q.2 i)) *
            (if ∑ i, xiD D (q.1 i, q.2 i) < 3 * ((r : ℝ) * kEnt ν D) / 4 then 1 else 0)) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum]
      _ = ∑ v : Fin r → Ω × Ω, resLaw ν (fun i => (v i).1) * ((∏ i, D (v i).1 (v i).2) *
            (if ∑ i, xiD D ((v i).1, (v i).2) < 3 * ((r : ℝ) * kEnt ν D) / 4
              then 1 else 0)) :=
          (Equiv.sum_comp (Equiv.arrowProdEquivProdArrow (Fin r) (fun _ => Ω) (fun _ => Ω))
            _).symm
      _ = ∑ v : Fin r → Ω × Ω, (∏ i, pairLaw ν D (v i)) *
            (if ∑ i, xiD D (v i) < 3 * ((r : ℝ) * kEnt ν D) / 4 then 1 else 0) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          have h1 : ∏ i, ν (v i).1 * D (v i).1 (v i).2 =
              resLaw ν (fun i => (v i).1) * ∏ i, D (v i).1 (v i).2 :=
            resLaw_D_split ν D (fun i => (v i).1) (fun i => (v i).2)
          rw [← mul_assoc, ← h1]
          rfl
  have hpt : ∀ v : Fin r → Ω × Ω, (∏ i, pairLaw ν D (v i)) *
      (if ∑ i, xiD D (v i) < 3 * ((r : ℝ) * kEnt ν D) / 4 then 1 else 0) ≤
      (∏ i, pairLaw ν D (v i)) *
        (if (r : ℝ) * kEnt ν D / 4 ≤ |∑ i, (xiD D (v i) - kEnt ν D)| then 1 else 0) := by
    intro v
    refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ => hμ.1 _)
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      apply h2
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, abs_of_neg (by linarith)]
      linarith
    · norm_num
    · exact le_rfl
  rw [e1]
  calc _ ≤ ∑ v : Fin r → Ω × Ω, (∏ i, pairLaw ν D (v i)) *
        (if (r : ℝ) * kEnt ν D / 4 ≤ |∑ i, (xiD D (v i) - kEnt ν D)| then 1 else 0) :=
        Finset.sum_le_sum fun v _ => hpt v
    _ ≤ _ := cheb
    _ = 16 * varXi ν D / (r * kEnt ν D ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        unfold varXi
        field_simp
        ring

omit [DecidableEq Ω] in
theorem small_mass {D : Matrix Ω Ω ℝ} (hD : IsStoch D) {r : ℕ} (u : Fin r → Ω) (θ : ℝ)
    (hbad : badMass D θ u ≤ 1 / 2) :
    1 / 2 ≤ ∑ u' : Fin r → Ω, smallW D ((2 : ℝ) ^ (-θ)) u u' := by
  have hsum : ∑ u' : Fin r → Ω, ∏ i, D (u i) (u' i) = 1 :=
    sum_prod_one (fun i => D (u i)) (fun i => hD.2 (u i))
  have hpt : ∀ u' : Fin r → Ω, (∏ i, D (u i) (u' i)) - (∏ i, D (u i) (u' i)) *
      (if ∑ i, xiD D (u i, u' i) < θ then 1 else 0) ≤ smallW D ((2 : ℝ) ^ (-θ)) u u' := by
    intro u'
    unfold smallW
    have hp0 : 0 ≤ ∏ i, D (u i) (u' i) := Finset.prod_nonneg fun i _ => hD.1 _ _
    by_cases hb : ∑ i, xiD D (u i, u' i) < θ
    · rw [ite_eq_left hb, mul_one, sub_self]
      exact mul_nonneg hp0 (by split_ifs <;> norm_num)
    · rw [ite_eq_right hb, mul_zero, sub_zero]
      rcases hp0.eq_or_lt with h0 | h0
      · rw [← h0, zero_mul]
      · have hall : ∀ i ∈ Finset.univ, D (u i) (u' i) ≠ 0 := by
          intro i _ hi
          have : ∏ i, D (u i) (u' i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
          linarith
        have hlog : Real.logb 2 (∏ i, D (u i) (u' i)) = -∑ i, xiD D (u i, u' i) := by
          rw [Real.logb_prod _ _ hall]
          unfold xiD
          rw [Finset.sum_neg_distrib, neg_neg]
        have hle : Real.logb 2 (∏ i, D (u i) (u' i)) ≤ -θ := by
          rw [hlog]
          push Not at hb
          linarith
        have hsmall : (∏ i, D (u i) (u' i)) ≤ (2 : ℝ) ^ (-θ) := by
          calc (∏ i, D (u i) (u' i)) = (2 : ℝ) ^ (Real.logb 2 (∏ i, D (u i) (u' i))) :=
                (Real.rpow_logb two_pos (by norm_num) h0).symm
            _ ≤ (2 : ℝ) ^ (-θ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
        rw [ite_eq_left hsmall, mul_one]
  have h1 := Finset.sum_le_sum fun u' (_ : u' ∈ Finset.univ) => hpt u'
  rw [Finset.sum_sub_distrib, hsum] at h1
  unfold badMass at hbad
  linarith

omit [DecidableEq Ω] in
theorem smallW_nonneg {D : Matrix Ω Ω ℝ} (hD : IsStoch D) {r : ℕ} (E : ℝ) (u u' : Fin r → Ω) :
    0 ≤ smallW D E u u' :=
  mul_nonneg (Finset.prod_nonneg fun i _ => hD.1 _ _) (by split_ifs <;> norm_num)

omit [DecidableEq Ω] in
theorem smallW_le {D : Matrix Ω Ω ℝ} (hD : IsStoch D) {r : ℕ} (E : ℝ) (u u' : Fin r → Ω) :
    smallW D E u u' ≤ ∏ i, D (u i) (u' i) := by
  unfold smallW
  have hp0 : 0 ≤ ∏ i, D (u i) (u' i) := Finset.prod_nonneg fun i _ => hD.1 _ _
  split_ifs <;> linarith

omit [Fintype Ω] [DecidableEq Ω] in
theorem smallW_le_E {D : Matrix Ω Ω ℝ} {r : ℕ} {E : ℝ} (hE : 0 ≤ E) (u u' : Fin r → Ω) :
    smallW D E u u' ≤ E := by
  unfold smallW
  split_ifs with h
  · linarith
  · linarith

theorem uniform_increments {ν : Ω → ℝ} (hν : IsLaw ν) {D : Matrix Ω Ω ℝ} (hD : IsStoch D)
    (hh : 0 < kEnt ν D) :
    ∃ R₀ : ℕ, ∀ r : ℕ, R₀ ≤ r →
      ∃ (κ : (Fin r → Ω) → LampVal ⌊(r : ℝ) * kEnt ν D / 4⌋₊) (G : Finset (Fin r → Ω)),
        (∀ u ∈ G, ∀ z, 1 / qq ⌊(r : ℝ) * kEnt ν D / 4⌋₊ ≤
          4 * ∑ u', (∏ i, D (u i) (u' i)) * (if κ u' = z then 1 else 0)) ∧
        1 / 2 ≤ ∑ u ∈ G, resLaw ν u := by
  classical
  have hV : 0 ≤ varXi ν D := Finset.sum_nonneg fun a _ =>
    mul_nonneg ((isLaw_pairLaw hν hD).1 a) (sq_nonneg _)
  have hX0 : 0 ≤ 128 * varXi ν D / kEnt ν D ^ 2 + 24 / kEnt ν D :=
    add_nonneg (div_nonneg (by linarith) (pow_nonneg hh.le 2)) (div_nonneg (by norm_num) hh.le)
  refine ⟨⌈128 * varXi ν D / kEnt ν D ^ 2 + 24 / kEnt ν D⌉₊ + 1, fun r hr => ?_⟩
  have hceil := Nat.le_ceil (128 * varXi ν D / kEnt ν D ^ 2 + 24 / kEnt ν D)
  have hr1 : 128 * varXi ν D / kEnt ν D ^ 2 + 24 / kEnt ν D + 1 ≤ (r : ℝ) := by
    have h : ((⌈128 * varXi ν D / kEnt ν D ^ 2 + 24 / kEnt ν D⌉₊ + 1 : ℕ) : ℝ) ≤ r := by
      exact_mod_cast hr
    push_cast at h
    linarith
  have hr' : (0 : ℝ) < r := by linarith
  have hrpos : 0 < r := by exact_mod_cast hr'
  have hA : 128 * varXi ν D ≤ r * kEnt ν D ^ 2 := by
    have h1 : 128 * varXi ν D / kEnt ν D ^ 2 ≤ r := by
      have : 0 ≤ 24 / kEnt ν D := div_nonneg (by norm_num) hh.le
      linarith
    rwa [div_le_iff₀ (pow_pos hh 2)] at h1
  have hB : 24 ≤ (r : ℝ) * kEnt ν D := by
    have h1 : 24 / kEnt ν D ≤ r := by
      have : 0 ≤ 128 * varXi ν D / kEnt ν D ^ 2 := div_nonneg (by linarith) (pow_nonneg hh.le 2)
      linarith
    rwa [div_le_iff₀ hh] at h1
  have hkle : ((⌊(r : ℝ) * kEnt ν D / 4⌋₊ : ℕ) : ℝ) ≤ (r : ℝ) * kEnt ν D / 4 :=
    Nat.floor_le (by positivity)
  generalize hk : ⌊(r : ℝ) * kEnt ν D / 4⌋₊ = k at hkle ⊢
  have hq := qq_pos k
  have hbm := bad_mass_le hν hD hh hrpos
  have hε : 16 * varXi ν D / (r * kEnt ν D ^ 2) ≤ 1 / 8 := by
    rw [div_le_iff₀ (mul_pos hr' (pow_pos hh 2))]
    linarith
  obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀ : ℝ, θ₀ = 3 * ((r : ℝ) * kEnt ν D) / 4 := ⟨_, rfl⟩
  rw [← hθ₀] at hbm
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = (2 : ℝ) ^ (-θ₀) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; exact (Real.rpow_pos_of_pos two_pos _).le
  have hG0 : 3 / 4 ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin r → Ω => badMass D θ₀ u ≤ 1 / 2),
      resLaw ν u := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun u : Fin r → Ω => badMass D θ₀ u ≤ 1 / 2) (resLaw ν)
    rw [sum_resLaw hν.2] at hsplit
    have hnot : ∑ u ∈ Finset.univ.filter (fun u : Fin r → Ω => ¬ badMass D θ₀ u ≤ 1 / 2),
        resLaw ν u * (1 / 2) ≤ 16 * varXi ν D / (r * kEnt ν D ^ 2) := by
      calc ∑ u ∈ Finset.univ.filter (fun u : Fin r → Ω => ¬ badMass D θ₀ u ≤ 1 / 2),
            resLaw ν u * (1 / 2)
          ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin r → Ω => ¬ badMass D θ₀ u ≤ 1 / 2),
              resLaw ν u * badMass D θ₀ u :=
            Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left
              (le_of_lt (not_le.1 (Finset.mem_filter.1 hu).2)) (resLaw_nonneg hν.1 u)
        _ ≤ ∑ u, resLaw ν u * badMass D θ₀ u :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u _ _ =>
              mul_nonneg (resLaw_nonneg hν.1 u) (badMass_nonneg hD _ u)
        _ ≤ _ := hbm
    rw [← Finset.sum_mul] at hnot
    linarith
  have hcol : ∀ u ∈ Finset.univ.filter (fun u : Fin r → Ω => badMass D θ₀ u ≤ 1 / 2),
      ∑ κ : (Fin r → Ω) → LampVal k, (∏ _i : Fin r → Ω, 1 / qq k) *
        (if ∃ z : LampVal k, ∑ u', smallW D E u u' * (if κ u' = z then 1 else 0) <
          1 / (4 * qq k) then 1 else 0) ≤ qq k * (16 * qq k * E) := by
    intro u hu
    have hbad := (Finset.mem_filter.1 hu).2
    have hs := small_mass hD u θ₀ hbad
    rw [← hE] at hs
    have hs1 : ∑ u', smallW D E u u' ≤ 1 := by
      have hsum : ∑ u' : Fin r → Ω, ∏ i, D (u i) (u' i) = 1 :=
        sum_prod_one (fun i => D (u i)) (fun i => hD.2 (u i))
      rw [← hsum]
      exact Finset.sum_le_sum fun u' _ => smallW_le hD E u u'
    have hz : ∀ z : LampVal k, ∑ κ : (Fin r → Ω) → LampVal k, (∏ _i : Fin r → Ω, 1 / qq k) *
        (if ∑ u', smallW D E u u' * (if κ u' = z then 1 else 0) < 1 / (4 * qq k)
          then 1 else 0) ≤ 16 * qq k * E := fun z =>
      colour_fail k (fun u' => smallW_nonneg hD E u u') hE0 (fun u' => smallW_le_E hE0 u u')
        hs hs1 z
    have hunion : ∀ κ : (Fin r → Ω) → LampVal k,
        (if ∃ z : LampVal k, ∑ u', smallW D E u u' * (if κ u' = z then 1 else 0) <
          1 / (4 * qq k) then (1 : ℝ) else 0) ≤
        ∑ z : LampVal k, (if ∑ u', smallW D E u u' * (if κ u' = z then 1 else 0) <
          1 / (4 * qq k) then 1 else 0) := by
      intro κ
      split_ifs with h
      · obtain ⟨z, hz'⟩ := h
        have h1 := Finset.single_le_sum (f := fun z => if ∑ u', smallW D E u u' *
            (if κ u' = z then 1 else 0) < 1 / (4 * qq k) then (1 : ℝ) else 0)
          (fun z' _ => by split_ifs <;> norm_num) (Finset.mem_univ z)
        simp only [hz', ite_true] at h1
        exact h1
      · exact Finset.sum_nonneg fun z _ => by split_ifs <;> norm_num
    calc ∑ κ : (Fin r → Ω) → LampVal k, (∏ _i : Fin r → Ω, 1 / qq k) *
          (if ∃ z : LampVal k, ∑ u', smallW D E u u' * (if κ u' = z then 1 else 0) <
            1 / (4 * qq k) then 1 else 0)
        ≤ ∑ κ : (Fin r → Ω) → LampVal k, (∏ _i : Fin r → Ω, 1 / qq k) *
            ∑ z : LampVal k, (if ∑ u', smallW D E u u' * (if κ u' = z then 1 else 0) <
              1 / (4 * qq k) then 1 else 0) :=
          Finset.sum_le_sum fun κ _ => mul_le_mul_of_nonneg_left (hunion κ)
            (Finset.prod_nonneg fun i _ => by positivity)
      _ = ∑ z : LampVal k, ∑ κ : (Fin r → Ω) → LampVal k, (∏ _i : Fin r → Ω, 1 / qq k) *
            (if ∑ u', smallW D E u u' * (if κ u' = z then 1 else 0) < 1 / (4 * qq k)
              then 1 else 0) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
      _ ≤ ∑ _z : LampVal k, 16 * qq k * E := Finset.sum_le_sum fun z _ => hz z
      _ = qq k * (16 * qq k * E) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rfl
  have hw : ∀ κ : (Fin r → Ω) → LampVal k, 0 < ∏ _i : Fin r → Ω, 1 / qq k :=
    fun κ => Finset.prod_pos fun i _ => by positivity
  have hw1 : ∑ κ : (Fin r → Ω) → LampVal k, ∏ _i : Fin r → Ω, 1 / qq k = 1 := by
    have hμ1 : ∑ _a : LampVal k, 1 / qq k = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_one_div_cancel hq.ne'
    exact sum_prod_one (fun _ _ => 1 / qq k) (fun _ => hμ1)
  have havg : ∑ κ : (Fin r → Ω) → LampVal k, (∏ _i : Fin r → Ω, 1 / qq k) *
      ∑ u ∈ Finset.univ.filter (fun u : Fin r → Ω => badMass D θ₀ u ≤ 1 / 2), resLaw ν u *
        (if ∃ z : LampVal k, ∑ u', smallW D E u u' * (if κ u' = z then 1 else 0) <
          1 / (4 * qq k) then 1 else 0) ≤ qq k * (16 * qq k * E) := by
    calc ∑ κ : (Fin r → Ω) → LampVal k, (∏ _i : Fin r → Ω, 1 / qq k) *
          ∑ u ∈ Finset.univ.filter (fun u : Fin r → Ω => badMass D θ₀ u ≤ 1 / 2), resLaw ν u *
            (if ∃ z : LampVal k, ∑ u', smallW D E u u' * (if κ u' = z then 1 else 0) <
              1 / (4 * qq k) then 1 else 0)
        = ∑ u ∈ Finset.univ.filter (fun u : Fin r → Ω => badMass D θ₀ u ≤ 1 / 2), resLaw ν u *
            ∑ κ : (Fin r → Ω) → LampVal k, (∏ _i : Fin r → Ω, 1 / qq k) *
              (if ∃ z : LampVal k, ∑ u', smallW D E u u' * (if κ u' = z then 1 else 0) <
                1 / (4 * qq k) then 1 else 0) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun κ _ => by ring
      _ ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin r → Ω => badMass D θ₀ u ≤ 1 / 2), resLaw ν u *
            (qq k * (16 * qq k * E)) :=
          Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hcol u hu)
            (resLaw_nonneg hν.1 u)
      _ ≤ ∑ u : Fin r → Ω, resLaw ν u * (qq k * (16 * qq k * E)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u _ _ =>
            mul_nonneg (resLaw_nonneg hν.1 u) (by positivity)
      _ = qq k * (16 * qq k * E) := by rw [← Finset.sum_mul, sum_resLaw hν.2, one_mul]
  obtain ⟨κ₀, hκ₀⟩ := exists_le_avg _ _ hw hw1 havg
  have hsmallE : qq k * (16 * qq k * E) ≤ 1 / 4 := by
    have h := fail_small (k := k) (s := (r : ℝ) * kEnt ν D) hkle hB
    rw [← hθ₀, ← hE] at h
    nlinarith
  refine ⟨κ₀, (Finset.univ.filter (fun u : Fin r → Ω => badMass D θ₀ u ≤ 1 / 2)).filter
    (fun u : Fin r → Ω => ¬ ∃ z : LampVal k, ∑ u', smallW D E u u' * (if κ₀ u' = z then 1 else 0) <
      1 / (4 * qq k)), ?_, ?_⟩
  · intro u hu z
    have hu' := (Finset.mem_filter.1 hu).2
    push Not at hu'
    have h1 := hu' z
    have h2 : ∑ u', smallW D E u u' * (if κ₀ u' = z then 1 else 0) ≤
        ∑ u', (∏ i, D (u i) (u' i)) * (if κ₀ u' = z then 1 else 0) :=
      Finset.sum_le_sum fun u' _ => mul_le_mul_of_nonneg_right (smallW_le hD E u u')
        (by split_ifs <;> norm_num)
    have h3 : 1 / qq k = 4 * (1 / (4 * qq k)) := by
      field_simp
    linarith
  · have hsplit := Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun u : Fin r → Ω => badMass D θ₀ u ≤ 1 / 2))
      (fun u : Fin r → Ω => ¬ ∃ z : LampVal k,
        ∑ u', smallW D E u u' * (if κ₀ u' = z then 1 else 0) < 1 / (4 * qq k)) (resLaw ν)
    have hfail : ∑ u ∈ (Finset.univ.filter (fun u : Fin r → Ω => badMass D θ₀ u ≤ 1 / 2)).filter
        (fun u : Fin r → Ω => ¬ ¬ ∃ z : LampVal k,
          ∑ u', smallW D E u u' * (if κ₀ u' = z then 1 else 0) < 1 / (4 * qq k)),
            resLaw ν u ≤ qq k * (16 * qq k * E) := by
      rw [Finset.sum_filter]
      refine le_trans (le_of_eq ?_) hκ₀
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases h : ∃ z : LampVal k, ∑ u', smallW D E u u' * (if κ₀ u' = z then 1 else 0) <
          1 / (4 * qq k)
      · simp
      · simp
    linarith

end Colour

end

end B0039
