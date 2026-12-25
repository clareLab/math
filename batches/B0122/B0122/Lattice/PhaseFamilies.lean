module

public import B0122.Lattice.PathInteraction
public import B0122.Lattice.OverlapFormula
public import B0122.Lattice.ReferenceDefect
public import B0122.Analysis.Grid

@[expose] public section

namespace B0122

open B0077 hiding ampliation Configuration
open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable abbrev gridFamily (η : ℝ) (L : ℕ) : Finset (ℝ × ℝ) := gridPoints η (gridScale L)

noncomputable def tailDirection (N : ℕ) (κ η : ℝ) (s : ℝ × ℝ → ℝ) (σ : ℝ × ℝ → Bool) (L : ℕ) :
    Configuration (2 * N) (box L) → ℂ :=
  (((Real.sqrt (branchTotal κ L (gridFamily η L)))⁻¹ : ℝ) : ℂ) •
    tailVector L N κ (gridFamily η L) s σ

noncomputable def rotationAngle (L₀ : ℕ) (κ η : ℝ) (L : ℕ) : ℝ :=
  if L₀ ≤ L then Real.arcsin (Real.sqrt (branchTotal κ L (gridFamily η L))) else 0

noncomputable def phaseVector (N L₀ : ℕ) (κ η : ℝ) (s : ℝ × ℝ → ℝ) (σ : ℝ × ℝ → Bool) (L : ℕ) :
    Configuration (2 * N) (box L) → ℂ :=
  if L₀ ≤ L then superposedVector L N κ (gridFamily η L) s σ else referenceVector L N

noncomputable def phaseGenerator (N L₀ : ℕ) (κ η : ℝ) (s : ℝ × ℝ → ℝ) (σ : ℝ × ℝ → Bool)
    (L : ℕ) : Matrix (Configuration (2 * N) (box L)) (Configuration (2 * N) (box L)) ℂ :=
  ((rotationAngle L₀ κ η L : ℝ) : ℂ) •
    rotationGenerator (referenceVector L N) (tailDirection N κ η s σ L)

theorem card_gridFamily_le (η : ℝ) (L : ℕ) : (gridFamily η L).card ≤ L := by
  exact_mod_cast card_gridPoints_scale_le η L

theorem two_rpow_neg_mul_eq (c : ℝ) (L : ℕ) :
    (2 : ℝ) ^ (-(c * L)) = ((2 : ℝ) ^ (-c)) ^ L := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  ring_nf

theorem branchTotal_le_pow {κ : ℝ} (hκ : 0 ≤ κ) {L : ℕ} {G : Finset (ℝ × ℝ)}
    (hG : G.card ≤ L) : branchTotal κ L G ≤ L * ((2 : ℝ) ^ (-(κ / 10))) ^ L := by
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hle : ∀ g ∈ G, (2 : ℝ) ^ (-(L * weightExponent κ g)) ≤ (2 : ℝ) ^ (-(κ / 10 * L)) :=
    fun g _ => Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      have := mul_le_mul_of_nonneg_left (weightExponent_ge hκ g) hL0
      linarith)
  have h1 : branchTotal κ L G ≤ G.card * (2 : ℝ) ^ (-(κ / 10 * L)) := by
    unfold branchTotal
    exact (Finset.sum_le_card_nsmul _ _ _ hle).trans (by rw [nsmul_eq_mul])
  have h3 : 0 ≤ (2 : ℝ) ^ (-(κ / 10 * L)) := (Real.rpow_pos_of_pos (by norm_num) _).le
  have hGr : (G.card : ℝ) ≤ L := by exact_mod_cast hG
  rw [← two_rpow_neg_mul_eq]
  nlinarith

theorem tailVector_eq_zero {L N : ℕ} {κ : ℝ} {G : Finset (ℝ × ℝ)} {s : ℝ × ℝ → ℝ}
    {σ : ℝ × ℝ → Bool} (h : branchTotal κ L G = 0) : tailVector L N κ G s σ = 0 := by
  have hj : ∀ j : Fin G.card, False := fun j => by
    rw [branchTotal_eq_sum] at h
    have h' := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      (branchWeight_pos κ L (G.equivFin.symm i)).le).mp h j (Finset.mem_univ j)
    exact (branchWeight_pos κ L (G.equivFin.symm j)).ne' h'
  unfold tailVector
  exact Finset.sum_eq_zero fun j _ => (hj j).elim

theorem exp_neg_one_ge : (1 / 16 : ℝ) ≤ Real.exp (-1) := by
  have he : Real.exp 1 < 16 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (Real.exp_pos 1) he.le

section Family

variable {N L₀ : ℕ} {κ η : ℝ} {s : ℝ × ℝ → ℝ} {σ : ℝ × ℝ → Bool}

theorem rotationAngle_bounds (hκ : 0 ≤ κ)
    (hL₀ : ∀ L, L₀ ≤ L → (L : ℝ) * ((2 : ℝ) ^ (-(κ / 10))) ^ L ≤ 1 / 4096) (L : ℕ) :
    0 ≤ rotationAngle L₀ κ η L ∧
      rotationAngle L₀ κ η L ^ 2 ≤ 4 * L * ((2 : ℝ) ^ (-(κ / 10))) ^ L ∧
      2 * rotationAngle L₀ κ η L ≤ Real.exp (-1) := by
  have he := exp_neg_one_ge
  unfold rotationAngle
  split_ifs with hL
  · set Q := branchTotal κ L (gridFamily η L) with hQ
    have hQ0 : 0 ≤ Q := branchTotal_nonneg κ L _
    have hQ1 : Q ≤ L * ((2 : ℝ) ^ (-(κ / 10))) ^ L :=
      branchTotal_le_pow hκ (card_gridFamily_le η L)
    have hQ2 : Q ≤ 1 / 4096 := hQ1.trans (hL₀ L hL)
    have hq0 := Real.sqrt_nonneg Q
    have hq1 : Real.sqrt Q ≤ 1 / 64 := by
      have := Real.sqrt_le_sqrt hQ2
      rwa [show (1 / 4096 : ℝ) = (1 / 64) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
    have hθ0 : 0 ≤ Real.arcsin (Real.sqrt Q) := Real.arcsin_nonneg.mpr hq0
    have hθ1 := Real.arcsin_le_pi_div_two (Real.sqrt Q)
    have hsin := Real.mul_le_sin hθ0 hθ1
    rw [Real.sin_arcsin (by linarith) (by linarith)] at hsin
    have hpi := Real.pi_pos
    have hpi4 := Real.pi_le_four
    have h1 : Real.arcsin (Real.sqrt Q) / 2 ≤ 2 / Real.pi * Real.arcsin (Real.sqrt Q) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hpi]
      nlinarith [mul_nonneg hθ0 (sub_nonneg.mpr hpi4)]
    have hθ2 : Real.arcsin (Real.sqrt Q) ≤ 2 * Real.sqrt Q := by linarith
    have hsq : Real.sqrt Q * Real.sqrt Q = Q := Real.mul_self_sqrt hQ0
    have h4 : Real.arcsin (Real.sqrt Q) ^ 2 ≤ 4 * Q := by
      nlinarith [mul_le_mul hθ2 hθ2 hθ0 (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt Q)]
    exact ⟨hθ0, by linarith, by linarith⟩
  · refine ⟨le_refl 0, ?_, ?_⟩
    · rw [zero_pow two_ne_zero]
      exact mul_nonneg (by positivity) (pow_nonneg (Real.rpow_pos_of_pos (by norm_num) _).le L)
    · rw [mul_zero]
      exact (Real.exp_pos _).le

theorem star_tailDirection_dotProduct (hN : 1 ≤ N) {L : ℕ}
    (hs : ∀ g ∈ gridFamily η L, s g ∈ Set.Icc (0 : ℝ) 1)
    (hQ : 0 < branchTotal κ L (gridFamily η L)) :
    star (tailDirection N κ η s σ L) ⬝ᵥ tailDirection N κ η s σ L = 1 ∧
      star (referenceVector L N) ⬝ᵥ tailDirection N κ η s σ L = 0 := by
  have hq : 0 < Real.sqrt (branchTotal κ L (gridFamily η L)) := Real.sqrt_pos.mpr hQ
  unfold tailDirection
  constructor
  · rw [star_smul, smul_dotProduct, dotProduct_smul,
      star_tail_dotProduct hN (card_gridFamily_le η L) hs]
    simp only [smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_one]
    congr 1
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hQ.le, inv_mul_cancel₀ hQ.ne']
  · rw [dotProduct_smul, star_reference_dotProduct_tail hN (card_gridFamily_le η L), smul_zero]

theorem isRotationFamily_phaseGenerator (hN : 1 ≤ N)
    (hs : ∀ L, ∀ g ∈ gridFamily η L, s g ∈ Set.Icc (0 : ℝ) 1) :
    IsRotationFamily (phaseGenerator N L₀ κ η s σ) (rotationAngle L₀ κ η) := by
  intro L
  by_cases hθ : rotationAngle L₀ κ η L = 0
  · left
    rw [phaseGenerator, hθ, Complex.ofReal_zero, zero_smul]
  · right
    have hL : L₀ ≤ L := by
      by_contra h
      exact hθ (by rw [rotationAngle, ite_eq_right h])
    have hQ : 0 < branchTotal κ L (gridFamily η L) := by
      rcases (branchTotal_nonneg κ L (gridFamily η L)).eq_or_lt with h | h
      · exact absurd (show rotationAngle L₀ κ η L = 0 by
          rw [rotationAngle, ite_eq_left hL, ← h, Real.sqrt_zero, Real.arcsin_zero]) hθ
      · exact h
    obtain ⟨hv, huv⟩ := star_tailDirection_dotProduct hN (hs L) hQ (σ := σ)
    exact ⟨referenceVector L N, tailDirection N κ η s σ L, star_dotProduct_referenceVector, hv,
      huv, rfl⟩

theorem propagator_mulVec_referenceVector (hN : 1 ≤ N)
    (hs : ∀ L, ∀ g ∈ gridFamily η L, s g ∈ Set.Icc (0 : ℝ) 1)
    (hQ1 : ∀ L, L₀ ≤ L → branchTotal κ L (gridFamily η L) ≤ 1) (L : ℕ)
    {U : ℝ → Matrix (Configuration (2 * N) (box L)) (Configuration (2 * N) (box L)) ℂ}
    (hU : IsPropagator (restrictedGenerator (boxInteraction (phaseGenerator N L₀ κ η s σ))
      (box L) (box L)) U) :
    U 1 *ᵥ referenceVector L N = phaseVector N L₀ κ η s σ L := by
  have hG : ∀ t, restrictedGenerator (boxInteraction (phaseGenerator N L₀ κ η s σ))
      (box L) (box L) t = phaseGenerator N L₀ κ η s σ L := fun t => by
    rw [restrictedGenerator_boxInteraction, ite_eq_left (Finset.Subset.refl _), boxMatrix_box]
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl 1⟩
  by_cases hL : L₀ ≤ L
  · rw [phaseVector, ite_eq_left hL]
    rcases (branchTotal_nonneg κ L (gridFamily η L)).eq_or_lt with hQ | hQ
    · have h0 : phaseGenerator N L₀ κ η s σ L = 0 := by
        rw [phaseGenerator, rotationAngle, ite_eq_left hL, ← hQ, Real.sqrt_zero, Real.arcsin_zero,
          Complex.ofReal_zero, zero_smul]
      rw [eqOn_one_of_isPropagator (fun t => (hG t).trans h0) hU h1, Matrix.one_mulVec,
        superposedVector, tailVector_eq_zero hQ.symm, ← hQ, sub_zero, Real.sqrt_one,
        Complex.ofReal_one, one_smul, add_zero]
    · obtain ⟨hv, huv⟩ := star_tailDirection_dotProduct hN (hs L) hQ (σ := σ)
      have hrot := eqOn_rotationPath_of_isPropagator star_dotProduct_referenceVector hv huv
        (θ := rotationAngle L₀ κ η L) (fun t => hG t) hU h1
      rw [hrot, rotationPath_mulVec_left star_dotProduct_referenceVector hv huv, one_mul,
        rotationAngle, ite_eq_left hL]
      have hq : 0 < Real.sqrt (branchTotal κ L (gridFamily η L)) := Real.sqrt_pos.mpr hQ
      have hq1 : Real.sqrt (branchTotal κ L (gridFamily η L)) ≤ 1 := by
        rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
        exact Real.sqrt_le_sqrt (hQ1 L hL)
      rw [Real.cos_arcsin, Real.sin_arcsin (by linarith) hq1, Real.sq_sqrt hQ.le, superposedVector,
        tailDirection, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hq.ne', Complex.ofReal_one,
        one_smul]
  · have h0 : phaseGenerator N L₀ κ η s σ L = 0 := by
      rw [phaseGenerator, rotationAngle, ite_eq_right hL, Complex.ofReal_zero, zero_smul]
    rw [phaseVector, ite_eq_right hL, eqOn_one_of_isPropagator (fun t => (hG t).trans h0) hU h1,
      Matrix.one_mulVec]

end Family

theorem uniformlyA1Admissible_reference (N : ℕ) :
    UniformlyA1Admissible (2 * N) (Set.range fun L : ℕ => box (L + 1))
      (boxFamily fun L => referenceVector L N) := by
  refine ⟨fun Λ hΛ => ?_, 1, one_pos,
    Polynomial.C (4 * Real.exp (2 * 1)) * Polynomial.X, fun Λ hΛ => ?_⟩
  · obtain ⟨L, rfl⟩ := hΛ
    simp only [boxFamily_box]
    exact star_dotProduct_referenceVector
  · obtain ⟨L, rfl⟩ := hΛ
    intro B C D _ _ _ hBC hBD hCD ℓ hℓ hdist
    simp only [boxFamily_box]
    refine ⟨a1Defect_nonneg _ hBC hBD hCD, ?_⟩
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    exact a1Defect_referenceVector_le_exp hBC hBD hCD zero_le_one hℓ hdist

theorem isHermitian_real_smul_rotationGenerator {n : Type*} [Fintype n] [DecidableEq n]
    (θ : ℝ) (u v : n → ℂ) : (((θ : ℝ) : ℂ) • rotationGenerator u v).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, (isHermitian_rotationGenerator u v).eq, Complex.star_def,
    Complex.conj_ofReal]

theorem isQuasiLocal_of_isRotationFamily {k : ℕ}
    {A : ∀ L : ℕ, Matrix (Configuration k (box L)) (Configuration k (box L)) ℂ} {θ : ℕ → ℝ}
    (hA : IsRotationFamily A θ) (hθ0 : ∀ L, 0 ≤ θ L)
    (hθ : ∀ n : ℕ, ∃ M : ℝ, ∀ L : ℕ, (1 + 200 * (L : ℝ)) ^ n * θ L ≤ M) :
    IsQuasiLocal (boxInteraction A) := by
  refine isQuasiLocal_boxInteraction A (fun L => ?_) (fun n => ?_)
  · rcases hA L with h | ⟨u, v, _, _, _, h⟩
    · rw [h]
      exact isHermitian_zero
    · rw [h]
      exact isHermitian_real_smul_rotationGenerator _ u v
  · obtain ⟨M, hM⟩ := hθ n
    refine ⟨max M 0, fun L => ?_⟩
    have hp : 0 ≤ (1 + 200 * (L : ℝ)) ^ n := by positivity
    rcases hA L with h | ⟨u, v, hu, hv, huv, h⟩
    · rw [h, norm_zero, mul_zero]
      exact le_max_right _ _
    · rw [h, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hθ0 L)]
      have hK := norm_rotationGenerator_le hu hv huv
      calc (1 + 200 * (L : ℝ)) ^ n * (θ L * ‖rotationGenerator u v‖)
          ≤ (1 + 200 * (L : ℝ)) ^ n * (θ L * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK (hθ0 L)) hp
        _ ≤ M := by rw [mul_one]; exact hM L
        _ ≤ max M 0 := le_max_left _ _

theorem rotationAngle_decay {L₀ : ℕ} {κ η : ℝ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hθ : ∀ L, 0 ≤ rotationAngle L₀ κ η L ∧ rotationAngle L₀ κ η L ^ 2 ≤ 4 * L * r ^ L)
    (n : ℕ) : ∃ M : ℝ, ∀ L : ℕ, (1 + 200 * (L : ℝ)) ^ n * rotationAngle L₀ κ η L ≤ M := by
  have hs0 : 0 ≤ Real.sqrt r := Real.sqrt_nonneg r
  have hs1 : Real.sqrt r < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt hr0.le hr1
  obtain ⟨C, hC0, hC⟩ := exists_pow_mul_pow_le (n + 1) hs0 hs1
  refine ⟨2 * 201 ^ n * C, fun L => ?_⟩
  obtain ⟨h0, h2⟩ := hθ L
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hrL : 0 ≤ Real.sqrt r ^ L := pow_nonneg hs0 L
  have hθle : rotationAngle L₀ κ η L ≤ 2 * L * Real.sqrt r ^ L := by
    have hLL : (L : ℝ) ≤ (L : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos L with h | h
      · rw [h]
        norm_num
      · exact le_self_pow₀ (by exact_mod_cast h) (by norm_num)
    have hr2 : Real.sqrt r ^ L * Real.sqrt r ^ L = r ^ L := by
      rw [← mul_pow, Real.mul_self_sqrt hr0.le]
    have h3 : rotationAngle L₀ κ η L ^ 2 ≤ (2 * L * Real.sqrt r ^ L) ^ 2 := by
      have : 4 * (L : ℝ) * r ^ L ≤ (2 * L * Real.sqrt r ^ L) ^ 2 := by
        rw [mul_pow, mul_pow, ← hr2]
        have : 0 ≤ Real.sqrt r ^ L * Real.sqrt r ^ L := by positivity
        nlinarith
      linarith
    have h4 := Real.sqrt_le_sqrt h3
    rwa [Real.sqrt_sq h0, Real.sqrt_sq (by positivity)] at h4
  have hpoly : (1 + 200 * (L : ℝ)) ^ n * (L : ℝ) ≤ 201 ^ n * (L : ℝ) ^ (n + 1) := by
    rcases Nat.eq_zero_or_pos L with h | h
    · subst h
      simp
    · have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast h
      have : (1 + 200 * (L : ℝ)) ^ n ≤ (201 * (L : ℝ)) ^ n :=
        pow_le_pow_left₀ (by positivity) (by linarith) n
      rw [mul_pow] at this
      rw [pow_succ, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right this hL0
  have hp : 0 ≤ (1 + 200 * (L : ℝ)) ^ n := by positivity
  calc (1 + 200 * (L : ℝ)) ^ n * rotationAngle L₀ κ η L
      ≤ (1 + 200 * (L : ℝ)) ^ n * (2 * L * Real.sqrt r ^ L) := mul_le_mul_of_nonneg_left hθle hp
    _ = 2 * ((1 + 200 * (L : ℝ)) ^ n * L) * Real.sqrt r ^ L := by ring
    _ ≤ 2 * (201 ^ n * (L : ℝ) ^ (n + 1)) * Real.sqrt r ^ L :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly (by norm_num)) hrL
    _ = 2 * 201 ^ n * ((L : ℝ) ^ (n + 1) * Real.sqrt r ^ L) := by ring
    _ ≤ 2 * 201 ^ n * C := mul_le_mul_of_nonneg_left (hC L) (by positivity)

end B0122
