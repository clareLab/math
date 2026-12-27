module

public import B0148.Example
public import B0148.Sharp
public import Mathlib.Algebra.QuadraticDiscriminant

@[expose] public section

namespace B0148

open Matrix B0098 B0098.Statements B0148.Statements
open scoped ComplexOrder MatrixOrder

section Forms

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem re_dotProduct_mulVec_nonneg {σ : Matrix ι ι ℂ} (hσ : σ.PosSemidef) (a : ι → ℂ) :
    0 ≤ (star a ⬝ᵥ (σ *ᵥ a)).re := by
  simpa using (Complex.le_def.mp (hσ.dotProduct_mulVec_nonneg a)).1

theorem re_dotProduct_mulVec_le_of_support {σ : Matrix ι ι ℂ} (hσ : σ.PosSemidef)
    (D : ι → Prop) [DecidablePred D] (a : ι → ℂ) (ha : ∀ x, ¬ D x → a x = 0) :
    (star a ⬝ᵥ (σ *ᵥ a)).re ≤ (star a ⬝ᵥ a).re * ∑ x, if D x then (σ x x).re else 0 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [dotProduct]
  obtain ⟨P, hP⟩ : ∃ P : Matrix ι ι ℂ, P = diagonal fun x => if D x then 1 else 0 := ⟨_, rfl⟩
  have hPa : P *ᵥ a = a := by
    funext x
    rw [hP, mulVec_diagonal]
    split_ifs with h
    · rw [one_mul]
    · rw [zero_mul, ha x h]
  have hPh : Pᴴ = P := by
    rw [hP, diagonal_conjTranspose]
    congr 1
    funext x
    simp only [Pi.star_apply]
    split_ifs <;> simp
  have hPa' : star a ᵥ* P = star a := by
    rw [← hPh, ← star_mulVec, hPa]
  have hA : (P * σ * P).PosSemidef := by
    have h := hσ.mul_mul_conjTranspose_same P
    rwa [hPh] at h
  have e1 : star a ⬝ᵥ ((P * σ * P) *ᵥ a) = star a ⬝ᵥ (σ *ᵥ a) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hPa, dotProduct_mulVec (star a) P, hPa']
  have e2 : (P * σ * P).trace.re = ∑ x, if D x then (σ x x).re else 0 := by
    rw [trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [diag_apply, hP, mul_diagonal, diagonal_mul]
    split_ifs <;> simp
  have hl : lamMax (P * σ * P) ≤ (P * σ * P).trace.re := by
    rw [lamMax_eq hA.1]
    refine ciSup_le fun j => ?_
    rw [re_trace_eq_sum_eigenvalues hA.1]
    exact Finset.single_le_sum (fun i _ => hA.eigenvalues_nonneg i) (Finset.mem_univ j)
  have h0 := ((lamMax_le_iff hA.1 _).mp hl).dotProduct_mulVec_nonneg a
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, e1] at h0
  have h1 := (Complex.le_def.mp h0).1
  simp only [Complex.zero_re, Complex.sub_re, Complex.smul_re, smul_eq_mul] at h1
  rw [← e2]
  linarith

omit [DecidableEq ι] in
theorem sq_re_dotProduct_mulVec_le {σ : Matrix ι ι ℂ} (hσ : σ.PosSemidef) (a b : ι → ℂ) :
    (star a ⬝ᵥ (σ *ᵥ b)).re ^ 2 ≤ (star a ⬝ᵥ (σ *ᵥ a)).re * (star b ⬝ᵥ (σ *ᵥ b)).re := by
  have hc : (star b ⬝ᵥ (σ *ᵥ a)).re = (star a ⬝ᵥ (σ *ᵥ b)).re := by
    rw [← hσ.1.star_dotProduct_mulVec_comm a b, Complex.star_def, Complex.conj_re]
  have h : ∀ t : ℝ, 0 ≤ (star a ⬝ᵥ (σ *ᵥ a)).re * (t * t) +
      2 * (star a ⬝ᵥ (σ *ᵥ b)).re * t + (star b ⬝ᵥ (σ *ᵥ b)).re := by
    intro t
    have h0 := re_dotProduct_mulVec_nonneg hσ (t • a + b)
    simp only [star_add, star_smul, star_trivial, mulVec_add, mulVec_smul, dotProduct_add,
      add_dotProduct, dotProduct_smul, smul_dotProduct, Complex.add_re, Complex.smul_re,
      smul_eq_mul] at h0
    rw [hc] at h0
    linarith
  have h1 := discrim_le_zero h
  rw [discrim] at h1
  nlinarith

end Forms

theorem ite_exists_le_sum {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P]
    [Decidable (∃ a, P a)] {y : ℝ} (hy : 0 ≤ y) :
    (if ∃ a, P a then y else 0) ≤ ∑ a, if P a then y else 0 := by
  split_ifs with h
  · obtain ⟨a, ha⟩ := h
    calc y = if P a then y else 0 := (ite_eq_left ha).symm
      _ ≤ ∑ a, if P a then y else 0 :=
        Finset.single_le_sum (f := fun a => if P a then y else 0)
          (fun b _ => by split_ifs <;> simp [hy]) (Finset.mem_univ a)
  · exact Finset.sum_nonneg fun b _ => by split_ifs <;> simp [hy]

theorem smoothing_distance_lower_bound : SmoothingDistanceLowerBound := by
  intro k M hk hM ε hε hkε
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hε1 : ε ≤ 1 := by nlinarith
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  refine ⟨singletons_laminar k, singletons_not_crossing k, card_singletons k,
    lowerBoundVector k M ε, re_dotProduct_lowerBoundVector hM hε hkε, fun σ hσ hadm => ?_⟩
  have hdiag : ∀ (i : Fin k) (w : Symbol k M),
      ∑ x : Configuration k M, (if x (some i) = w then (σ x x).re else 0) ≤ (1 - ε) / M := by
    intro i w
    have h := re_marginal_apply_le hk hM hε hkε i hσ.1 (hadm _ (mem_singletons i)) fun _ => w
    rw [marginal_singleton_apply_self, Complex.re_sum] at h
    refine (Finset.sum_congr rfl fun x _ => ?_).trans_le h
    by_cases hx : x (some i) = w <;> simp [hx]
  have hσd : ∀ x, 0 ≤ (σ x x).re := fun x => by
    simpa using (Complex.le_def.mp (hσ.1.diag_nonneg (i := x))).1
  obtain ⟨a, ha⟩ : ∃ a : Configuration k M → ℂ,
      a = fun x => if ∃ i, x (some i) = none then lowerBoundVector k M ε x else 0 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Configuration k M → ℂ,
      b = fun x => if ¬ ∃ i, x (some i) = none then lowerBoundVector k M ε x else 0 := ⟨_, rfl⟩
  have hab : lowerBoundVector k M ε = a + b := by
    funext x
    simp only [ha, hb, Pi.add_apply]
    split_ifs <;> simp
  have ha2 : (star a ⬝ᵥ a).re = k * ε := by
    rw [ha, re_dotProduct_indicator hε hkε (fun x => ∃ i, x (some i) = none),
      sum_weight_exists hM]
  have hb2 : (star b ⬝ᵥ b).re = 1 - k * ε := by
    rw [hb, re_dotProduct_indicator hε hkε (fun x => ¬ ∃ i, x (some i) = none),
      sum_weight_not_exists hM]
  have haD : ∀ x, ¬ (∃ i, x (some i) = none) → a x = 0 := fun x hx => by
    rw [ha]
    exact ite_eq_right hx
  obtain ⟨i₀, -⟩ : ∃ i₀ : Fin k, i₀ = ⟨0, hk⟩ := ⟨_, rfl⟩
  have hbD : ∀ x, ¬ (∃ m, x (some i₀) = some (none, m)) → b x = 0 := by
    intro x hx
    rw [hb]
    dsimp only
    split_ifs with h
    · rfl
    · apply lowerBoundVector_eq_zero
      rintro r rfl
      rcases hr : r.1 with _ | j
      · exact hx ⟨r.2, by simp [codeword, hr]⟩
      · exact h ⟨j, (codeword_some_eq_none r j).mpr hr⟩
  have hq1 : ∑ x : Configuration k M, (if ∃ i, x (some i) = none then (σ x x).re else 0) ≤
      k * ((1 - ε) / M) := by
    calc ∑ x : Configuration k M, (if ∃ i, x (some i) = none then (σ x x).re else 0)
        ≤ ∑ x : Configuration k M, ∑ i, (if x (some i) = none then (σ x x).re else 0) :=
          Finset.sum_le_sum fun x _ => ite_exists_le_sum (fun i => x (some i) = none) (hσd x)
      _ = ∑ i, ∑ x : Configuration k M, (if x (some i) = none then (σ x x).re else 0) :=
          Finset.sum_comm
      _ ≤ ∑ _i : Fin k, (1 - ε) / M := Finset.sum_le_sum fun i _ => hdiag i none
      _ = k * ((1 - ε) / M) := by simp
  have hq2 : ∑ x : Configuration k M,
      (if ∃ m, x (some i₀) = some (none, m) then (σ x x).re else 0) ≤ M * ((1 - ε) / M) := by
    calc ∑ x : Configuration k M,
          (if ∃ m, x (some i₀) = some (none, m) then (σ x x).re else 0)
        ≤ ∑ x : Configuration k M, ∑ m,
          (if x (some i₀) = some (none, m) then (σ x x).re else 0) :=
          Finset.sum_le_sum fun x _ =>
            ite_exists_le_sum (fun m => x (some i₀) = some (none, m)) (hσd x)
      _ = ∑ m, ∑ x : Configuration k M,
          (if x (some i₀) = some (none, m) then (σ x x).re else 0) := Finset.sum_comm
      _ ≤ ∑ _m : Fin M, (1 - ε) / M := Finset.sum_le_sum fun m _ => hdiag i₀ (some (none, m))
      _ = M * ((1 - ε) / M) := by simp
  have hX := re_dotProduct_mulVec_le_of_support hσ.1 (fun x => ∃ i, x (some i) = none) a haD
  have hY := re_dotProduct_mulVec_le_of_support hσ.1
    (fun x => ∃ m, x (some i₀) = some (none, m)) b hbD
  rw [ha2] at hX
  rw [hb2] at hY
  have hc : (star b ⬝ᵥ (σ *ᵥ a)).re = (star a ⬝ᵥ (σ *ᵥ b)).re := by
    rw [← hσ.1.1.star_dotProduct_mulVec_comm a b, Complex.star_def, Complex.conj_re]
  have hexp : (star (lowerBoundVector k M ε) ⬝ᵥ (σ *ᵥ lowerBoundVector k M ε)).re =
      (star a ⬝ᵥ (σ *ᵥ a)).re + 2 * (star a ⬝ᵥ (σ *ᵥ b)).re + (star b ⬝ᵥ (σ *ᵥ b)).re := by
    rw [hab, star_add, mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct]
    simp only [Complex.add_re]
    rw [hc]
    ring
  have hR := sq_re_dotProduct_mulVec_le hσ.1 a b
  have hX0 := re_dotProduct_mulVec_nonneg hσ.1 a
  have hY0 := re_dotProduct_mulVec_nonneg hσ.1 b
  have hF := fidelity_sq_le_of_unit (re_dotProduct_lowerBoundVector hM hε hkε) hσ.1
  have hP : 1 - fidelity (vecMulVec (lowerBoundVector k M ε) (star (lowerBoundVector k M ε))) σ ^ 2
      ≤ purifiedDistance (vecMulVec (lowerBoundVector k M ε)
        (star (lowerBoundVector k M ε))) σ ^ 2 := by
    rw [purifiedDistance]
    rcases le_total 0 (1 - fidelity (vecMulVec (lowerBoundVector k M ε)
        (star (lowerBoundVector k M ε))) σ ^ 2) with h | h
    · rw [Real.sq_sqrt h]
    · exact h.trans (sq_nonneg _)
  generalize (star a ⬝ᵥ (σ *ᵥ a)).re = X at hX hX0 hR hexp
  generalize (star b ⬝ᵥ (σ *ᵥ b)).re = Y at hY hY0 hR hexp
  generalize (star a ⬝ᵥ (σ *ᵥ b)).re = R at hR hexp
  generalize purifiedDistance (vecMulVec (lowerBoundVector k M ε)
    (star (lowerBoundVector k M ε))) σ = Q at hP ⊢
  generalize fidelity (vecMulVec (lowerBoundVector k M ε)
    (star (lowerBoundVector k M ε))) σ = F at hP hF
  rw [hexp] at hF
  have hs : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM0
  have hs2 : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM0.le
  generalize Real.sqrt M = s at hs hs2 ⊢
  have hkε0 : 0 ≤ (k : ℝ) * ε := by positivity
  have hs0 : s ≠ 0 := hs.ne'
  have hMne : (M : ℝ) ≠ 0 := hM0.ne'
  have hXt : X ≤ ((k : ℝ) / (2 * s)) ^ 2 := by
    have e : (k : ℝ) * ε * (k * ((1 - ε) / M)) = ((k : ℝ) / (2 * s)) ^ 2 * (4 * (ε * (1 - ε))) := by
      rw [← hs2]
      field_simp
      ring
    have h4 : 4 * (ε * (1 - ε)) ≤ 1 := by nlinarith [sq_nonneg (1 - 2 * ε)]
    calc X ≤ k * ε * (∑ x : Configuration k M,
          (if ∃ i, x (some i) = none then (σ x x).re else 0)) := hX
      _ ≤ k * ε * (k * ((1 - ε) / M)) := mul_le_mul_of_nonneg_left hq1 hkε0
      _ = ((k : ℝ) / (2 * s)) ^ 2 * (4 * (ε * (1 - ε))) := e
      _ ≤ ((k : ℝ) / (2 * s)) ^ 2 * 1 := mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
      _ = ((k : ℝ) / (2 * s)) ^ 2 := mul_one _
  have hYb : Y ≤ (1 - k * ε) * (1 - ε) := by
    calc Y ≤ (1 - k * ε) * (∑ x : Configuration k M,
          (if ∃ m, x (some i₀) = some (none, m) then (σ x x).re else 0)) := hY
      _ ≤ (1 - k * ε) * (M * ((1 - ε) / M)) := mul_le_mul_of_nonneg_left hq2 (by linarith)
      _ = (1 - k * ε) * (1 - ε) := by
          field_simp
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = k / (2 * s) := ⟨_, rfl⟩
  rw [← ht] at hXt
  have ht0 : 0 ≤ t := by
    rw [ht]
    positivity
  have h2ks : 2 * (k : ℝ) / s = 4 * t := by
    rw [ht]
    field_simp
    ring
  rw [h2ks]
  have hY1 : Y ≤ 1 := by nlinarith [mul_nonneg hkε0 (sub_nonneg.mpr hε1)]
  have hXY : X * Y ≤ t ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hXt hY0, mul_le_mul_of_nonneg_left hY1 (sq_nonneg t)]
  have hRt : R ≤ t := by nlinarith
  by_cases htt : t ≤ 2
  · have : t ^ 2 ≤ 2 * t := by nlinarith
    linarith
  · have : (k : ℝ) * ε * (1 - ε) ≤ 1 := by nlinarith [mul_nonneg hkε0 hε]
    linarith [sq_nonneg Q, not_le.mp htt]

theorem smoothing_distance_order :
    ∀ k : ℕ, 0 < k → ∀ ε : ℝ, 0 ≤ ε → (k : ℝ) * ε ≤ 1 → ∀ δ : ℝ, 0 < δ →
      ∃ M : ℕ, 0 < M ∧
      Laminar (singletons k) ∧ (∀ S ∈ singletons k, ∀ T ∈ singletons k, ¬ Crossing S T) ∧
      (singletons k).card = k ∧
      ∃ ψ : Cfg (fun _ : Option (Fin k) => Symbol k M) → ℂ, (star ψ ⬝ᵥ ψ).re = 1 ∧
        (∀ σ : Matrix (Cfg fun _ : Option (Fin k) => Symbol k M)
            (Cfg fun _ : Option (Fin k) => Symbol k M) ℂ, Subnormalised σ →
          (∀ S ∈ singletons k,
            smoothMinEntropyTrace ε (marginal (fun _ => Symbol k M) S (vecMulVec ψ (star ψ))) ≤
              minEntropy (marginal (fun _ => Symbol k M) S σ)) →
          ((k : ℝ) + 1) * ε - k * ε ^ 2 - δ ≤ purifiedDistance (vecMulVec ψ (star ψ)) σ ^ 2) ∧
        ∃ φ : Cfg (fun _ : Option (Fin k) => Symbol k M) → ℂ,
          (∀ S ∈ singletons k,
            smoothMinEntropyTrace ε (marginal (fun _ => Symbol k M) S (vecMulVec ψ (star ψ))) ≤
              minEntropy (marginal (fun _ => Symbol k M) S (vecMulVec φ (star φ)))) ∧
          purifiedDistance (vecMulVec ψ (star ψ)) (vecMulVec φ (star φ)) ^ 2 ≤
            2 * k * ε - k ^ 2 * ε ^ 2 := by
  intro k hk ε hε hkε δ hδ
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ, M = ⌈(2 * k / δ) ^ 2⌉₊ + 1 := ⟨_, rfl⟩
  have hM : 0 < M := by
    rw [hMdef]
    exact Nat.succ_pos _
  obtain ⟨hlam, hcross, hcard, ψ, hψ, hlow⟩ :=
    smoothing_distance_lower_bound k M hk hM ε hε hkε
  have hsq : 2 * k / δ ≤ Real.sqrt M := by
    rw [show (2 * k / δ : ℝ) = Real.sqrt ((2 * k / δ) ^ 2) from
      (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    rw [hMdef]
    push_cast
    linarith [Nat.le_ceil ((2 * k / δ : ℝ) ^ 2)]
  have hbound : 2 * k / Real.sqrt M ≤ δ := by
    have hs : 0 < Real.sqrt M := Real.sqrt_pos.mpr (by exact_mod_cast hM)
    rw [div_le_iff₀ hs]
    have := (div_le_iff₀ hδ).mp hsq
    linarith
  refine ⟨M, hM, hlam, hcross, hcard, ψ, hψ, fun σ hσ hadm => ?_, ?_⟩
  · linarith [hlow σ hσ hadm]
  obtain ⟨φ, -, -, -, hP2, hS⟩ := pure_smoothing_sum_bound (Option (Fin k)) (singletons k)
    hcross (fun _ => Symbol k M) ψ hψ.le (fun _ => ε) (fun _ _ => hε)
  rw [Finset.sum_const, hcard, nsmul_eq_mul] at hP2
  refine ⟨φ, hS, ?_⟩
  have := hP2 hkε
  linarith [show (k : ℝ) * ε * (2 - k * ε) = 2 * k * ε - k ^ 2 * ε ^ 2 by ring]

end B0148
