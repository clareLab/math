module

public import B0033.Analysis.Round
public import B0033.Core.Avg
public import B0033.Core.Periodic
public import B0033.Scaling.Main

@[expose] public section

namespace B0033

open Matrix
open scoped MatrixOrder ComplexOrder

noncomputable section

variable {n r N : ℕ}

def δ : ℝ := 1 / 10000

theorem δ_pos : 0 < δ := by
  unfold δ
  norm_num

def toMatrixPairs [NeZero N] (F Γ : ZMod N → Mat n) (h : ∀ x, IsUnit (F (x + 1) + Γ x - F x)) :
    MatrixPairs N n where
  F i := F (ZMod.finEquiv N i)
  G i := F (ZMod.finEquiv N i + 1) + Γ (ZMod.finEquiv N i)
  unit _ := h _

structure ScaledMap (n r N : ℕ) [NeZero N] where
  pos : 0 < n
  F : ZMod N → Mat n
  Γ : ZMod N → Mat n
  defect : ∀ x y, (F (x + y) - F x - F y).rank ≤ 2 * r
  rank_Γ : ∀ x, (Γ x).rank ≤ 2 * r
  unit : ∀ x, IsUnit (F (x + 1) + Γ x - F x)
  meanA_close :
    (trace (((toMatrixPairs F Γ unit).meanA - 1) * ((toMatrixPairs F Γ unit).meanA - 1))).re ≤
      n * δ ^ 2
  meanC_close :
    (trace (((toMatrixPairs F Γ unit).meanC - 1) * ((toMatrixPairs F Γ unit).meanC - 1))).re ≤
      n * δ ^ 2

theorem re_trace_sub_one_sq_nonneg {M : Mat n} (hM : M.IsHermitian) :
    0 ≤ (trace ((M - 1) * (M - 1))).re := by
  have h := trace_re_nonneg (conjTranspose_mul_self_nonneg (M - 1))
  rwa [conjTranspose_sub, conjTranspose_one, hM.eq] at h

theorem ScaledMap.nonempty [NeZero N] (hn : 0 < n) (hN : 2 ≤ N) (f : ℕ → Mat n) (h1 : f 1 = 0)
    (hfN : IsUnit (f N)) (hdef : ∀ a b, a ≤ N → b ≤ N → (f (a + b) - f a - f b).rank ≤ r) :
    Nonempty (ScaledMap n r N) := by
  choose Γ₀ hΓ₀ using fun x : ZMod N =>
    exists_unit_perturb (periodize N f (x + 1) - periodize N f x)
  have unit₀ : ∀ x, IsUnit (periodize N f (x + 1) + Γ₀ x - periodize N f x) := fun x => by
    have h := (hΓ₀ x).2
    rwa [sub_add_eq_add_sub] at h
  have hε : 0 < (n : ℝ) * δ ^ 2 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    have := δ_pos
    positivity
  have hN0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  obtain ⟨g₁, g₂, hg⟩ := (toMatrixPairs (periodize N f) Γ₀ unit₀).exists_act_means_close hN0 hε
  let F' : ZMod N → Mat n := fun x =>
    (g₂ : Mat n) * periodize N f x * ((g₁⁻¹ : GL (Fin n) ℂ) : Mat n)
  let Γ' : ZMod N → Mat n := fun x =>
    (g₂ : Mat n) * Γ₀ x * ((g₁⁻¹ : GL (Fin n) ℂ) : Mat n)
  have hunit : ∀ x, IsUnit (F' (x + 1) + Γ' x - F' x) := by
    intro x
    have e : F' (x + 1) + Γ' x - F' x =
        (g₂ : Mat n) * (periodize N f (x + 1) + Γ₀ x - periodize N f x) *
          ((g₁⁻¹ : GL (Fin n) ℂ) : Mat n) := by
      simp only [F', Γ', Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]
    rw [e]
    exact (g₂.isUnit.mul (unit₀ x)).mul (g₁⁻¹).isUnit
  have hP : toMatrixPairs F' Γ' hunit = (toMatrixPairs (periodize N f) Γ₀ unit₀).act g₁ g₂ := by
    apply MatrixPairs.ext <;> funext i <;>
      simp only [toMatrixPairs, MatrixPairs.act, F', Γ', Matrix.mul_add, Matrix.add_mul]
  have hh := re_trace_sub_one_sq_nonneg
    (((toMatrixPairs (periodize N f) Γ₀ unit₀).act g₁ g₂).meanA_posDef hN0).isHermitian
  have hv := re_trace_sub_one_sq_nonneg
    (((toMatrixPairs (periodize N f) Γ₀ unit₀).act g₁ g₂).meanC_posDef hN0).isHermitian
  refine ⟨⟨hn, F', Γ', ?_, ?_, hunit, ?_, ?_⟩⟩
  · intro x y
    have e : F' (x + y) - F' x - F' y =
        (g₂ : Mat n) * (periodize N f (x + y) - periodize N f x - periodize N f y) *
          ((g₁⁻¹ : GL (Fin n) ℂ) : Mat n) := by
      simp only [F', Matrix.mul_sub, Matrix.sub_mul]
    rw [e, rank_conj]
    exact periodize_defect f hdef x y
  · intro x
    show ((g₂ : Mat n) * Γ₀ x * ((g₁⁻¹ : GL (Fin n) ℂ) : Mat n)).rank ≤ 2 * r
    rw [rank_conj]
    have hr1 := (hΓ₀ x).1
    have hr2 := rank_periodize_succ hN f h1 hfN hdef x
    omega
  · rw [hP]
    linarith
  · rw [hP]
    linarith

theorem toMatrixPairs_meanA [NeZero N] (F Γ : ZMod N → Mat n)
    (h : ∀ x, IsUnit (F (x + 1) + Γ x - F x)) :
    (toMatrixPairs F Γ h).meanA = avg (fun x => gA (F x) + gA (F (x + 1) + Γ x)) := by
  unfold MatrixPairs.meanA avg
  congr 1
  exact Equiv.sum_comp (ZMod.finEquiv N).toEquiv (fun x => gA (F x) + gA (F (x + 1) + Γ x))

theorem toMatrixPairs_meanC [NeZero N] (F Γ : ZMod N → Mat n)
    (h : ∀ x, IsUnit (F (x + 1) + Γ x - F x)) :
    (toMatrixPairs F Γ h).meanC = avg (fun x => gC (F x) + gC (F (x + 1) + Γ x)) := by
  unfold MatrixPairs.meanC avg
  congr 1
  exact Equiv.sum_comp (ZMod.finEquiv N).toEquiv (fun x => gC (F x) + gC (F (x + 1) + Γ x))

theorem gA_sub_hs_le (X Γ : Mat n) :
    (trace ((gA X - gA (X + Γ))ᴴ * (gA X - gA (X + Γ)))).re ≤ 2 * Γ.rank := by
  have h := trace_sq_gA_sub_le (X + Γ) X
  rw [show X - (X + Γ) = -Γ by abel, rank_neg] at h
  rwa [((gA_isHermitian X).sub (gA_isHermitian (X + Γ))).eq]

theorem gA_sub_trace_le (X Γ : Mat n) : |(trace (gA X - gA (X + Γ))).re| ≤ 2 * Γ.rank := by
  have h := abs_trace_gA_sub_le (X + Γ) X
  rwa [show X - (X + Γ) = -Γ by abel, rank_neg] at h

theorem half_smul_one : ((2 : ℂ)⁻¹ • (1 : Mat n)) = (((1 / 2 : ℝ) : ℂ) • (1 : Mat n)) := by
  congr 1
  push_cast
  ring

theorem ntr_half (hn : 0 < n) : ntr ((2 : ℂ)⁻¹ • (1 : Mat n)) = 1 / 2 := by
  rw [half_smul_one, ntr_smul_real, ntr_one hn, mul_one]

theorem abs_ntr_sub_one_le {M : Mat n} (hn : 0 < n) (hM : M.IsHermitian) {d : ℝ} (hd : 0 ≤ d)
    (h : (trace ((M - 1) * (M - 1))).re ≤ n * d ^ 2) : |ntr (M - 1)| ≤ d := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq := trace_re_sq_le (hM.sub isHermitian_one)
  rw [Fintype.card_fin] at hsq
  have h2 : ((trace (M - 1)).re) ^ 2 ≤ ((n : ℝ) * d) ^ 2 := by
    calc ((trace (M - 1)).re) ^ 2 ≤ (n : ℝ) * (trace ((M - 1) * (M - 1))).re := hsq
      _ ≤ (n : ℝ) * (n * d ^ 2) := mul_le_mul_of_nonneg_left h hn'.le
      _ = ((n : ℝ) * d) ^ 2 := by ring
  have h3 : |(trace (M - 1)).re| ≤ (n : ℝ) * d := by
    have := sq_le_sq.mp h2
    rwa [abs_of_nonneg (mul_nonneg hn'.le hd)] at this
  unfold ntr
  rw [abs_div, abs_of_pos hn', div_le_iff₀ hn']
  linarith

theorem avg_gA_close_aux [NeZero N] (hn : 0 < n) (P Γ' : ZMod N → Mat n)
    (hΓ : ∀ x, (Γ' x).rank ≤ 2 * r) {d : ℝ} (hd : 0 ≤ d)
    (hMh : (avg (fun x => gA (P x) + gA (P (x + 1) + Γ' x))).IsHermitian)
    (hM : (trace ((avg (fun x => gA (P x) + gA (P (x + 1) + Γ' x)) - 1) *
      (avg (fun x => gA (P x) + gA (P (x + 1) + Γ' x)) - 1))).re ≤ n * d ^ 2) :
    hs (avg (fun x => gA (P x)) - (2 : ℂ)⁻¹ • 1) ≤ d ^ 2 / 2 + 2 * (r / n : ℝ) ∧
      |ntr (avg (fun x => gA (P x))) - 1 / 2| ≤ d / 2 + 2 * (r / n : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set M := avg (fun x => gA (P x) + gA (P (x + 1) + Γ' x)) with hMdef
  set E : ZMod N → Mat n := fun x => gA (P (x + 1)) - gA (P (x + 1) + Γ' x) with hE
  have hsplit : M = avg (fun x => gA (P x)) + avg (fun x => gA (P (x + 1) + Γ' x)) := by
    rw [hMdef, avg_add]
  have hEavg : avg E = avg (fun x => gA (P x)) - avg (fun x => gA (P (x + 1) + Γ' x)) := by
    rw [hE, avg_sub, avg_shift (fun x => gA (P x)) 1]
  have hid : avg (fun x => gA (P x)) - (2 : ℂ)⁻¹ • 1 =
      ((1 / 2 : ℝ) : ℂ) • ((M - 1) + avg E) := by
    rw [hEavg, hsplit]
    push_cast
    module
  have hMs : hs (M - 1) ≤ d ^ 2 := by
    rw [hs_eq, conjTranspose_sub, conjTranspose_one, hMh.eq, div_le_iff₀ hn']
    linarith
  have hEs : hs (avg E) ≤ 4 * (r / n : ℝ) := by
    refine hs_avg_le E fun x => ?_
    rw [hs_eq, div_le_iff₀ hn']
    have h1 := gA_sub_hs_le (P (x + 1)) (Γ' x)
    have h2 : ((Γ' x).rank : ℝ) ≤ 2 * r := by exact_mod_cast hΓ x
    have e : 4 * ((r : ℝ) / n) * n = 4 * r := by field_simp
    rw [e]
    simp only [hE]
    linarith
  have hEt : |ntr (avg E)| ≤ 4 * (r / n : ℝ) := by
    unfold ntr
    rw [abs_div, abs_of_pos hn', div_le_iff₀ hn']
    have e : 4 * ((r : ℝ) / n) * n = 4 * r := by field_simp
    rw [e]
    refine abs_re_trace_avg_le E fun x => ?_
    have h1 := gA_sub_trace_le (P (x + 1)) (Γ' x)
    have h2 : ((Γ' x).rank : ℝ) ≤ 2 * r := by exact_mod_cast hΓ x
    simp only [hE]
    linarith
  have hMt := abs_ntr_sub_one_le hn hMh hd hM
  constructor
  · rw [hid, hs_smul_real]
    have := hs_add_le (M - 1) (avg E)
    nlinarith
  · have e : ntr (avg (fun x => gA (P x))) - 1 / 2 =
        ntr (avg (fun x => gA (P x)) - (2 : ℂ)⁻¹ • 1) := by
      rw [ntr_sub, ntr_half hn]
    rw [e, hid, ntr_smul_real, ntr_add]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have := abs_add_le (ntr (M - 1)) (ntr (avg E))
    nlinarith

theorem ScaledMap.meanA_eq [NeZero N] (B : ScaledMap n r N) :
    (toMatrixPairs B.F B.Γ B.unit).meanA = avg (fun x => gA (B.F x) + gA (B.F (x + 1) + B.Γ x)) :=
  toMatrixPairs_meanA _ _ _

theorem ScaledMap.avg_gA_close [NeZero N] (B : ScaledMap n r N) :
    hs (avg (fun x => gA (B.F x)) - (2 : ℂ)⁻¹ • 1) ≤ δ ^ 2 / 2 + 2 * (r / n : ℝ) ∧
      |ntr (avg (fun x => gA (B.F x))) - 1 / 2| ≤ δ / 2 + 2 * (r / n : ℝ) := by
  have hN0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hH := ((toMatrixPairs B.F B.Γ B.unit).meanA_posDef hN0).isHermitian
  have hc := B.meanA_close
  rw [B.meanA_eq] at hH hc
  exact avg_gA_close_aux B.pos B.F B.Γ B.rank_Γ δ_pos.le hH hc

theorem avg_gA_conjTranspose [NeZero N] (F Γ : ZMod N → Mat n) :
    avg (fun x => gA (F x)ᴴ + gA ((F (x + 1))ᴴ + (Γ x)ᴴ)) =
      2 - avg (fun x => gC (F x) + gC (F (x + 1) + Γ x)) := by
  have e : ∀ x, gA (F x)ᴴ + gA ((F (x + 1))ᴴ + (Γ x)ᴴ) =
      (2 : Mat n) - (gC (F x) + gC (F (x + 1) + Γ x)) := by
    intro x
    rw [gC_eq, gC_eq, conjTranspose_add]
    rw [← one_add_one_eq_two]
    abel
  simp only [e]
  rw [avg_sub, avg_const]

theorem ScaledMap.avg_gA_adj_close [NeZero N] (B : ScaledMap n r N) :
    hs (avg (fun x => gA (B.F x)ᴴ) - (2 : ℂ)⁻¹ • 1) ≤ δ ^ 2 / 2 + 2 * (r / n : ℝ) ∧
      |ntr (avg (fun x => gA (B.F x)ᴴ)) - 1 / 2| ≤ δ / 2 + 2 * (r / n : ℝ) := by
  have hN0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hH := ((toMatrixPairs B.F B.Γ B.unit).meanC_posDef hN0).isHermitian
  have hc := B.meanC_close
  rw [toMatrixPairs_meanC] at hH hc
  have hΓ : ∀ x, ((B.Γ x)ᴴ).rank ≤ 2 * r := fun x => by
    rw [rank_conjTranspose]
    exact B.rank_Γ x
  have hH' : (avg (fun x => gA (B.F x)ᴴ + gA ((B.F (x + 1))ᴴ + (B.Γ x)ᴴ))).IsHermitian := by
    rw [avg_gA_conjTranspose B.F B.Γ, ← one_add_one_eq_two]
    exact (isHermitian_one.add isHermitian_one).sub hH
  have hc' : (trace ((avg (fun x => gA (B.F x)ᴴ + gA ((B.F (x + 1))ᴴ + (B.Γ x)ᴴ)) - 1) *
      (avg (fun x => gA (B.F x)ᴴ + gA ((B.F (x + 1))ᴴ + (B.Γ x)ᴴ)) - 1))).re ≤ n * δ ^ 2 := by
    rw [avg_gA_conjTranspose B.F B.Γ]
    have e : ∀ M : Mat n, (2 - M - 1) * (2 - M - 1) = (M - 1) * (M - 1) := fun M => by
      rw [← one_add_one_eq_two]
      noncomm_ring
    rw [e]
    exact hc
  exact avg_gA_close_aux B.pos (fun x => (B.F x)ᴴ) (fun x => (B.Γ x)ᴴ) hΓ δ_pos.le hH' hc'

theorem ScaledMap.avgR_re_trace_gK_le [NeZero N] (B : ScaledMap n r N) (hN : Odd N) :
    avgR (fun x => (trace (gK (B.F x))).re) ≤ 16 / 3 * r := by
  have hd : ∀ x, 3 / 4 * (trace (gK (B.F x))).re ≤
      (trace (gA (B.F x))).re - (trace (gA ((2 : ℂ) • B.F x))).re :=
    fun x => trace_gK_le_sub_two_smul (B.F x)
  have h1 : avgR (fun x => 3 / 4 * (trace (gK (B.F x))).re) ≤
      avgR (fun x => (trace (gA (B.F x))).re - (trace (gA ((2 : ℂ) • B.F x))).re) := avgR_le hd
  rw [avgR_mul, avgR_sub, ← avgR_two_mul hN (fun x => (trace (gA (B.F x))).re), ← avgR_sub] at h1
  have h2 : ∀ x, (trace (gA (B.F (2 * x)))).re - (trace (gA ((2 : ℂ) • B.F x))).re ≤ 4 * r := by
    intro x
    have h := abs_trace_gA_sub_le ((2 : ℂ) • B.F x) (B.F (2 * x))
    have e : B.F (2 * x) - (2 : ℂ) • B.F x = B.F (x + x) - B.F x - B.F x := by
      rw [two_mul, two_smul]
      abel
    rw [e] at h
    have h3 : ((B.F (x + x) - B.F x - B.F x).rank : ℝ) ≤ 2 * r := by exact_mod_cast B.defect x x
    rw [trace_sub, Complex.sub_re] at h
    have := le_abs_self ((trace (gA (B.F (2 * x)))).re - (trace (gA ((2 : ℂ) • B.F x))).re)
    linarith
  have h4 := avgR_le_const h2
  linarith

theorem ScaledMap.avg_gK_le [NeZero N] (B : ScaledMap n r N) (hN : Odd N) :
    avgR (fun x => ntr (gK (B.F x))) ≤ 16 / 3 * (r / n : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast B.pos
  unfold ntr
  rw [avgR_div, div_le_iff₀ hn']
  have e : 16 / 3 * ((r : ℝ) / n) * n = 16 / 3 * r := by field_simp
  rw [e]
  exact B.avgR_re_trace_gK_le hN

def pa (F : ZMod N → Mat n) (x : ZMod N) : Mat n := rnd (gA (F x))

def pb (F : ZMod N → Mat n) (x : ZMod N) : Mat n := rnd (gA (F x)ᴴ)

def dev [NeZero N] (p : ZMod N → Mat n) : Mat n := avg p - (2 : ℂ)⁻¹ • 1

theorem abs_ntr_rnd_sub_le (H : Mat n) (h0 : 0 ≤ H) (h1 : H ≤ 1) :
    |ntr (rnd H - H)| ≤ 2 * ntr (H - H * H) := by
  obtain ⟨b1, b2⟩ := rnd_sub_bounds H h0 h1
  have hK : -((2 : ℂ) • (H - H * H)) ≤ H - rnd H ∧ H - rnd H ≤ (2 : ℂ) • (H - H * H) := ⟨b1, b2⟩
  have h := norm_trace_mul_le hK.1 hK.2 (isContraction_of_nonneg_le_one one_nonneg_matrix le_rfl)
  rw [Matrix.mul_one, trace_smul, smul_eq_mul] at h
  have hre : |(trace (H - rnd H)).re| ≤ 2 * (trace (H - H * H)).re := by
    have := Complex.abs_re_le_norm (trace (H - rnd H))
    have e : ((2 : ℂ) * trace (H - H * H)).re = 2 * (trace (H - H * H)).re := by
      simp [Complex.mul_re]
    rw [e] at h
    linarith
  have e2 : ntr (rnd H - H) = -((trace (H - rnd H)).re / n) := by
    unfold ntr
    rw [show rnd H - H = -(H - rnd H) by abel, trace_neg, Complex.neg_re, neg_div]
  rw [e2, abs_neg, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  unfold ntr
  rw [mul_div_assoc']
  exact div_le_div_of_nonneg_right hre (Nat.cast_nonneg n)

theorem hs_rnd_sub_le (H : Mat n) (h0 : 0 ≤ H) (h1 : H ≤ 1) :
    hs (rnd H - H) ≤ ntr (H - H * H) := by
  have hH := isHermitian_of_nonneg h0
  have hR : (rnd H - H).IsHermitian := (rnd_isStarProjection H).isSelfAdjoint.sub hH
  have e : (rnd H - H)ᴴ * (rnd H - H) = (H - rnd H) * (H - rnd H) := by
    rw [hR.eq, show rnd H - H = -(H - rnd H) by abel, neg_mul_neg]
  unfold hs
  rw [e]
  exact ntr_le_of_le (rnd_sub_sq_le H h0 h1)

theorem dev_bounds_aux [NeZero N] (hn : 0 < n) (H : ZMod N → Mat n) (h0 : ∀ x, 0 ≤ H x)
    (h1 : ∀ x, H x ≤ 1) {a t b : ℝ} (ha : hs (avg H - (2 : ℂ)⁻¹ • 1) ≤ a)
    (ht : |ntr (avg H) - 1 / 2| ≤ t)
    (hb : avgR (fun x => ntr (H x - H x * H x)) ≤ b) :
    |ntr (dev (fun x => rnd (H x)))| ≤ t + 2 * b ∧
      hs (dev (fun x => rnd (H x))) ≤ 2 * a + 2 * b := by
  have hid : dev (fun x => rnd (H x)) =
      (avg H - (2 : ℂ)⁻¹ • 1) + avg (fun x => rnd (H x) - H x) := by
    unfold dev
    rw [avg_sub]
    abel
  constructor
  · have e : ntr (avg H - (2 : ℂ)⁻¹ • 1) = ntr (avg H) - 1 / 2 := by
      rw [ntr_sub, ntr_half hn]
    rw [hid, ntr_add, e, ntr_avg (fun x => rnd (H x) - H x)]
    have h2 : |avgR (fun x => ntr (rnd (H x) - H x))| ≤ 2 * b := by
      refine (abs_avgR_le _).trans ?_
      calc avgR (fun x => |ntr (rnd (H x) - H x)|)
          ≤ avgR (fun x => 2 * ntr (H x - H x * H x)) :=
            avgR_le fun x => abs_ntr_rnd_sub_le (H x) (h0 x) (h1 x)
        _ ≤ 2 * b := by rw [avgR_mul]; linarith
    have := abs_add_le (ntr (avg H) - 1 / 2) (avgR fun x => ntr (rnd (H x) - H x))
    linarith
  · rw [hid]
    have h2 : hs (avg (fun x => rnd (H x) - H x)) ≤ b :=
      (hs_avg_le_avgR _).trans ((avgR_le fun x => hs_rnd_sub_le (H x) (h0 x) (h1 x)).trans hb)
    have := hs_add_le (avg H - (2 : ℂ)⁻¹ • 1) (avg (fun x => rnd (H x) - H x))
    linarith

theorem ScaledMap.dev_bounds [NeZero N] (B : ScaledMap n r N) (hN : Odd N) :
    (|ntr (dev (pa B.F))| ≤ δ / 2 + 38 / 3 * (r / n : ℝ) ∧
      hs (dev (pa B.F)) ≤ 44 / 3 * (r / n : ℝ) + δ ^ 2) ∧
    (|ntr (dev (pb B.F))| ≤ δ / 2 + 38 / 3 * (r / n : ℝ) ∧
      hs (dev (pb B.F)) ≤ 44 / 3 * (r / n : ℝ) + δ ^ 2) := by
  have hK := B.avg_gK_le hN
  obtain ⟨a1, t1⟩ := B.avg_gA_close
  obtain ⟨a2, t2⟩ := B.avg_gA_adj_close
  have hK' : avgR (fun x => ntr (gA (B.F x)ᴴ - gA (B.F x)ᴴ * gA (B.F x)ᴴ)) ≤
      16 / 3 * (r / n : ℝ) := by
    have e : ∀ x, ntr (gA (B.F x)ᴴ - gA (B.F x)ᴴ * gA (B.F x)ᴴ) = ntr (gK (B.F x)) := fun x => by
      unfold ntr
      rw [← trace_gK_conjTranspose]
      rfl
    simp only [e]
    exact hK
  have ha := dev_bounds_aux B.pos (fun x => gA (B.F x)) (fun _ => gA_pos _)
    (fun _ => gA_le_one _) a1 t1 hK
  have hb := dev_bounds_aux B.pos (fun x => gA (B.F x)ᴴ) (fun _ => gA_pos _)
    (fun _ => gA_le_one _) a2 t2 hK'
  unfold pa pb
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · linarith [ha.1]
  · linarith [ha.2]
  · linarith [hb.1]
  · linarith [hb.2]

end

end B0033
