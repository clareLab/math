module

public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

open Finset

namespace Selberg

def squareRootPart (n : ℕ) : ℕ := (exists_sq_mul_squarefree n).choose

def squarefreeKernel (n : ℕ) : ℕ := (exists_sq_mul_squarefree n).choose_spec.choose

theorem squareRootPart_mul_kernel (n : ℕ) : squareRootPart n ^ 2 * squarefreeKernel n = n :=
  (exists_sq_mul_squarefree n).choose_spec.choose_spec.1

theorem squarefree_squarefreeKernel (n : ℕ) : Squarefree (squarefreeKernel n) :=
  (exists_sq_mul_squarefree n).choose_spec.choose_spec.2

theorem squareRootPart_pos {n : ℕ} (hn : 0 < n) : 0 < squareRootPart n := by
  by_contra! h
  have he := squareRootPart_mul_kernel n
  rw [Nat.eq_zero_of_le_zero h, zero_pow (by decide), zero_mul] at he
  exact hn.ne' he.symm

theorem squarefreeKernel_pos {n : ℕ} (hn : 0 < n) : 0 < squarefreeKernel n := by
  by_contra! h
  have he := squareRootPart_mul_kernel n
  rw [Nat.eq_zero_of_le_zero h, mul_zero] at he
  exact hn.ne' he.symm

theorem squarefreeKernel_le {n : ℕ} (hn : 0 < n) : squarefreeKernel n ≤ n := by
  nth_rewrite 2 [← squareRootPart_mul_kernel n]
  exact Nat.le_mul_of_pos_left _ (pow_pos (squareRootPart_pos hn) _)

theorem squarefreeKernel_factorization {n : ℕ} (hn : 0 < n) (p : ℕ) :
    (squarefreeKernel n).factorization p = n.factorization p % 2 := by
  have he := congrArg (fun n : ℕ => n.factorization p) (squareRootPart_mul_kernel n)
  simp only [Nat.factorization_mul (pow_ne_zero _ (squareRootPart_pos hn).ne')
      (squarefreeKernel_pos hn).ne', Nat.factorization_pow, Finsupp.add_apply,
    Finsupp.smul_apply, nsmul_eq_mul] at he
  have h := (squarefree_squarefreeKernel n).natFactorization_le_one p
  omega

def kernelCount (I : Finset ℕ) (s : ℕ) : ℕ :=
  (I.filter fun n => squarefreeKernel n = s).card

theorem kernelCount_spacing {I : Finset ℕ} {M X H s : ℕ}
    (hM : 0 < M) (hMX : M ≤ X) (hs : 0 < s)
    (hI : ∀ n ∈ I, X ≤ n ∧ n < X+H) :
    (kernelCount I s : ℝ) ≤ 1 + (H:ℝ) / (2 * Real.sqrt ((s:ℝ)*M)) := by
  classical
  let F := I.filter fun n => squarefreeKernel n = s
  let B := F.image squareRootPart
  have hBcard : B.card = kernelCount I s := by
    apply card_image_of_injOn
    intro n hn m hm h
    have he := squareRootPart_mul_kernel n
    rw [h, (mem_filter.mp hn).2, ← (mem_filter.mp hm).2, squareRootPart_mul_kernel] at he
    exact he.symm
  by_cases hb : B.Nonempty
  · let u := B.min' hb
    let v := B.max' hb
    have huv : u ≤ v := min'_le _ _ (max'_mem _ _)
    have hcard : B.card ≤ v + 1 - u := by
      have hsB : B ⊆ Icc u v := fun b hb' => mem_Icc.mpr ⟨min'_le _ _ hb',
        le_max' _ _ hb'⟩
      exact (card_le_card hsB).trans_eq (Nat.card_Icc _ _)
    have hcard' : (B.card:ℝ) ≤ (v:ℝ) + 1 - u := by
      have hreal : ((B.card + u : ℕ) : ℝ) ≤ ((v+1 : ℕ) : ℝ) :=
        Nat.cast_le.mpr (by omega)
      push_cast at hreal
      linarith
    obtain ⟨n, hn, hnu⟩ := mem_image.mp (min'_mem B hb)
    obtain ⟨m, hm, hmv⟩ := mem_image.mp (max'_mem B hb)
    change squareRootPart n = u at hnu
    change squareRootPart m = v at hmv
    have hn' : u^2 * s = n := by
      rw [← hnu, ← (mem_filter.mp hn).2, squareRootPart_mul_kernel]
    have hm' : v^2 * s = m := by
      rw [← hmv, ← (mem_filter.mp hm).2, squareRootPart_mul_kernel]
    have hmn := hI n (mem_filter.mp hn).1
    have hmm := hI m (mem_filter.mp hm).1
    have hMs : (M:ℝ) ≤ (u:ℝ)^2 * s := by exact_mod_cast hMX.trans (hmn.1.trans_eq hn'.symm)
    have hgap : (v:ℝ)^2 * s - (u:ℝ)^2 * s ≤ H := by
      have hh : v^2 * s ≤ u^2 * s + H := by omega
      exact sub_le_iff_le_add.mpr (by exact_mod_cast (show v^2 * s ≤ H + u^2 * s by omega))
    have hvs : 0 ≤ (v:ℝ)-(u:ℝ) := sub_nonneg.mpr (by exact_mod_cast huv)
    have hr : 0 < Real.sqrt ((s:ℝ)*M) := Real.sqrt_pos.2 (by positivity)
    have hrs : Real.sqrt ((s:ℝ)*M) ≤ (s:ℝ)*u := by
      apply (Real.sqrt_le_iff).2
      refine ⟨by positivity, ?_⟩
      have hh := mul_le_mul_of_nonneg_left hMs (Nat.cast_nonneg s : (0:ℝ) ≤ s)
      nlinarith
    have hgap' : (2 * Real.sqrt ((s:ℝ)*M)) * ((v:ℝ) - u) ≤ H := by
      apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrs (by norm_num)) hvs)
      apply le_trans _ hgap
      nlinarith [mul_nonneg (Nat.cast_nonneg s : (0:ℝ) ≤ s) (sq_nonneg ((v:ℝ)-(u:ℝ)))]
    have hh : (v:ℝ)-u ≤ (H:ℝ)/(2 * Real.sqrt ((s:ℝ)*M)) := by
      apply (le_div_iff₀ (by positivity)).2
      simpa [mul_comm] using hgap'
    rw [← hBcard]
    linarith
  · have he : kernelCount I s = 0 := hBcard.symm.trans (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hb))
    simp [he]
    positivity

theorem kernelCount_collision_bound {M X H : ℕ} (hM : 0 < M) (hMX : M ≤ X)
    (hXH : X+H ≤ 2*M) :
    (∑ s ∈ Icc 1 (2*M), (kernelCount (Ico X (X+H)) s : ℝ)^2) ≤
      2*H + (H:ℝ)^2 / (2*M) * (1 + Real.log (2*M)) := by
  classical
  let I := Ico X (X+H)
  have hI (n : ℕ) (hn : n ∈ I) := mem_Ico.mp hn
  have hcard : I.card = H := by
    simp [I, Nat.card_Ico]
  have hpartition : ∑ s ∈ Icc 1 (2*M), (kernelCount I s : ℝ) = H := by
    have he : I.card = ∑ s ∈ Icc 1 (2*M), kernelCount I s := by
      apply card_eq_sum_card_fiberwise (f := squarefreeKernel)
      intro n hn
      have hp := hM.trans_le (hMX.trans (hI n hn).1)
      exact mem_Icc.mpr ⟨squarefreeKernel_pos hp,
        (squarefreeKernel_le hp).trans ((hI n hn).2.le.trans hXH)⟩
    exact_mod_cast he.symm.trans hcard
  have hHarm : ∑ s ∈ Icc 1 (2*M), (s:ℝ)⁻¹ ≤ 1 + Real.log (2*M) := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, Nat.cast_mul,
      Nat.cast_ofNat] using harmonic_le_one_add_log (2*M)
  have hpoint (s : ℕ) (hs : s ∈ Icc 1 (2*M)) :
      (kernelCount I s : ℝ)^2 ≤ 2 * (kernelCount I s : ℝ) +
        ((H:ℝ)^2 / (2*M)) * (s:ℝ)⁻¹ := by
    have hs' : 0 < s := (mem_Icc.mp hs).1
    have hsR : 0 < (s:ℝ) := Nat.cast_pos.mpr hs'
    have hMR : 0 < (M:ℝ) := Nat.cast_pos.mpr hM
    by_cases hN : kernelCount I s = 0
    · simp [hN]
      positivity
    have hN' : (1:ℝ) ≤ (kernelCount I s : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
    have hle := kernelCount_spacing hM hMX hs' hI
    have hR := Real.sqrt_pos.2 (mul_pos hsR hMR)
    have hsq := pow_le_pow_left₀ (sub_nonneg.mpr hN')
      (show (kernelCount I s:ℝ)-1 ≤ (H:ℝ)/(2 * Real.sqrt ((s:ℝ)*M)) by linarith) 2
    have hcalc : ((H:ℝ)/(2 * Real.sqrt ((s:ℝ)*M)))^2 =
        ((H:ℝ)^2 / (2*M)) * (s:ℝ)⁻¹ / 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
      field_simp
    rw [hcalc] at hsq
    nlinarith
  calc
    _ ≤ ∑ s ∈ Icc 1 (2*M), (2 * (kernelCount I s : ℝ) +
        ((H:ℝ)^2/(2*M)) * (s:ℝ)⁻¹) := sum_le_sum hpoint
    _ = 2*H + ((H:ℝ)^2/(2*M)) * ∑ s ∈ Icc 1 (2*M), (s:ℝ)⁻¹ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, hpartition]
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left hHarm
      (show 0 ≤ (H:ℝ)^2 / (2*M) by positivity)) _

end Selberg
