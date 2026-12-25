module

public import B0110.Purification
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section

namespace B0110

open Matrix B0042 B0042.Statements Statements
open scoped ComplexOrder

noncomputable section

section Real

theorem exp_neg_le_quadratic {w : ℝ} (hw : 0 ≤ w) : Real.exp (-w) ≤ 1 - w + w ^ 2 / 2 := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => 1 - x + x ^ 2 / 2 - Real.exp (-x))
      (x - 1 + Real.exp (-x)) x := by
    intro x
    have h := (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).add
      ((hasDerivAt_pow 2 x).div_const 2)).sub (hasDerivAt_neg x).exp
    convert h using 1
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    push_cast
    ring
  have hmono : MonotoneOn (fun x : ℝ => 1 - x + x ^ 2 / 2 - Real.exp (-x)) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x _ => ?_
    rw [(hd x).deriv]
    have := Real.one_sub_le_exp_neg x
    linarith
  have h := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hw) hw
  simp only [neg_zero, Real.exp_zero] at h
  norm_num at h
  linarith

theorem rpow_one_add_le {μ s L : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hs : 0 ≤ s)
    (hL : μ ≠ 0 → -Real.log μ ≤ L) :
    μ ^ (1 + s) ≤ μ - s * Real.negMulLog μ + s ^ 2 * L ^ 2 * μ / 2 := by
  rcases hμ0.eq_or_lt with h0 | hpos
  · rw [← h0, Real.zero_rpow (by linarith : (0 : ℝ) < 1 + s).ne', Real.negMulLog_zero]
    linarith
  have hl0 : 0 ≤ -Real.log μ := neg_nonneg.2 (Real.log_nonpos hpos.le hμ1)
  have hlL : -Real.log μ ≤ L := hL hpos.ne'
  have hsq : (-Real.log μ) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hl0 hlL 2
  have hrp : μ ^ (1 + s) = μ * Real.exp (-(s * -Real.log μ)) := by
    rw [Real.rpow_add hpos, Real.rpow_one, Real.rpow_def_of_pos hpos]
    congr 2
    ring
  have hq := exp_neg_le_quadratic (mul_nonneg hs hl0)
  have hneg : Real.negMulLog μ = μ * -Real.log μ := by
    rw [Real.negMulLog]
    ring
  rw [hrp, hneg]
  have h1 := mul_le_mul_of_nonneg_left hq hpos.le
  have h2 : s ^ 2 * (-Real.log μ) ^ 2 * μ ≤ s ^ 2 * L ^ 2 * μ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (sq_nonneg s)) hpos.le
  nlinarith

theorem sum_tail_le {T : Type} [Fintype T] (μ : T → ℝ) (hμ0 : ∀ j, 0 ≤ μ j)
    (hμ1 : ∑ j, μ j = 1) {L δ : ℝ} (hL0 : 0 ≤ L) (hL : ∀ j, μ j ≠ 0 → -Real.log (μ j) ≤ L)
    (hδ : 0 < δ) (n : ℕ) :
    ∑ J : Fin n → T, (if (∏ k, μ (J k)) ≤
        Real.exp (-(n * (∑ j, Real.negMulLog (μ j) - δ))) then 0 else ∏ k, μ (J k)) ≤
      Real.exp (-(n * δ ^ 2 / (2 * (1 + L) ^ 2))) := by
  set h := ∑ j, Real.negMulLog (μ j) with hh
  set θ := Real.exp (-(n * (h - δ))) with hθ
  set s := δ / (1 + L) ^ 2 with hs_def
  have hθ0 : 0 < θ := Real.exp_pos _
  have hL1 : 0 < (1 + L) ^ 2 := by positivity
  have hs : 0 < s := div_pos hδ hL1
  have hμle : ∀ j, μ j ≤ 1 := fun j => by
    rw [← hμ1]
    exact Finset.single_le_sum (fun i _ => hμ0 i) (Finset.mem_univ j)
  have hkey : ∀ x : ℝ, 0 ≤ x → (if x ≤ θ then 0 else x) ≤ θ ^ (-s) * x ^ (1 + s) := by
    intro x hx0
    split_ifs with hle
    · positivity
    · have hlt : θ < x := lt_of_not_ge hle
      have hpos : 0 < x := hθ0.trans hlt
      have h1 : 1 ≤ x ^ s / θ ^ s :=
        (one_le_div (Real.rpow_pos_of_pos hθ0 s)).2 (Real.rpow_le_rpow hθ0.le hlt.le hs.le)
      rw [Real.rpow_neg hθ0.le, Real.rpow_add hpos, Real.rpow_one]
      calc x ≤ x * (x ^ s / θ ^ s) := le_mul_of_one_le_right hpos.le h1
        _ = (θ ^ s)⁻¹ * (x * x ^ s) := by ring
  have hstep : ∀ J : Fin n → T, (if (∏ k, μ (J k)) ≤ θ then 0 else ∏ k, μ (J k)) ≤
      θ ^ (-s) * (∏ k, μ (J k)) ^ (1 + s) := fun J =>
    hkey _ (Finset.prod_nonneg fun k _ => hμ0 (J k))
  have hprod : ∑ J : Fin n → T, (∏ k, μ (J k)) ^ (1 + s) = (∑ j, μ j ^ (1 + s)) ^ n := by
    calc ∑ J : Fin n → T, (∏ k, μ (J k)) ^ (1 + s) = ∑ J : Fin n → T, ∏ k, μ (J k) ^ (1 + s) :=
          Finset.sum_congr rfl fun J _ =>
            (Real.finsetProd_rpow _ _ (fun k _ => hμ0 (J k)) (1 + s)).symm
      _ = ∏ _k : Fin n, ∑ j, μ j ^ (1 + s) :=
          (Fintype.prod_sum fun (_ : Fin n) j => μ j ^ (1 + s)).symm
      _ = (∑ j, μ j ^ (1 + s)) ^ n := Fin.prod_const n _
  have hsum : ∑ j, μ j ^ (1 + s) ≤ 1 - s * h + s ^ 2 * L ^ 2 / 2 := by
    calc ∑ j, μ j ^ (1 + s) ≤ ∑ j, (μ j - s * Real.negMulLog (μ j) + s ^ 2 * L ^ 2 * μ j / 2) :=
          Finset.sum_le_sum fun j _ => rpow_one_add_le (hμ0 j) (hμle j) hs.le (hL j)
      _ = 1 - s * h + s ^ 2 * L ^ 2 / 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hμ1, ← Finset.mul_sum, hh,
            ← Finset.sum_div, ← Finset.mul_sum, hμ1]
          ring
  have hsum0 : 0 ≤ ∑ j, μ j ^ (1 + s) :=
    Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hμ0 j) _
  have hexp : ∑ j, μ j ^ (1 + s) ≤ Real.exp (-(s * h) + s ^ 2 * L ^ 2 / 2) := by
    have := Real.add_one_le_exp (-(s * h) + s ^ 2 * L ^ 2 / 2)
    linarith
  have hpow : (∑ j, μ j ^ (1 + s)) ^ n ≤ Real.exp (n * (-(s * h) + s ^ 2 * L ^ 2 / 2)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ hsum0 hexp n
  have hθs : θ ^ (-s) = Real.exp (-(n * (h - δ)) * -s) := by
    rw [hθ, ← Real.exp_mul]
  have hsL : s * L ^ 2 ≤ δ := by
    rw [hs_def, div_mul_eq_mul_div, div_le_iff₀ hL1]
    nlinarith [mul_nonneg hδ.le hL0]
  have hδs : n * δ ^ 2 / (2 * (1 + L) ^ 2) = n * s * δ / 2 := by
    rw [hs_def, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc _ ≤ ∑ J : Fin n → T, θ ^ (-s) * (∏ k, μ (J k)) ^ (1 + s) :=
        Finset.sum_le_sum fun J _ => hstep J
    _ = θ ^ (-s) * (∑ j, μ j ^ (1 + s)) ^ n := by rw [← Finset.mul_sum, hprod]
    _ ≤ θ ^ (-s) * Real.exp (n * (-(s * h) + s ^ 2 * L ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hθ0.le _)
    _ = Real.exp (-(n * (h - δ)) * -s + n * (-(s * h) + s ^ 2 * L ^ 2 / 2)) := by
        rw [hθs, Real.exp_add]
    _ ≤ Real.exp (-(n * δ ^ 2 / (2 * (1 + L) ^ 2))) := by
        rw [Real.exp_le_exp, hδs]
        have h3 : 0 ≤ n * s * (δ - s * L ^ 2) := mul_nonneg (mul_nonneg hn hs.le) (by linarith)
        nlinarith

end Real

section Diagonal

theorem real_smul_eq_ofReal_smul {T : Type} (r : ℝ) (v : T → ℂ) : r • v = (r : ℂ) • v := by
  funext i
  simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]

variable {T ι : Type} [Fintype T] [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem posSemidef_sum_ofReal_smul (c : ι → ℝ) (hc : ∀ j, 0 ≤ c j) (a : ι → T → ℂ) :
    (∑ j, (c j : ℂ) • vecMulVec (a j) (star (a j))).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · unfold IsHermitian
    rw [sum_smul_vecMulVec_conjTranspose]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.conj_ofReal]
  · rw [star_dotProduct_sum_smul_vecMulVec]
    refine Finset.sum_nonneg fun j _ => ?_
    rw [← Complex.ofReal_mul]
    exact Complex.zero_le_real.2 (mul_nonneg (hc j) (sq_nonneg _))

theorem sum_smul_vecMulVec_mulVec_of_orth {b : ι → T → ℂ}
    (horth : ∀ j k, star (b j) ⬝ᵥ b k = if j = k then 1 else 0) (c : ι → ℂ) (k : ι) :
    (∑ j, c j • vecMulVec (b j) (star (b j))) *ᵥ b k = c k • b k := by
  rw [mulVec_sum_smul_vecMulVec, Finset.sum_eq_single k]
  · rw [horth k k, ite_eq_left rfl, mul_one]
  · intro j _ hj
    rw [horth j k, ite_eq_right hj, mul_zero, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ k) h

theorem trace_sum_smul_vecMulVec_of_orth {b : ι → T → ℂ}
    (horth : ∀ j k, star (b j) ⬝ᵥ b k = if j = k then 1 else 0) (c : ι → ℂ) :
    (∑ j, c j • vecMulVec (b j) (star (b j))).trace = ∑ j, c j := by
  rw [trace_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [trace_smul, trace_vecMulVec_star_of_orth horth, smul_eq_mul, mul_one]

end Diagonal

section Typical

variable {T : Type} [Fintype T] [DecidableEq T]

theorem sum_eigenvalues_eq_one {τ : Matrix T T ℂ} (hτ : τ.IsHermitian) (hτ1 : τ.trace = 1) :
    ∑ j, eigenvalues τ j = 1 := by
  have h := trace_matrixFunction (fun x => (x : ℂ)) hτ
  rw [matrixFunction_ofReal hτ, hτ1] at h
  simp only [← Complex.ofReal_sum] at h
  exact_mod_cast h.symm

theorem exists_eigenvalue_ne_zero {τ : Matrix T T ℂ} (hτ : τ.IsHermitian) (hτ1 : τ.trace = 1) :
    ∃ j, eigenvalues τ j ≠ 0 := by
  by_contra h
  simp only [ne_eq, not_exists, not_not] at h
  have h1 := sum_eigenvalues_eq_one hτ hτ1
  simp only [h, Finset.sum_const_zero] at h1
  exact zero_ne_one h1

theorem eigenvalue_le_one {τ : Matrix T T ℂ} (hτ : τ.PosSemidef) (hτ1 : τ.trace = 1) (j : T) :
    eigenvalues τ j ≤ 1 := by
  rw [← sum_eigenvalues_eq_one hτ.isHermitian hτ1]
  exact Finset.single_le_sum (fun i _ => eigenvalues_nonneg_of_posSemidef hτ i)
    (Finset.mem_univ j)

theorem typical_projection {τ : Matrix T T ℂ} (hτ : τ.PosSemidef) (hτ1 : τ.trace = 1) {L δ : ℝ}
    (hL : ∀ j, eigenvalues τ j ≠ 0 → -Real.log (eigenvalues τ j) ≤ L) (hδ : 0 < δ) (n : ℕ) :
    ∃ P : Matrix (Fin n → T) (Fin n → T) ℂ, P.IsHermitian ∧ P * P = P ∧
      (Real.exp (-(n * (vonNeumannEntropy τ - δ))) • (1 : Matrix (Fin n → T) (Fin n → T) ℂ) -
        P * tensorPower τ n * P).PosSemidef ∧
      1 - Real.exp (-(n * δ ^ 2 / (2 * (1 + L) ^ 2))) ≤ (P * tensorPower τ n).trace.re ∧
      (P * tensorPower τ n).trace.re ≤ 1 := by
  have hH := hτ.isHermitian
  have he := isOrthonormalEigenbasis_eigenvectorBasis hH
  have hP := isOrthonormalEigenbasis_tensorPower he n
  set μ : T → ℝ := hH.eigenvalues with hμ_def
  have hμe : eigenvalues τ = μ := eigenvalues_of_isHermitian hH
  set B : (Fin n → T) → (Fin n → T) → ℂ := fun J x => ∏ k, ⇑(hH.eigenvectorBasis (J k)) (x k)
    with hB_def
  set lam : (Fin n → T) → ℝ := fun J => ∏ k, μ (J k) with hlam_def
  set θ := Real.exp (-(n * (vonNeumannEntropy τ - δ))) with hθ_def
  set χ : (Fin n → T) → ℝ := fun J => if lam J ≤ θ then 1 else 0 with hχ_def
  have hθ0 : 0 < θ := Real.exp_pos _
  have hμ0 : ∀ j, 0 ≤ μ j := hτ.eigenvalues_nonneg
  have hμ1 : ∑ j, μ j = 1 := by
    rw [← hμe]
    exact sum_eigenvalues_eq_one hH hτ1
  have hlam0 : ∀ J, 0 ≤ lam J := fun J => Finset.prod_nonneg fun k _ => hμ0 (J k)
  have hlam1 : ∑ J, lam J = 1 := by
    calc ∑ J, lam J = ∏ _k : Fin n, ∑ j, μ j := (Fintype.prod_sum fun (_ : Fin n) j => μ j).symm
      _ = 1 := by rw [hμ1, Finset.prod_const_one]
  have hχ : ∀ J, χ J * χ J = χ J := fun J => by
    simp only [hχ_def]
    split_ifs <;> norm_num
  have hχ01 : ∀ J, 0 ≤ χ J ∧ χ J ≤ 1 := fun J => by
    simp only [hχ_def]
    split_ifs <;> norm_num
  set Pm : Matrix (Fin n → T) (Fin n → T) ℂ :=
    ∑ J, ((χ J : ℝ) : ℂ) • vecMulVec (B J) (star (B J)) with hPm_def
  have hPB : ∀ K, Pm *ᵥ B K = ((χ K : ℝ) : ℂ) • B K := fun K =>
    sum_smul_vecMulVec_mulVec_of_orth hP.orth _ K
  have hTB : ∀ K, tensorPower τ n *ᵥ B K = ((lam K : ℝ) : ℂ) • B K := hP.eigen
  have hPTB : ∀ K, (Pm * tensorPower τ n) *ᵥ B K = ((χ K * lam K : ℝ) : ℂ) • B K := by
    intro K
    rw [← mulVec_mulVec, hTB, mulVec_smul, hPB, smul_smul, Complex.ofReal_mul, mul_comm]
  have hPTPB : ∀ K, (Pm * tensorPower τ n * Pm) *ᵥ B K = ((χ K * lam K : ℝ) : ℂ) • B K := by
    intro K
    rw [← mulVec_mulVec, hPB, mulVec_smul, hPTB, smul_smul, ← Complex.ofReal_mul]
    congr 2
    calc χ K * (χ K * lam K) = (χ K * χ K) * lam K := by ring
      _ = χ K * lam K := by rw [hχ K]
  have hPT : Pm * tensorPower τ n = ∑ J, ((χ J * lam J : ℝ) : ℂ) • vecMulVec (B J) (star (B J)) :=
    eq_sum_of_mulVec_eq hP.compl hPTB
  have htr : (Pm * tensorPower τ n).trace.re = ∑ J, χ J * lam J := by
    rw [hPT, trace_sum_smul_vecMulVec_of_orth hP.orth, ← Complex.ofReal_sum, Complex.ofReal_re]
  refine ⟨Pm, ?_, ?_, ?_, ?_, ?_⟩
  · unfold IsHermitian
    rw [hPm_def, sum_smul_vecMulVec_conjTranspose]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.conj_ofReal]
  · refine (eq_sum_of_mulVec_eq (c := fun J => ((χ J : ℝ) : ℂ)) hP.compl fun K => ?_).trans
      hPm_def.symm
    rw [← mulVec_mulVec, hPB, mulVec_smul, hPB, smul_smul, ← Complex.ofReal_mul, hχ K]
  · have hD : ∀ K, (θ • (1 : Matrix (Fin n → T) (Fin n → T) ℂ) - Pm * tensorPower τ n * Pm) *ᵥ
        B K = ((θ - χ K * lam K : ℝ) : ℂ) • B K := by
      intro K
      rw [sub_mulVec, smul_mulVec, one_mulVec, hPTPB, Complex.ofReal_sub, sub_smul,
        real_smul_eq_ofReal_smul θ]
    rw [eq_sum_of_mulVec_eq hP.compl hD]
    refine posSemidef_sum_ofReal_smul _ (fun K => ?_) _
    simp only [hχ_def]
    split_ifs with hle
    · linarith
    · linarith
  · rw [htr]
    have hL0 : 0 ≤ L := by
      obtain ⟨j, hj⟩ := exists_eigenvalue_ne_zero hH hτ1
      have h1 := hL j hj
      have h2 : Real.log (eigenvalues τ j) ≤ 0 :=
        Real.log_nonpos (eigenvalues_nonneg_of_posSemidef hτ j) (eigenvalue_le_one hτ hτ1 j)
      linarith
    have hLμ : ∀ j, μ j ≠ 0 → -Real.log (μ j) ≤ L := by
      intro j hj
      rw [← hμe] at hj ⊢
      exact hL j hj
    have htail := sum_tail_le μ hμ0 hμ1 hL0 hLμ hδ n
    have hvn : vonNeumannEntropy τ = ∑ j, Real.negMulLog (μ j) := by
      unfold vonNeumannEntropy
      rw [hμe]
    have hsplit : ∀ J, lam J = χ J * lam J + (if lam J ≤ θ then 0 else lam J) := fun J => by
      simp only [hχ_def]
      split_ifs <;> ring
    have hs := Finset.sum_congr rfl fun J (_ : J ∈ Finset.univ) => hsplit J
    rw [Finset.sum_add_distrib, hlam1] at hs
    rw [hθ_def, hvn] at hs
    simp only [hlam_def] at hs htail ⊢
    linarith
  · rw [htr, ← hlam1]
    exact Finset.sum_le_sum fun J _ => by
      have := hχ01 J
      have := hlam0 J
      nlinarith

end Typical

end

end B0110
