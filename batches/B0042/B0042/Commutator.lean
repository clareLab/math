module

public import B0042.Main
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace B0042

open Matrix Complex Statements
open scoped ComplexOrder

noncomputable section

section Scalar

theorem negMulLog_le_gibbs {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    Real.negMulLog p ≤ -p * Real.log q + q - p := by
  rcases hp.eq_or_lt with h | h
  · rw [← h, Real.negMulLog_zero]
    linarith
  · have h1 := Real.log_le_sub_one_of_pos (div_pos hq h)
    rw [Real.log_div hq.ne' h.ne'] at h1
    have h2 : Real.log q - Real.log p + 1 ≤ q / p := by linarith
    rw [le_div_iff₀ h] at h2
    rw [Real.negMulLog]
    linarith

theorem gibbs_null {T : Type*} [Fintype T] (p ν : T → ℝ) (hp : ∀ j, 0 ≤ p j)
    (hp1 : ∑ j, p j = 1) (hν : ∀ j, 0 ≤ ν j) (hν1 : ∑ j, ν j = 1) :
    shannon p ≤ ∑ j, -Real.log (ν j) * p j +
      (∑ j ∈ Finset.univ.filter (fun j => ν j = 0), p j) * (1 + Real.log (Fintype.card T)) +
      Real.negMulLog (∑ j ∈ Finset.univ.filter (fun j => ν j = 0), p j) := by
  set Z := Finset.univ.filter (fun j => ν j = 0) with hZ
  set P := ∑ j ∈ Z, p j with hPdef
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun j _ => hp j
  have hsplit : ∀ f : T → ℝ, ∑ j, f j = ∑ j ∈ Z, f j + ∑ j ∈ Finset.univ.filter
      (fun j => ¬ ν j = 0), f j := fun f => (Finset.sum_filter_add_sum_filter_not _ _ f).symm
  have hcardZ : (Z.card : ℝ) ≤ Fintype.card T := by
    exact_mod_cast Finset.card_le_univ Z
  have hD1 : (1 : ℝ) ≤ Fintype.card T := by
    have hne : Nonempty T := by
      by_contra h
      rw [not_nonempty_iff] at h
      rw [Finset.univ_eq_empty, Finset.sum_empty] at hp1
      exact zero_ne_one hp1
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero
  have hD0 : (0 : ℝ) < Fintype.card T := by linarith
  have hsupp : ∑ j ∈ Finset.univ.filter (fun j => ¬ ν j = 0), Real.negMulLog (p j) ≤
      ∑ j ∈ Finset.univ.filter (fun j => ¬ ν j = 0), (-Real.log (ν j) * p j + ν j - p j) :=
    Finset.sum_le_sum fun j hj => by
      have hj' : ν j ≠ 0 := (Finset.mem_filter.mp hj).2
      have := negMulLog_le_gibbs (hp j) (lt_of_le_of_ne (hν j) (Ne.symm hj'))
      linarith
  have hnull : ∑ j ∈ Z, Real.negMulLog (p j) ≤ P * Real.log (Fintype.card T) +
      Real.negMulLog P := by
    rcases hP0.eq_or_lt with h0 | hpos
    · have hz : ∀ j ∈ Z, p j = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hp j).mp h0.symm
      have h1 : ∑ j ∈ Z, Real.negMulLog (p j) = 0 :=
        Finset.sum_eq_zero fun j hj => by rw [hz j hj, Real.negMulLog_zero]
      rw [h1, ← h0, zero_mul, Real.negMulLog_zero, add_zero]
    · have hq : 0 < P / Fintype.card T := div_pos hpos hD0
      have h1 : ∑ j ∈ Z, Real.negMulLog (p j) ≤
          ∑ j ∈ Z, (-p j * Real.log (P / Fintype.card T) + P / Fintype.card T - p j) :=
        Finset.sum_le_sum fun j _ => negMulLog_le_gibbs (hp j) hq
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.sum_mul, Finset.sum_neg_distrib] at h1
      rw [← hPdef] at h1
      have hlog : Real.log (P / Fintype.card T) = Real.log P - Real.log (Fintype.card T) :=
        Real.log_div hpos.ne' hD0.ne'
      have hZc : (Z.card : ℝ) * (P / Fintype.card T) ≤ P := by
        rw [mul_div_assoc', div_le_iff₀ hD0]
        calc (Z.card : ℝ) * P = P * Z.card := mul_comm _ _
          _ ≤ P * Fintype.card T := mul_le_mul_of_nonneg_left hcardZ hP0
      rw [Real.negMulLog]
      rw [hlog] at h1
      nlinarith
  have hzero : ∀ j ∈ Z, -Real.log (ν j) * p j = 0 := fun j hj => by
    rw [(Finset.mem_filter.mp hj).2, Real.log_zero, neg_zero, zero_mul]
  have hsumν : ∑ j ∈ Finset.univ.filter (fun j => ¬ ν j = 0), ν j = 1 := by
    have h := hsplit ν
    have hz : ∑ j ∈ Z, ν j = 0 := Finset.sum_eq_zero fun j hj => (Finset.mem_filter.mp hj).2
    linarith
  have hsump : ∑ j ∈ Finset.univ.filter (fun j => ¬ ν j = 0), p j = 1 - P := by
    have h := hsplit p
    linarith
  have hlin : ∑ j, -Real.log (ν j) * p j =
      ∑ j ∈ Finset.univ.filter (fun j => ¬ ν j = 0), -Real.log (ν j) * p j := by
    rw [hsplit, Finset.sum_eq_zero hzero, zero_add]
  unfold shannon
  rw [hsplit, hlin]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hsumν, hsump] at hsupp
  nlinarith

theorem negMulLog_mono {P ε : ℝ} (hP : 0 ≤ P) (hPε : P ≤ ε) (hε : ε ≤ Real.exp (-1)) :
    Real.negMulLog P ≤ Real.negMulLog ε := by
  rcases hP.eq_or_lt with h0 | hpos
  · rw [← h0, Real.negMulLog_zero]
    exact Real.negMulLog_nonneg (by linarith) (hε.trans (Real.exp_le_one_iff.mpr (by norm_num)))
  have hε0 : 0 < ε := lt_of_lt_of_le hpos hPε
  have hu : P = ε * (P / ε) := by
    rw [mul_div_assoc', eq_div_iff hε0.ne']
    ring
  have hu1 : P / ε ≤ 1 := (div_le_one hε0).mpr hPε
  have hu0 : 0 ≤ P / ε := div_nonneg hP hε0.le
  have hlog : Real.log ε ≤ -1 := by
    rw [← Real.log_exp (-1)]
    exact Real.log_le_log hε0 hε
  have hηε : ε ≤ Real.negMulLog ε := by
    rw [Real.negMulLog]
    have := mul_le_mul_of_nonneg_left hlog hε0.le
    linarith
  rw [hu, Real.negMulLog_mul]
  have h1 := Real.negMulLog_le_one_sub_self hu0
  have h2 := mul_le_mul_of_nonneg_left h1 hε0.le
  have h3 := mul_le_mul_of_nonneg_left hηε (sub_nonneg.mpr hu1)
  linarith

theorem negMulLog_half_sq_le {v : ℝ} (hv₀ : 0 < v) (hv₁ : v ≤ 1 / 2) :
    Real.negMulLog (v ^ 2 / 2) ≤ Real.sqrt (v ^ 3) := by
  obtain ⟨y, hy0, rfl⟩ : ∃ y : ℝ, 0 < y ∧ y ^ 2 = v :=
    ⟨Real.sqrt v, Real.sqrt_pos.2 hv₀, Real.sq_sqrt hv₀.le⟩
  have hy1 : y ≤ 0.7072 := by nlinarith
  have hs : Real.sqrt ((y ^ 2) ^ 3) = y ^ 3 := by
    rw [show (y ^ 2) ^ 3 = (y ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [hs]
  have hlogy : Real.log ((y ^ 2) ^ 2 / 2) = 4 * Real.log y - Real.log 2 := by
    rw [Real.log_div (by positivity) (by norm_num), ← pow_mul, Real.log_pow]
    push_cast
    ring
  have hyl : y * (-Real.log y) ≤ Real.exp (-1) := by
    have h := Real.log_le_sub_one_of_pos (show 0 < Real.exp (-1) / y by positivity)
    rw [Real.log_div (Real.exp_pos _).ne' hy0.ne', Real.log_exp] at h
    have h2 : -Real.log y ≤ Real.exp (-1) / y := by linarith
    rw [le_div_iff₀ hy0] at h2
    linarith
  have he : Real.exp (-1) < 0.3679 := by
    have := Real.exp_one_gt_d9
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  have hl2 := Real.log_two_lt_d9
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hyl2 : y * Real.log 2 ≤ 0.7072 * 0.6931471808 :=
    mul_le_mul hy1 hl2.le hlog2.le (by norm_num)
  have key : y / 2 * Real.log 2 + 2 * (y * (-Real.log y)) ≤ 1 := by linarith
  rw [Real.negMulLog, hlogy]
  have hy3 : 0 < y ^ 3 := by positivity
  have h4 := mul_le_mul_of_nonneg_left key hy3.le
  nlinarith

end Scalar

section Vectors

theorem trace_vecMulVec_mul {n : Type*} [Fintype n] (a b : n → ℂ) (M : Matrix n n ℂ) :
    (vecMulVec a b * M).trace = b ⬝ᵥ (M *ᵥ a) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply, dotProduct,
    Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

theorem dotProduct_sum_mulVec_sum {W ι : Type*} [Fintype W] [Fintype ι] (M : Matrix W W ℂ)
    (A : ι → W → ℂ) (a b : ι → ℂ) :
    star (∑ k, a k • A k) ⬝ᵥ (M *ᵥ ∑ l, b l • A l) =
      ∑ k, ∑ l, star (a k) * b l * (star (A k) ⬝ᵥ (M *ᵥ A l)) := by
  rw [Matrix.mulVec_sum, star_sum, sum_dotProduct]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [dotProduct_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

theorem sqNorm_tensor {V T₁ T₂ : Type*} [Fintype V] [Fintype T₁] [Fintype T₂]
    (e : T₁ × T₂ ≃ V) (a : T₁ → ℂ) (c : T₂ → ℂ) :
    sqNorm (B0031.tensorOf e a c) = sqNorm a * sqNorm c := by
  unfold sqNorm
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  show ‖a (e.symm (e (u, v))).1 * c (e.symm (e (u, v))).2‖ ^ 2 = ‖a u‖ ^ 2 * ‖c v‖ ^ 2
  rw [Equiv.symm_apply_apply, norm_mul, mul_pow]

end Vectors

section Schmidt

variable {V T₁ T₂ : Type*} [Fintype V] [Fintype T₁] [DecidableEq T₁] [Fintype T₂]

def schmidt (e : T₁ × T₂ ≃ V) (ψ : V → ℂ) (k : T₁) : V → ℂ :=
  B0031.tensorOf e (eigv e ψ k) (coef e (eigv e ψ) ψ k)

omit [Fintype V] in
theorem complexModularFlow_eq_sum (e : T₁ × T₂ ≃ V) (ψ : V → ℂ) (z : ℂ) :
    complexModularFlow e ψ z = ∑ k, cexp (z * centeredLogEig e ψ k) • schmidt e ψ k := by
  funext x
  simp only [complexModularFlow, schmidt, B0031.tensorOf, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, mul_assoc]

omit [Fintype V] in
theorem sum_schmidt (e : T₁ × T₂ ≃ V) (ψ : V → ℂ) : ∑ k, schmidt e ψ k = ψ := by
  have h := complexModularFlow_eq_sum e ψ 0
  rw [complexModularFlow_zero] at h
  calc ∑ k, schmidt e ψ k = ∑ k, cexp (0 * centeredLogEig e ψ k) • schmidt e ψ k :=
        Finset.sum_congr rfl fun k _ => by rw [zero_mul, Complex.exp_zero, one_smul]
    _ = ψ := h.symm

theorem sqNorm_schmidt (e : T₁ × T₂ ≃ V) (ψ : V → ℂ) (k : T₁) :
    sqNorm (schmidt e ψ k) = eig e ψ k := by
  rw [schmidt, sqNorm_tensor, ← eig_eq_sqNorm]
  have h := (isONB_eigv e ψ).orth k k
  rw [ite_eq_left rfl, star_dotProduct_self_eq] at h
  have h1 : sqNorm (eigv e ψ k) = 1 := by exact_mod_cast h
  rw [h1, one_mul]

omit [Fintype V] in
theorem schmidt_eq_zero (e : T₁ × T₂ ≃ V) (ψ : V → ℂ) {k : T₁} (h : eig e ψ k = 0) :
    schmidt e ψ k = 0 := by
  funext x
  simp only [schmidt, B0031.tensorOf, coef_eigv_eq_zero e ψ h, Pi.zero_apply, mul_zero]

end Schmidt

section Parties

variable {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℕ}

omit [Fintype κ] in
theorem projIn_join (S : Finset κ) (u : IdxIn d S) (v : IdxOut d S) : projIn S (join S u v) = u :=
  congrArg Prod.fst ((idxEquiv S).left_inv (u, v))

omit [Fintype κ] in
theorem projOut_join (S : Finset κ) (u : IdxIn d S) (v : IdxOut d S) : projOut S (join S u v) = v :=
  congrArg Prod.snd ((idxEquiv S).left_inv (u, v))

theorem tensorOne_mulVec (S : Finset κ) (A : Matrix (IdxIn d S) (IdxIn d S) ℂ) (φ : Idx d → ℂ)
    (x : Idx d) :
    (tensorOne S A *ᵥ φ) x = ∑ u, A (projIn S x) u * φ (join S u (projOut S x)) := by
  calc (tensorOne S A *ᵥ φ) x = ∑ y, tensorOne S A x y * φ y := rfl
    _ = ∑ p : IdxIn d S × IdxOut d S, tensorOne S A x (idxEquiv S p) * φ (idxEquiv S p) :=
        (Equiv.sum_comp (idxEquiv S) _).symm
    _ = ∑ u, ∑ v, tensorOne S A x (join S u v) * φ (join S u v) := Fintype.sum_prod_type _
    _ = ∑ u, A (projIn S x) u * φ (join S u (projOut S x)) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_eq_single_of_mem (projOut S x) (Finset.mem_univ _)]
        · simp [Statements.tensorOne, projIn_join, projOut_join]
        · intro v _ hv
          simp [Statements.tensorOne, projOut_join, Ne.symm hv]

theorem logReduced_apply (S : Finset κ) (ψ : Idx d → ℂ) (u u' : IdxIn d S) :
    logReduced S ψ u u' = ∑ k, (Real.log (eig (idxEquiv S) ψ k) : ℂ) *
      (eigv (idxEquiv S) ψ k u * star (eigv (idxEquiv S) ψ k u')) := by
  show (∑ k, (Real.log (eig (idxEquiv S) ψ k) : ℂ) •
    vecMulVec (eigv (idxEquiv S) ψ k) (star (eigv (idxEquiv S) ψ k))) u u' = _
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul]

theorem coef_logReduced (S : Finset κ) (ψ φ : Idx d → ℂ) (j : IdxIn d S) :
    coef (idxEquiv S) (eigv (idxEquiv S) ψ) (tensorOne S (logReduced S ψ) *ᵥ φ) j =
      (Real.log (eig (idxEquiv S) ψ j) : ℂ) • coef (idxEquiv S) (eigv (idxEquiv S) ψ) φ j := by
  have h : ∀ u v, (tensorOne S (logReduced S ψ) *ᵥ φ) (idxEquiv S (u, v)) =
      ∑ k, eigv (idxEquiv S) ψ k u * ((Real.log (eig (idxEquiv S) ψ k) : ℂ) •
        coef (idxEquiv S) (eigv (idxEquiv S) ψ) φ k) v := by
    intro u v
    rw [idxEquiv_apply, tensorOne_mulVec, projIn_join, projOut_join]
    calc ∑ u', logReduced S ψ u u' * φ (join S u' v)
        = ∑ u', ∑ k, eigv (idxEquiv S) ψ k u * ((Real.log (eig (idxEquiv S) ψ k) : ℂ) *
            (star (eigv (idxEquiv S) ψ k u') * φ (join S u' v))) := by
          refine Finset.sum_congr rfl fun u' _ => ?_
          rw [logReduced_apply, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ k, ∑ u', eigv (idxEquiv S) ψ k u * ((Real.log (eig (idxEquiv S) ψ k) : ℂ) *
            (star (eigv (idxEquiv S) ψ k u') * φ (join S u' v))) := Finset.sum_comm
      _ = ∑ k, eigv (idxEquiv S) ψ k u * ((Real.log (eig (idxEquiv S) ψ k) : ℂ) •
            coef (idxEquiv S) (eigv (idxEquiv S) ψ) φ k) v := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
          rfl
  exact coef_eq_of_expansion (isONB_eigv (idxEquiv S) ψ) (idxEquiv S)
    (f := fun k => (Real.log (eig (idxEquiv S) ψ k) : ℂ) •
      coef (idxEquiv S) (eigv (idxEquiv S) ψ) φ k) h j

theorem dotProduct_logReduced_comm (S : Finset κ) (ψ φ φ' : Idx d → ℂ) :
    star φ ⬝ᵥ (tensorOne S (logReduced S ψ) *ᵥ φ') =
      star (tensorOne S (logReduced S ψ) *ᵥ φ) ⬝ᵥ φ' := by
  rw [← sum_dotProduct_coef (isONB_eigv (idxEquiv S) ψ) (idxEquiv S) φ
      (tensorOne S (logReduced S ψ) *ᵥ φ'),
    ← sum_dotProduct_coef (isONB_eigv (idxEquiv S) ψ) (idxEquiv S)
      (tensorOne S (logReduced S ψ) *ᵥ φ) φ']
  refine Finset.sum_congr rfl fun j _ => ?_
  have hs : star (Real.log (eig (idxEquiv S) ψ j) : ℂ) = (Real.log (eig (idxEquiv S) ψ j) : ℂ) :=
    Complex.conj_ofReal _
  rw [coef_logReduced, coef_logReduced, dotProduct_smul, star_smul, smul_dotProduct, hs]

theorem dotProduct_logReduced_self (S : Finset κ) (ψ φ : Idx d → ℂ) :
    star φ ⬝ᵥ (tensorOne S (logReduced S ψ) *ᵥ φ) =
      ((∑ j, Real.log (eig (idxEquiv S) ψ j) *
        sqNorm (coef (idxEquiv S) (eigv (idxEquiv S) ψ) φ j) : ℝ) : ℂ) := by
  rw [← sum_dotProduct_coef (isONB_eigv (idxEquiv S) ψ) (idxEquiv S) φ, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coef_logReduced, dotProduct_smul, star_dotProduct_self_eq, smul_eq_mul, Complex.ofReal_mul]

theorem norm_dotProduct_logReduced_le (S : Finset κ) (ψ : Idx d → ℂ) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ j, |Real.log (eig (idxEquiv S) ψ j)| ≤ L) (φ φ' : Idx d → ℂ) :
    ‖star φ ⬝ᵥ (tensorOne S (logReduced S ψ) *ᵥ φ')‖ ≤
      L * (Real.sqrt (sqNorm φ) * Real.sqrt (sqNorm φ')) := by
  rw [← sum_dotProduct_coef (isONB_eigv (idxEquiv S) ψ) (idxEquiv S) φ,
    ← sum_sqNorm_coef (isONB_eigv (idxEquiv S) ψ) (idxEquiv S) φ,
    ← sum_sqNorm_coef (isONB_eigv (idxEquiv S) ψ) (idxEquiv S) φ']
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun j => Real.sqrt (sqNorm (coef (idxEquiv S) (eigv (idxEquiv S) ψ) φ j)))
    (fun j => Real.sqrt (sqNorm (coef (idxEquiv S) (eigv (idxEquiv S) ψ) φ' j)))
  simp only [Real.sq_sqrt (sqNorm_nonneg _)] at h
  calc ‖∑ j, star (coef (idxEquiv S) (eigv (idxEquiv S) ψ) φ j) ⬝ᵥ
        coef (idxEquiv S) (eigv (idxEquiv S) ψ) (tensorOne S (logReduced S ψ) *ᵥ φ') j‖
      ≤ ∑ j, ‖star (coef (idxEquiv S) (eigv (idxEquiv S) ψ) φ j) ⬝ᵥ
          coef (idxEquiv S) (eigv (idxEquiv S) ψ) (tensorOne S (logReduced S ψ) *ᵥ φ') j‖ :=
        norm_sum_le _ _
    _ ≤ ∑ j, L * (Real.sqrt (sqNorm (coef (idxEquiv S) (eigv (idxEquiv S) ψ) φ j)) *
          Real.sqrt (sqNorm (coef (idxEquiv S) (eigv (idxEquiv S) ψ) φ' j))) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [coef_logReduced, dotProduct_smul, smul_eq_mul, norm_mul, Complex.norm_real,
          Real.norm_eq_abs]
        exact mul_le_mul (hL j) (norm_dotProduct_le _ _) (norm_nonneg _) hL0
    _ = L * ∑ j, Real.sqrt (sqNorm (coef (idxEquiv S) (eigv (idxEquiv S) ψ) φ j)) *
          Real.sqrt (sqNorm (coef (idxEquiv S) (eigv (idxEquiv S) ψ) φ' j)) := by
        rw [Finset.mul_sum]
    _ ≤ L * (Real.sqrt (∑ j, sqNorm (coef (idxEquiv S) (eigv (idxEquiv S) ψ) φ j)) *
          Real.sqrt (∑ j, sqNorm (coef (idxEquiv S) (eigv (idxEquiv S) ψ) φ' j))) :=
        mul_le_mul_of_nonneg_left h hL0

theorem modularCommutator_eq (X Y : Finset κ) (ψ : Idx d → ℂ) :
    modularCommutator X Y ψ =
      -I * (star ψ ⬝ᵥ (tensorOne Y (logReduced Y ψ) *ᵥ (tensorOne X (logReduced X ψ) *ᵥ ψ)) -
        star ψ ⬝ᵥ (tensorOne X (logReduced X ψ) *ᵥ (tensorOne Y (logReduced Y ψ) *ᵥ ψ))) := by
  unfold modularCommutator
  congr 1
  rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_mul_cycle, Matrix.trace_mul_comm,
    trace_vecMulVec_mul, Matrix.mul_assoc, trace_vecMulVec_mul, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]

theorem modularCommutator_im (X Y : Finset κ) (ψ : Idx d → ℂ) :
    (modularCommutator X Y ψ).im = 0 := by
  rw [modularCommutator_eq, dotProduct_logReduced_comm Y ψ ψ (tensorOne X (logReduced X ψ) *ᵥ ψ),
    dotProduct_logReduced_comm X ψ ψ (tensorOne Y (logReduced Y ψ) *ᵥ ψ), Matrix.star_dotProduct,
    Complex.mul_im, Complex.sub_re, show ∀ z : ℂ, (star z).re = z.re from Complex.conj_re]
  simp

theorem logReduced_eq_sum (X : Finset κ) (ψ : Idx d → ℂ) :
    tensorOne X (logReduced X ψ) *ᵥ ψ =
      ∑ k, (Real.log (eig (idxEquiv X) ψ k) : ℂ) • schmidt (idxEquiv X) ψ k := by
  funext x
  obtain ⟨⟨u, v⟩, rfl⟩ := (idxEquiv X).surjective x
  rw [eq_sum_coef (isONB_eigv (idxEquiv X) ψ) (idxEquiv X) (tensorOne X (logReduced X ψ) *ᵥ ψ) u v,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coef_logReduced, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, schmidt,
    B0031.tensorOf, Equiv.symm_apply_apply]
  ring

theorem modularCommutator_eq_sum (X Y : Finset κ) (ψ : Idx d → ℂ) :
    modularCommutator X Y ψ = -I * ∑ k, ∑ l,
      ((centeredLogEig (idxEquiv X) ψ l - centeredLogEig (idxEquiv X) ψ k : ℝ) : ℂ) *
        (star (schmidt (idxEquiv X) ψ k) ⬝ᵥ
          (tensorOne Y (logReduced Y ψ) *ᵥ schmidt (idxEquiv X) ψ l)) := by
  have h1 := dotProduct_sum_mulVec_sum (tensorOne Y (logReduced Y ψ)) (schmidt (idxEquiv X) ψ)
    (fun _ => (1 : ℂ)) (fun l => (Real.log (eig (idxEquiv X) ψ l) : ℂ))
  have h2 := dotProduct_sum_mulVec_sum (tensorOne Y (logReduced Y ψ)) (schmidt (idxEquiv X) ψ)
    (fun k => (Real.log (eig (idxEquiv X) ψ k) : ℂ)) (fun _ => (1 : ℂ))
  simp only [one_smul, sum_schmidt, ← logReduced_eq_sum] at h1 h2
  rw [modularCommutator_eq, dotProduct_logReduced_comm X ψ ψ, h1, h2, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show star (Real.log (eig (idxEquiv X) ψ k) : ℂ) = Real.log (eig (idxEquiv X) ψ k) from
    Complex.conj_ofReal _, star_one]
  simp only [centeredLogEig]
  push_cast
  ring

end Parties

section Bounds

variable {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℕ}

theorem log_abs_le_of_bound (Y : Finset κ) {ψ : Idx d → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) {L : ℝ}
    (hL : ∀ j, eigval Y ψ j ≠ 0 → -Real.log (eigval Y ψ j) ≤ L) :
    0 ≤ L ∧ ∀ j, |Real.log (eig (idxEquiv Y) ψ j)| ≤ L := by
  have hsum := sum_eig (idxEquiv Y) hψ
  obtain ⟨j₀, -, hj₀⟩ : ∃ j ∈ Finset.univ, eig (idxEquiv Y) ψ j ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rw [hsum]; exact one_ne_zero)
  have hneg : ∀ j, Real.log (eig (idxEquiv Y) ψ j) ≤ 0 := fun j =>
    Real.log_nonpos (eig_nonneg _ ψ j) (eig_le_one _ hψ j)
  have hL0 : 0 ≤ L := by
    have h1 : -Real.log (eig (idxEquiv Y) ψ j₀) ≤ L := hL j₀ hj₀
    have h2 := hneg j₀
    linarith
  refine ⟨hL0, fun j => ?_⟩
  by_cases hj : eig (idxEquiv Y) ψ j = 0
  · rw [hj, Real.log_zero, abs_zero]
    exact hL0
  · rw [abs_of_nonpos (hneg j)]
    exact hL j hj

theorem cross_entropy_le (X Y : Finset κ) {ψ : Idx d → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) {K L : ℝ}
    (hK : LogRatioLE (eig (idxEquiv X) ψ) K) (hL0 : 0 ≤ L)
    (hLabs : ∀ j, |Real.log (eig (idxEquiv Y) ψ j)| ≤ L) (t : ℝ) (ht : K * |t| ≤ 1) :
    ∑ j, -Real.log (eig (idxEquiv Y) ψ j) *
      bornProb (idxEquiv Y) (eigv (idxEquiv Y) ψ) (complexModularFlow (idxEquiv X) ψ (t * I)) j ≤
      entropy Y ψ + t * (modularCommutator X Y ψ).re +
        K ^ 2 * t ^ 2 * (L * Fintype.card (IdxIn d X)) := by
  set G : IdxIn d X → IdxIn d X → ℂ := fun k l => star (schmidt (idxEquiv X) ψ k) ⬝ᵥ
    (tensorOne Y (logReduced Y ψ) *ᵥ schmidt (idxEquiv X) ψ l) with hG
  set ω : IdxIn d X → IdxIn d X → ℝ :=
    fun k l => centeredLogEig (idxEquiv X) ψ l - centeredLogEig (idxEquiv X) ψ k with hω
  have hF : ∀ φ : Idx d → ℂ, ∑ j, -Real.log (eig (idxEquiv Y) ψ j) *
      bornProb (idxEquiv Y) (eigv (idxEquiv Y) ψ) φ j =
      -(star φ ⬝ᵥ (tensorOne Y (logReduced Y ψ) *ᵥ φ)).re := by
    intro φ
    rw [dotProduct_logReduced_self, Complex.ofReal_re, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [bornProb]; ring
  have hE : ∀ k l, star (cexp (↑t * I * ↑(centeredLogEig (idxEquiv X) ψ k))) *
      cexp (↑t * I * ↑(centeredLogEig (idxEquiv X) ψ l)) = cexp (↑(t * ω k l) * I) := by
    intro k l
    have h1 : star (cexp (↑t * I * ↑(centeredLogEig (idxEquiv X) ψ k))) =
        cexp (-(↑t * I * ↑(centeredLogEig (idxEquiv X) ψ k))) := by
      rw [show star (cexp (↑t * I * ↑(centeredLogEig (idxEquiv X) ψ k))) =
          cexp ((starRingEnd ℂ) (↑t * I * ↑(centeredLogEig (idxEquiv X) ψ k))) from
        (Complex.exp_conj _).symm]
      congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [h1, ← Complex.exp_add, hω]
    congr 1
    push_cast
    ring
  have hexp : star (complexModularFlow (idxEquiv X) ψ (t * I)) ⬝ᵥ
      (tensorOne Y (logReduced Y ψ) *ᵥ complexModularFlow (idxEquiv X) ψ (t * I)) =
      ∑ k, ∑ l, cexp (↑(t * ω k l) * I) * G k l := by
    rw [complexModularFlow_eq_sum, dotProduct_sum_mulVec_sum, hG]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [hE k l]
  have h0 : star ψ ⬝ᵥ (tensorOne Y (logReduced Y ψ) *ᵥ ψ) = ∑ k, ∑ l, G k l := by
    have h := dotProduct_sum_mulVec_sum (tensorOne Y (logReduced Y ψ)) (schmidt (idxEquiv X) ψ)
      (fun _ => (1 : ℂ)) (fun _ => (1 : ℂ))
    simp only [one_smul, star_one, one_mul, sum_schmidt] at h
    rw [h, hG]
  have hY : -(star ψ ⬝ᵥ (tensorOne Y (logReduced Y ψ) *ᵥ ψ)).re = entropy Y ψ := by
    rw [← hF ψ, entropy_eq, vnEntropy]
    exact Finset.sum_congr rfl fun j _ => by rw [bornProb, ← eig_eq_sqNorm, Real.negMulLog]; ring
  have hJ : ∑ k, ∑ l, (ω k l : ℂ) * G k l = I * modularCommutator X Y ψ := by
    rw [modularCommutator_eq_sum, hω, hG, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  have hR : ∑ k, ∑ l, G k l * (cexp (↑(t * ω k l) * I) - 1 - ↑(t * ω k l) * I) =
      (∑ k, ∑ l, cexp (↑(t * ω k l) * I) * G k l) - (∑ k, ∑ l, G k l) -
        ↑t * I * ∑ k, ∑ l, (ω k l : ℂ) * G k l := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    push_cast
    ring
  have hsum : ∑ k, ∑ l, cexp (↑(t * ω k l) * I) * G k l =
      (∑ k, ∑ l, G k l * (cexp (↑(t * ω k l) * I) - 1 - ↑(t * ω k l) * I)) +
        star ψ ⬝ᵥ (tensorOne Y (logReduced Y ψ) *ᵥ ψ) - ↑t * modularCommutator X Y ψ := by
    linear_combination (-1 : ℂ) * hR - h0 + (↑t * I) * hJ +
      (↑t * modularCommutator X Y ψ) * Complex.I_mul_I
  have hGb : ∀ k l, ‖G k l‖ ≤ L * (Real.sqrt (eig (idxEquiv X) ψ k) *
      Real.sqrt (eig (idxEquiv X) ψ l)) := by
    intro k l
    have h := norm_dotProduct_logReduced_le Y ψ hL0 hLabs (schmidt (idxEquiv X) ψ k)
      (schmidt (idxEquiv X) ψ l)
    rw [sqNorm_schmidt, sqNorm_schmidt] at h
    rw [hG]
    exact h
  have hterm : ∀ k l, ‖G k l * (cexp (↑(t * ω k l) * I) - 1 - ↑(t * ω k l) * I)‖ ≤
      K ^ 2 * t ^ 2 * (L * (Real.sqrt (eig (idxEquiv X) ψ k) *
        Real.sqrt (eig (idxEquiv X) ψ l))) := by
    intro k l
    by_cases hk : eig (idxEquiv X) ψ k = 0
    · rw [hG]
      simp only [schmidt_eq_zero (idxEquiv X) ψ hk, star_zero, zero_dotProduct, zero_mul,
        norm_zero]
      positivity
    by_cases hl : eig (idxEquiv X) ψ l = 0
    · rw [hG]
      simp only [schmidt_eq_zero (idxEquiv X) ψ hl, Matrix.mulVec_zero, dotProduct_zero,
        zero_mul, norm_zero]
      positivity
    have hωb : |ω k l| ≤ K := by
      have he : ω k l = Real.log (eig (idxEquiv X) ψ l) - Real.log (eig (idxEquiv X) ψ k) := by
        rw [hω]
        simp only [centeredLogEig]
        ring
      rw [he]
      exact abs_sub_le_iff.mpr ⟨hK l k hl hk, hK k l hk hl⟩
    have hx : ‖(↑(t * ω k l) : ℂ) * I‖ = |t * ω k l| := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hx1 : ‖(↑(t * ω k l) : ℂ) * I‖ ≤ 1 := by
      rw [hx, abs_mul]
      calc |t| * |ω k l| ≤ |t| * K := mul_le_mul_of_nonneg_left hωb (abs_nonneg t)
        _ ≤ 1 := by linarith
    have h3 := Complex.norm_exp_sub_one_sub_id_le hx1
    rw [hx] at h3
    have h4 : |t * ω k l| ^ 2 ≤ K ^ 2 * t ^ 2 := by
      rw [sq_abs, mul_pow]
      have h5 := mul_le_mul_of_nonneg_left
        (sq_le_sq' (neg_le_of_abs_le hωb) (le_of_abs_le hωb)) (sq_nonneg t)
      linarith
    rw [norm_mul]
    calc ‖G k l‖ * ‖cexp (↑(t * ω k l) * I) - 1 - ↑(t * ω k l) * I‖
        ≤ L * (Real.sqrt (eig (idxEquiv X) ψ k) * Real.sqrt (eig (idxEquiv X) ψ l)) *
            (K ^ 2 * t ^ 2) := mul_le_mul (hGb k l) (h3.trans h4) (norm_nonneg _) (by positivity)
      _ = K ^ 2 * t ^ 2 * (L * (Real.sqrt (eig (idxEquiv X) ψ k) *
            Real.sqrt (eig (idxEquiv X) ψ l))) := by ring
  have hsq : ∑ k, ∑ l, Real.sqrt (eig (idxEquiv X) ψ k) * Real.sqrt (eig (idxEquiv X) ψ l) ≤
      Fintype.card (IdxIn d X) := by
    rw [← Finset.sum_mul_sum]
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ))
      (fun k => Real.sqrt (eig (idxEquiv X) ψ k))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Real.sq_sqrt (eig_nonneg (idxEquiv X) ψ _), sum_eig (idxEquiv X) hψ] at h
    nlinarith [h]
  have hRn : ‖∑ k, ∑ l, G k l * (cexp (↑(t * ω k l) * I) - 1 - ↑(t * ω k l) * I)‖ ≤
      K ^ 2 * t ^ 2 * (L * Fintype.card (IdxIn d X)) := by
    calc ‖∑ k, ∑ l, G k l * (cexp (↑(t * ω k l) * I) - 1 - ↑(t * ω k l) * I)‖
        ≤ ∑ k, ‖∑ l, G k l * (cexp (↑(t * ω k l) * I) - 1 - ↑(t * ω k l) * I)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k, ∑ l, ‖G k l * (cexp (↑(t * ω k l) * I) - 1 - ↑(t * ω k l) * I)‖ :=
          Finset.sum_le_sum fun k _ => norm_sum_le _ _
      _ ≤ ∑ k, ∑ l, K ^ 2 * t ^ 2 * (L * (Real.sqrt (eig (idxEquiv X) ψ k) *
            Real.sqrt (eig (idxEquiv X) ψ l))) :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => hterm k l
      _ = K ^ 2 * t ^ 2 * L * ∑ k, ∑ l, Real.sqrt (eig (idxEquiv X) ψ k) *
            Real.sqrt (eig (idxEquiv X) ψ l) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          ring
      _ ≤ K ^ 2 * t ^ 2 * L * Fintype.card (IdxIn d X) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = K ^ 2 * t ^ 2 * (L * Fintype.card (IdxIn d X)) := by ring
  rw [hF, hexp, hsum]
  have hre : ((∑ k, ∑ l, G k l * (cexp (↑(t * ω k l) * I) - 1 - ↑(t * ω k l) * I)) +
      star ψ ⬝ᵥ (tensorOne Y (logReduced Y ψ) *ᵥ ψ) - ↑t * modularCommutator X Y ψ).re =
      (∑ k, ∑ l, G k l * (cexp (↑(t * ω k l) * I) - 1 - ↑(t * ω k l) * I)).re +
        (star ψ ⬝ᵥ (tensorOne Y (logReduced Y ψ) *ᵥ ψ)).re - t * (modularCommutator X Y ψ).re := by
    rw [Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul]
  rw [hre]
  have h6 := Complex.abs_re_le_norm
    (∑ k, ∑ l, G k l * (cexp (↑(t * ω k l) * I) - 1 - ↑(t * ω k l) * I))
  have h7 := neg_abs_le
    (∑ k, ∑ l, G k l * (cexp (↑(t * ω k l) * I) - 1 - ↑(t * ω k l) * I)).re
  linarith

theorem null_mass_le (X Y : Finset κ) {ψ : Idx d → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) {K : ℝ}
    (hK : LogRatioLE (eig (idxEquiv X) ψ) K) (t : ℝ) :
    ∑ j ∈ Finset.univ.filter (fun j => eig (idxEquiv Y) ψ j = 0),
      bornProb (idxEquiv Y) (eigv (idxEquiv Y) ψ) (complexModularFlow (idxEquiv X) ψ (t * I)) j ≤
      K ^ 2 * t ^ 2 / 2 := by
  calc ∑ j ∈ Finset.univ.filter (fun j => eig (idxEquiv Y) ψ j = 0),
        bornProb (idxEquiv Y) (eigv (idxEquiv Y) ψ) (complexModularFlow (idxEquiv X) ψ (t * I)) j
      = ∑ j ∈ Finset.univ.filter (fun j => eig (idxEquiv Y) ψ j = 0),
          sqNorm (coef (idxEquiv Y) (eigv (idxEquiv Y) ψ)
            (complexModularFlow (idxEquiv X) ψ (t * I) - ψ) j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [bornProb, coef_sub, coef_eigv_eq_zero (idxEquiv Y) ψ (Finset.mem_filter.mp hj).2,
          sub_zero]
    _ ≤ ∑ j, sqNorm (coef (idxEquiv Y) (eigv (idxEquiv Y) ψ)
          (complexModularFlow (idxEquiv X) ψ (t * I) - ψ) j) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun j _ _ => sqNorm_nonneg _
    _ = sqNorm (complexModularFlow (idxEquiv X) ψ (t * I) - ψ) :=
        sum_sqNorm_coef (isONB_eigv (idxEquiv Y) ψ) (idxEquiv Y) _
    _ ≤ K ^ 2 * t ^ 2 / 2 := sqNorm_complexModularFlow_I_sub_self (idxEquiv X) hψ hK t

theorem theta_pos {K L J : ℝ} {DX DY : ℕ} (hK : 0 < K) (hJ : J ≠ 0)
    (hA : 0 < L * DX + (1 + Real.log DY) / 2) : 0 < theta K L J DX DY :=
  lt_min (lt_min (div_pos (abs_pos.mpr hJ) (by positivity))
    (div_pos (by positivity) (by positivity))) (by positivity)

theorem entropy_drop_of_commutator (X Y : Finset κ) {ψ : Idx d → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    {K L : ℝ} (hKpos : 0 < K) (hK : LogRatioLE (eigval X ψ) K)
    (hL : ∀ j, eigval Y ψ j ≠ 0 → -Real.log (eigval Y ψ j) ≤ L)
    (hJ : (modularCommutator X Y ψ).re ≠ 0) :
    t0 K L (modularCommutator X Y ψ).re (Fintype.card (IdxIn d X)) (Fintype.card (IdxIn d Y)) ≠ 0 ∧
    0 < Delta K L (modularCommutator X Y ψ).re (Fintype.card (IdxIn d X))
      (Fintype.card (IdxIn d Y)) ∧
    shannon (bornProb (idxEquiv Y) (eigv (idxEquiv Y) ψ) (modularFlow (idxEquiv X) ψ
      (t0 K L (modularCommutator X Y ψ).re (Fintype.card (IdxIn d X))
        (Fintype.card (IdxIn d Y))))) ≤
      entropy Y ψ - Delta K L (modularCommutator X Y ψ).re (Fintype.card (IdxIn d X))
        (Fintype.card (IdxIn d Y)) := by
  obtain ⟨hL0, hLabs⟩ := log_abs_le_of_bound Y hψ hL
  have hDY : 0 < Fintype.card (IdxIn d Y) := card_pos_of_unit (idxEquiv Y) hψ
  have hDY1 : (1 : ℝ) ≤ Fintype.card (IdxIn d Y) := by exact_mod_cast hDY
  have hlogDY : 0 ≤ Real.log (Fintype.card (IdxIn d Y)) := Real.log_nonneg hDY1
  have hA : 0 < L * Fintype.card (IdxIn d X) + (1 + Real.log (Fintype.card (IdxIn d Y))) / 2 := by
    have : 0 ≤ L * Fintype.card (IdxIn d X) := mul_nonneg hL0 (Nat.cast_nonneg _)
    linarith
  have hJpos : 0 < |(modularCommutator X Y ψ).re| := abs_pos.mpr hJ
  set θ := theta K L (modularCommutator X Y ψ).re (Fintype.card (IdxIn d X))
    (Fintype.card (IdxIn d Y)) with hθ
  have hθ1 : θ ≤ |(modularCommutator X Y ψ).re| / (4 * K ^ 2 *
      (L * Fintype.card (IdxIn d X) + (1 + Real.log (Fintype.card (IdxIn d Y))) / 2)) := by
    rw [hθ]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hθ2 : θ ≤ (modularCommutator X Y ψ).re ^ 2 / (16 * K ^ 3) := by
    rw [hθ]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hθ3 : θ ≤ 1 / (2 * K) := by
    rw [hθ]
    exact min_le_right _ _
  have hθpos : 0 < θ := by
    rw [hθ]
    exact theta_pos hKpos hJ hA
  have ht₀ : t0 K L (modularCommutator X Y ψ).re (Fintype.card (IdxIn d X))
      (Fintype.card (IdxIn d Y)) = if 0 < (modularCommutator X Y ψ).re then -θ else θ := by
    rw [hθ]
    rfl
  have hdropv : Delta K L (modularCommutator X Y ψ).re (Fintype.card (IdxIn d X))
      (Fintype.card (IdxIn d Y)) = θ * |(modularCommutator X Y ψ).re| / 2 := by
    rw [hθ]
    rfl
  rw [hdropv]
  set t₀ := t0 K L (modularCommutator X Y ψ).re (Fintype.card (IdxIn d X))
    (Fintype.card (IdxIn d Y))
  have hsq : t₀ ^ 2 = θ ^ 2 := by
    rw [ht₀]
    split_ifs <;> ring
  have habs : |t₀| = θ := by
    rw [ht₀]
    split_ifs
    · rw [abs_neg, abs_of_pos hθpos]
    · exact abs_of_pos hθpos
  refine ⟨abs_pos.mp (by rw [habs]; exact hθpos), div_pos (mul_pos hθpos hJpos) two_pos, ?_⟩
  have htJ : t₀ * (modularCommutator X Y ψ).re = -(θ * |(modularCommutator X Y ψ).re|) := by
    rw [ht₀]
    split_ifs with h
    · rw [abs_of_pos h]
      ring
    · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hJ)]
      ring
  have hKθ : K * θ ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left hθ3 hKpos.le
    rw [show K * (1 / (2 * K)) = 1 / 2 by field_simp] at this
    exact this
  have hKt : K * |t₀| ≤ 1 := by
    rw [habs]
    linarith
  rw [← bornProb_complexModularFlow_I]
  have hp0 : ∀ j, 0 ≤ bornProb (idxEquiv Y) (eigv (idxEquiv Y) ψ)
      (complexModularFlow (idxEquiv X) ψ (t₀ * I)) j := fun j => sqNorm_nonneg _
  have hg := gibbs_null (bornProb (idxEquiv Y) (eigv (idxEquiv Y) ψ)
    (complexModularFlow (idxEquiv X) ψ (t₀ * I))) (eig (idxEquiv Y) ψ) hp0
    (sum_bornProb_complexModularFlow (idxEquiv X) (idxEquiv Y) hψ (isONB_eigv (idxEquiv Y) ψ) t₀)
    (eig_nonneg (idxEquiv Y) ψ) (sum_eig (idxEquiv Y) hψ)
  have hF := cross_entropy_le X Y hψ hK hL0 hLabs t₀ hKt
  have hP := null_mass_le X Y hψ hK t₀
  set P := ∑ j ∈ Finset.univ.filter (fun j => eig (idxEquiv Y) ψ j = 0),
    bornProb (idxEquiv Y) (eigv (idxEquiv Y) ψ)
      (complexModularFlow (idxEquiv X) ψ (t₀ * I)) j with hPdef
  have hP0 : 0 ≤ P := by
    rw [hPdef]
    exact Finset.sum_nonneg fun j _ => hp0 j
  have hPθ : P ≤ (K * θ) ^ 2 / 2 := by
    rw [hsq] at hP
    linarith [hP, show K ^ 2 * θ ^ 2 / 2 = (K * θ) ^ 2 / 2 by ring]
  have he1 : (K * θ) ^ 2 / 2 ≤ Real.exp (-1) := by
    have h1 : (K * θ) ^ 2 / 2 ≤ 1 / 8 := by
      have h2 : 0 ≤ K * θ := by positivity
      nlinarith
    have h3 : (1 : ℝ) / 8 ≤ Real.exp (-1) := by
      have := Real.exp_one_lt_d9
      rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
      norm_num
      linarith
    linarith
  have hη1 := negMulLog_mono hP0 hPθ he1
  have hη2 := negMulLog_half_sq_le (mul_pos hKpos hθpos) hKθ
  have hη3 : Real.sqrt ((K * θ) ^ 3) ≤ θ * |(modularCommutator X Y ψ).re| / 4 := by
    have h1 : (K * θ) ^ 3 ≤ (θ * |(modularCommutator X Y ψ).re| / 4) ^ 2 := by
      rw [le_div_iff₀ (by positivity)] at hθ2
      have h2 := mul_le_mul_of_nonneg_left hθ2 (sq_nonneg θ)
      have h3 : (θ * |(modularCommutator X Y ψ).re| / 4) ^ 2 =
          θ ^ 2 * (modularCommutator X Y ψ).re ^ 2 / 16 := by
        rw [div_pow, mul_pow, sq_abs]
        norm_num
      rw [h3]
      linarith
    calc Real.sqrt ((K * θ) ^ 3) ≤ Real.sqrt ((θ * |(modularCommutator X Y ψ).re| / 4) ^ 2) :=
          Real.sqrt_le_sqrt h1
      _ = θ * |(modularCommutator X Y ψ).re| / 4 := Real.sqrt_sq (by positivity)
  have hquad : K ^ 2 * θ ^ 2 * (L * Fintype.card (IdxIn d X) +
      (1 + Real.log (Fintype.card (IdxIn d Y))) / 2) ≤ θ * |(modularCommutator X Y ψ).re| / 4 := by
    rw [le_div_iff₀ (by positivity)] at hθ1
    have h2 := mul_le_mul_of_nonneg_left hθ1 hθpos.le
    linarith
  have hnull : P * (1 + Real.log (Fintype.card (IdxIn d Y))) ≤
      (K * θ) ^ 2 / 2 * (1 + Real.log (Fintype.card (IdxIn d Y))) :=
    mul_le_mul_of_nonneg_right hPθ (by linarith)
  rw [hsq] at hF
  have hfin :
      shannon (bornProb (idxEquiv Y) (eigv (idxEquiv Y) ψ)
        (complexModularFlow (idxEquiv X) ψ (t₀ * I))) ≤
      entropy Y ψ + t₀ * (modularCommutator X Y ψ).re +
        K ^ 2 * θ ^ 2 * (L * Fintype.card (IdxIn d X)) +
        (K * θ) ^ 2 / 2 * (1 + Real.log (Fintype.card (IdxIn d Y))) +
        θ * |(modularCommutator X Y ψ).re| / 4 := by
    linarith
  rw [htJ] at hfin
  linarith

theorem overlap_le_of_modular_commutator : Statements.ModularCommutatorDefeatsSmoothing := by
  intro κ _ _ d ψ X Y K L hψ hKpos hK hL J D t₀ Δ
  refine ⟨modularCommutator_im X Y ψ, fun hJ n σ hσ htr hPX hPY => ?_⟩
  obtain ⟨ht₀, hΔ, hdrop⟩ := entropy_drop_of_commutator X Y hψ hKpos hK hL hJ
  exact overlap_decay (idxEquiv X) (idxEquiv Y) hψ hKpos hK (isONB_eigv (idxEquiv Y) ψ) hΔ ht₀
    hdrop n σ hσ htr (purity_le_of_bound X hσ htr hPX) (purity_le_of_bound Y hσ htr hPY)

end Bounds

end

end B0042
