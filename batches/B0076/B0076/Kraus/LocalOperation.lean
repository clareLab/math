module

public import B0076.Kraus.Basic
public import B0076.Cost

@[expose] public section

namespace B0076

open Matrix Statements
open scoped Kronecker ComplexOrder
open B0059

theorem ad_kronecker_sqrt_smul {A B A' B' : Type} [Fintype A] [Fintype B] {c d : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d) (C : Matrix A' A ℂ) (D : Matrix B' B ℂ)
    (X : Matrix (A × B) (A × B) ℂ) :
    Ad ((((Real.sqrt c : ℝ) : ℂ) • C) ⊗ₖ (((Real.sqrt d : ℝ) : ℂ) • D)) X =
      ((c * d : ℝ) : ℂ) • Ad (C ⊗ₖ D) X := by
  rw [smul_kronecker, kronecker_smul, ad_sqrt_smul hc, ad_sqrt_smul hd, smul_smul,
    Complex.ofReal_mul, mul_comm]

variable {A B A' B' : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype A'] [Fintype B']

theorem sum_sum_equivFin {M ι κ : Type} [AddCommMonoid M] [Fintype ι] [Fintype κ]
    (f : ι → κ → M) :
    ∑ l, ∑ k, f ((Fintype.equivFin ι).symm l) ((Fintype.equivFin κ).symm k) =
      ∑ l, ∑ k, f l k := by
  rw [Equiv.sum_comp (Fintype.equivFin ι).symm (fun l => ∑ k, f l ((Fintype.equivFin κ).symm k))]
  exact Finset.sum_congr rfl fun l _ => Equiv.sum_comp (Fintype.equivFin κ).symm (f l)

theorem isSignedLO_of_fintype {ι₁ ι₂ κ₁ κ₂ : Type} [Fintype ι₁] [Fintype ι₂]
    [Fintype κ₁]
    [Fintype κ₂] (P : ι₁ → Matrix A' A ℂ) (Q : ι₂ → Matrix A' A ℂ) (R : κ₁ → Matrix B' B ℂ)
    (S : κ₂ → Matrix B' B ℂ) (hPQ : ∑ l, (P l)ᴴ * P l + ∑ l, (Q l)ᴴ * Q l = 1)
    (hRS : ∑ k, (R k)ᴴ * R k + ∑ k, (S k)ᴴ * S k = 1) {G : Map (A × B) (A' × B')}
    (hG : ∀ X, G X = ∑ l, ∑ k, Ad (P l ⊗ₖ R k) X - ∑ l, ∑ k, Ad (P l ⊗ₖ S k) X
      - ∑ l, ∑ k, Ad (Q l ⊗ₖ R k) X + ∑ l, ∑ k, Ad (Q l ⊗ₖ S k) X) :
    IsSignedLO G := by
  refine ⟨_, _, _, _, P ∘ (Fintype.equivFin ι₁).symm, Q ∘ (Fintype.equivFin ι₂).symm,
    R ∘ (Fintype.equivFin κ₁).symm, S ∘ (Fintype.equivFin κ₂).symm, ?_, ?_, fun X => ?_⟩
  · simp only [Function.comp_apply]
    rw [Equiv.sum_comp (Fintype.equivFin ι₁).symm (fun l => (P l)ᴴ * P l),
      Equiv.sum_comp (Fintype.equivFin ι₂).symm (fun l => (Q l)ᴴ * Q l)]
    exact hPQ
  · simp only [Function.comp_apply]
    rw [Equiv.sum_comp (Fintype.equivFin κ₁).symm (fun l => (R l)ᴴ * R l),
      Equiv.sum_comp (Fintype.equivFin κ₂).symm (fun l => (S l)ᴴ * S l)]
    exact hRS
  · simp only [Function.comp_apply]
    rw [sum_sum_equivFin (fun l k => (P l ⊗ₖ R k) * X * (P l ⊗ₖ R k)ᴴ),
      sum_sum_equivFin (fun l k => (P l ⊗ₖ S k) * X * (P l ⊗ₖ S k)ᴴ),
      sum_sum_equivFin (fun l k => (Q l ⊗ₖ R k) * X * (Q l ⊗ₖ R k)ᴴ),
      sum_sum_equivFin (fun l k => (Q l ⊗ₖ S k) * X * (Q l ⊗ₖ S k)ᴴ)]
    exact hG X

theorem sum_sub_sum_sqrt {M E Γ ι : Type} [SMul ℂ M] [AddCommGroup E] [Module ℂ E]
    [Fintype Γ] [Fintype ι] (Φ : M → E)
    (hΦ : ∀ (c : ℝ) (x : M), 0 ≤ c → Φ (((Real.sqrt c : ℝ) : ℂ) • x) = (c : ℂ) • Φ x)
    (C : Γ → M) (w : Γ → ℝ) (F : ι → M) :
    ∑ l, Φ (Sum.elim (fun π => ((Real.sqrt (max (w π) 0) : ℝ) : ℂ) • C π) F l) -
      ∑ l, Φ (Sum.elim (fun π => ((Real.sqrt (max (-w π) 0) : ℝ) : ℂ) • C π) F l) =
      ∑ π, (w π : ℂ) • Φ (C π) := by
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [hΦ _ _ (le_max_right _ _), hΦ _ _ (le_max_right _ _), ← sub_smul, ← Complex.ofReal_sub,
    max_zero_sub_max_neg_zero_eq_self]

theorem sum_gram_sqrt {V W Γ ι : Type} [Fintype V] [Fintype W] [DecidableEq V] [Fintype Γ]
    [Fintype ι] (C : Γ → Matrix W V ℂ) (w : Γ → ℝ) (F : ι → Matrix W V ℂ)
    (hF : ∑ x, (F x)ᴴ * F x = 1 - ∑ π, ((|w π| : ℝ) : ℂ) • ((C π)ᴴ * C π)) :
    ∑ l, (Sum.elim (fun π => ((Real.sqrt (max (w π) 0) : ℝ) : ℂ) • C π)
        (fun x => ((Real.sqrt (1 / 2) : ℝ) : ℂ) • F x) l)ᴴ *
      Sum.elim (fun π => ((Real.sqrt (max (w π) 0) : ℝ) : ℂ) • C π)
        (fun x => ((Real.sqrt (1 / 2) : ℝ) : ℂ) • F x) l +
    ∑ l, (Sum.elim (fun π => ((Real.sqrt (max (-w π) 0) : ℝ) : ℂ) • C π)
        (fun x => ((Real.sqrt (1 / 2) : ℝ) : ℂ) • F x) l)ᴴ *
      Sum.elim (fun π => ((Real.sqrt (max (-w π) 0) : ℝ) : ℂ) • C π)
        (fun x => ((Real.sqrt (1 / 2) : ℝ) : ℂ) • F x) l = 1 := by
  have hh : (0 : ℝ) ≤ 1 / 2 := by norm_num
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, gram_sqrt_smul hh,
    gram_sqrt_smul (le_max_right _ _)]
  have h1 : ∑ π, ((max (w π) 0 : ℝ) : ℂ) • ((C π)ᴴ * C π) +
      ∑ π, ((max (-w π) 0 : ℝ) : ℂ) • ((C π)ᴴ * C π) =
      ∑ π, ((|w π| : ℝ) : ℂ) • ((C π)ᴴ * C π) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [← add_smul, ← Complex.ofReal_add, max_zero_add_max_neg_zero_eq_abs_self]
  have h2 : ∑ x, ((1 / 2 : ℝ) : ℂ) • ((F x)ᴴ * F x) + ∑ x, ((1 / 2 : ℝ) : ℂ) • ((F x)ᴴ * F x) =
      ∑ x, (F x)ᴴ * F x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← add_smul, ← Complex.ofReal_add]
    norm_num
  rw [add_add_add_comm, h1, h2, hF]
  abel

theorem isSignedLO_of_weights [DecidableEq A'] [DecidableEq B'] [Nonempty A']
    [Nonempty B']
    {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (C : Γ → Matrix A' A ℂ) (w : Γ → ℝ)
    (D : Δ → Matrix B' B ℂ) (v : Δ → ℝ)
    (hC : ((1 : Matrix A A ℂ) - ∑ π, ((|w π| : ℝ) : ℂ) • ((C π)ᴴ * C π)).PosSemidef)
    (hD : ((1 : Matrix B B ℂ) - ∑ ρ, ((|v ρ| : ℝ) : ℂ) • ((D ρ)ᴴ * D ρ)).PosSemidef) :
    IsSignedLO fun X => ∑ π, ∑ ρ, ((w π * v ρ : ℝ) : ℂ) • Ad (C π ⊗ₖ D ρ) X := by
  obtain ⟨E, hE⟩ := exists_gram_family_eq (W := A') hC
  obtain ⟨F, hF⟩ := exists_gram_family_eq (W := B') hD
  refine isSignedLO_of_fintype
    (Sum.elim (fun π => ((Real.sqrt (max (w π) 0) : ℝ) : ℂ) • C π)
      (fun x => ((Real.sqrt (1 / 2) : ℝ) : ℂ) • E x))
    (Sum.elim (fun π => ((Real.sqrt (max (-w π) 0) : ℝ) : ℂ) • C π)
      (fun x => ((Real.sqrt (1 / 2) : ℝ) : ℂ) • E x))
    (Sum.elim (fun ρ => ((Real.sqrt (max (v ρ) 0) : ℝ) : ℂ) • D ρ)
      (fun x => ((Real.sqrt (1 / 2) : ℝ) : ℂ) • F x))
    (Sum.elim (fun ρ => ((Real.sqrt (max (-v ρ) 0) : ℝ) : ℂ) • D ρ)
      (fun x => ((Real.sqrt (1 / 2) : ℝ) : ℂ) • F x))
    (sum_gram_sqrt C w E hE) (sum_gram_sqrt D v F hF) fun X => ?_
  have hL := sum_sub_sum_sqrt
    (fun M : Matrix A' A ℂ =>
      ∑ k, Ad (M ⊗ₖ Sum.elim (fun ρ => ((Real.sqrt (max (v ρ) 0) : ℝ) : ℂ) • D ρ)
        (fun x => ((Real.sqrt (1 / 2) : ℝ) : ℂ) • F x) k) X -
      ∑ k, Ad (M ⊗ₖ Sum.elim (fun ρ => ((Real.sqrt (max (-v ρ) 0) : ℝ) : ℂ) • D ρ)
        (fun x => ((Real.sqrt (1 / 2) : ℝ) : ℂ) • F x) k) X)
    (fun c M hc => by
      simp only [smul_kronecker, ad_sqrt_smul hc, ← Finset.smul_sum, ← smul_sub])
    C w (fun x => ((Real.sqrt (1 / 2) : ℝ) : ℂ) • E x)
  have hR : ∀ π, ∑ k, Ad (C π ⊗ₖ Sum.elim (fun ρ => ((Real.sqrt (max (v ρ) 0) : ℝ) : ℂ) • D ρ)
        (fun x => ((Real.sqrt (1 / 2) : ℝ) : ℂ) • F x) k) X -
      ∑ k, Ad (C π ⊗ₖ Sum.elim (fun ρ => ((Real.sqrt (max (-v ρ) 0) : ℝ) : ℂ) • D ρ)
        (fun x => ((Real.sqrt (1 / 2) : ℝ) : ℂ) • F x) k) X =
      ∑ ρ, (v ρ : ℂ) • Ad (C π ⊗ₖ D ρ) X := fun π =>
    sum_sub_sum_sqrt (fun N : Matrix B' B ℂ => Ad (C π ⊗ₖ N) X)
      (fun c N hc => by simp only [kronecker_smul, ad_sqrt_smul hc]) D v
      (fun x => ((Real.sqrt (1 / 2) : ℝ) : ℂ) • F x)
  simp only [Finset.sum_sub_distrib] at hL
  rw [show ∀ a b c d : Matrix (A' × B') (A' × B') ℂ, a - b - c + d = (a - b) - (c - d) from
    fun a b c d => by abel, hL]
  simp only [hR, Finset.smul_sum, smul_smul, Complex.ofReal_mul]

theorem hasDecomposition_ad [DecidableEq A'] [DecidableEq B'] [Nonempty A'] [Nonempty B']
    (w : ℝ) (hw : |w| ≤ 1)
    (C : Matrix A' A ℂ) (D : Matrix B' B ℂ) :
    HasDecomposition IsSignedLO (fun X => (w : ℂ) • Ad (C ⊗ₖ D) X)
      ((trace (Cᴴ * C)).re * (trace (Dᴴ * D)).re) := by
  rcases (trace_gram_re_nonneg C).eq_or_lt with h | hα
  · have hC : C = 0 := eq_zero_of_trace_gram_re C h.symm
    refine (hasDecomposition_zero (le_of_eq (by rw [← h, zero_mul]))).congr fun X => ?_
    show (w : ℂ) • Ad (C ⊗ₖ D) X = 0
    rw [hC, zero_kronecker, ad_zero_left, smul_zero]
  rcases (trace_gram_re_nonneg D).eq_or_lt with h | hβ
  · have hD : D = 0 := eq_zero_of_trace_gram_re D h.symm
    refine (hasDecomposition_zero (le_of_eq (by rw [← h, mul_zero]))).congr fun X => ?_
    show (w : ℂ) • Ad (C ⊗ₖ D) X = 0
    rw [hD, kronecker_zero, ad_zero_left, smul_zero]
  set α := (trace (Cᴴ * C)).re
  set β := (trace (Dᴴ * D)).re
  have hG := isSignedLO_of_weights (Γ := Unit) (Δ := Unit)
    (fun _ => ((Real.sqrt α⁻¹ : ℝ) : ℂ) • C) (fun _ => w)
    (fun _ => ((Real.sqrt β⁻¹ : ℝ) : ℂ) • D) (fun _ => 1) ?_ ?_
  · refine (((hasDecomposition_of_mem hG).smul (α * β)).congr fun X => ?_).mono ?_
    · simp only [Finset.univ_unique, Finset.sum_singleton, mul_one]
      rw [ad_kronecker_sqrt_smul (inv_nonneg.mpr hα.le) (inv_nonneg.mpr hβ.le), smul_smul,
        smul_smul]
      congr 1
      have hα' : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
      have hβ' : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
      push_cast
      field_simp
    · rw [abs_of_pos (mul_pos hα hβ), mul_one]
  · simp only [Finset.univ_unique, Finset.sum_singleton, gram_sqrt_smul (inv_nonneg.mpr hα.le),
      smul_smul, ← Complex.ofReal_mul]
    refine posSemidef_one_sub_smul_gram C (mul_nonneg (abs_nonneg w) (inv_nonneg.mpr hα.le)) ?_
    show |w| * α⁻¹ * α ≤ 1
    rw [mul_assoc, inv_mul_cancel₀ hα.ne', mul_one]
    exact hw
  · simp only [Finset.univ_unique, Finset.sum_singleton, gram_sqrt_smul (inv_nonneg.mpr hβ.le),
      smul_smul, ← Complex.ofReal_mul, abs_one, one_mul]
    refine posSemidef_one_sub_smul_gram D (inv_nonneg.mpr hβ.le) ?_
    show β⁻¹ * β ≤ 1
    rw [inv_mul_cancel₀ hβ.ne']

end B0076
