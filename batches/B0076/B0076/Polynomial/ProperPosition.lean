module

public import B0076.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Topology.Algebra.Polynomial

@[expose] public section

namespace B0076

open Polynomial Filter Topology
open scoped ComplexConjugate

def IsProperPosition (a b : ℂ[X]) : Prop := ∀ w : ℂ, 0 < w.im → (a.eval w * conj (b.eval w)).im ≤ 0

theorem nonpos_of_pow_mul_nonpos {t x : ℝ} (ht : 0 < t) (n : ℕ) (h : t ^ n * x ≤ 0) : x ≤ 0 := by
  by_contra hc
  have := mul_pos (pow_pos ht n) (not_le.mp hc)
  linarith

theorem IsProperPosition.im_le_of_factor {a b : ℂ[X]} (hratio : IsProperPosition a b) (ν : ℝ)
    {u : ℂ} (hu : 0 < u.im) {k m : ℕ} {α₀ β₀ : ℂ[X]} (ha : a = (X - C (ν : ℂ)) ^ k * α₀)
    (hb : b = (X - C (ν : ℂ)) ^ m * β₀) :
    (u ^ k * conj u ^ m * (α₀.eval (ν : ℂ) * conj (β₀.eval (ν : ℂ)))).im ≤ 0 := by
  have hl : Continuous fun ε : ℝ => (ν : ℂ) + ε * u :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hcont : Continuous fun ε : ℝ => (u ^ k * conj u ^ m *
      (α₀.eval ((ν : ℂ) + ε * u) * conj (β₀.eval ((ν : ℂ) + ε * u)))).im :=
    Complex.continuous_im.comp (continuous_const.mul ((α₀.continuous.comp hl).mul
      (Complex.continuous_conj.comp (β₀.continuous.comp hl))))
  have hF : ∀ ε : ℝ, 0 < ε → (u ^ k * conj u ^ m *
      (α₀.eval ((ν : ℂ) + ε * u) * conj (β₀.eval ((ν : ℂ) + ε * u)))).im ≤ 0 := by
    intro ε hε
    have hw : 0 < ((ν : ℂ) + ε * u).im := by
      rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul]
      exact mul_pos hε hu
    have h := hratio _ hw
    rw [ha, hb, eval_mul, eval_mul, eval_pow, eval_pow, eval_sub, eval_X, eval_C,
      add_sub_cancel_left] at h
    have e : ((ε : ℂ) * u) ^ k * α₀.eval ((ν : ℂ) + ε * u) *
        conj (((ε : ℂ) * u) ^ m * β₀.eval ((ν : ℂ) + ε * u)) =
        ((ε ^ (k + m) : ℝ) : ℂ) * (u ^ k * conj u ^ m *
          (α₀.eval ((ν : ℂ) + ε * u) * conj (β₀.eval ((ν : ℂ) + ε * u)))) := by
      simp only [map_mul, map_pow, Complex.conj_ofReal]
      push_cast
      ring
    rw [e, Complex.im_ofReal_mul] at h
    exact nonpos_of_pow_mul_nonpos hε _ h
  have hlim := le_of_tendsto ((hcont.tendsto 0).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) fun ε hε => hF ε hε)
  simpa using hlim

theorem IsProperPosition.rootMultiplicity_le {a b : ℂ[X]} (hratio : IsProperPosition a b)
    (ha : a ≠ 0) (hb : b ≠ 0) (har : IsRealPolynomial a) (hbr : IsRealPolynomial b) (ν : ℝ) :
    rootMultiplicity (ν : ℂ) b ≤ rootMultiplicity (ν : ℂ) a + 1 := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨j, hj⟩ : ∃ j, rootMultiplicity (ν : ℂ) b = rootMultiplicity (ν : ℂ) a + j :=
    ⟨_, (Nat.add_sub_cancel' (by omega)).symm⟩
  have hj2 : 2 ≤ j := by omega
  have hνr := isRealPolynomial_X_sub_C (Complex.ofReal_im ν)
  have hαr : IsRealPolynomial (a /ₘ (X - C (ν : ℂ)) ^ rootMultiplicity (ν : ℂ) a) :=
    har.divByMonic (hνr.pow _) ((monic_X_sub_C _).pow _)
  have hβr : IsRealPolynomial (b /ₘ (X - C (ν : ℂ)) ^ rootMultiplicity (ν : ℂ) b) :=
    hbr.divByMonic (hνr.pow _) ((monic_X_sub_C _).pow _)
  have hα₀ := eval_divByMonic_pow_rootMultiplicity_ne_zero (ν : ℂ) ha
  have hβ₀ := eval_divByMonic_pow_rootMultiplicity_ne_zero (ν : ℂ) hb
  rw [hαr.eval_ofReal, Ne, Complex.ofReal_eq_zero] at hα₀
  rw [hβr.eval_ofReal, Ne, Complex.ofReal_eq_zero] at hβ₀
  refine mul_ne_zero hα₀ hβ₀ (eq_zero_of_forall_sin_mul_nonneg hj2 fun θ h0 hπ => ?_)
  have h := hratio.im_le_of_factor ν (im_exp_mul_I_pos h0 hπ)
    (pow_mul_divByMonic_rootMultiplicity_eq a _).symm
    (pow_mul_divByMonic_rootMultiplicity_eq b _).symm
  rw [hαr.eval_ofReal, hβr.eval_ofReal, Complex.conj_ofReal, ← Complex.ofReal_mul,
    exp_pow_mul_conj_pow, Complex.im_mul_ofReal, Complex.exp_ofReal_mul_I_im,
    show (((rootMultiplicity (ν : ℂ) a : ℕ) : ℝ) - ((rootMultiplicity (ν : ℂ) b : ℕ) : ℝ)) * θ =
      -(j * θ) by rw [hj]; push_cast; ring, Real.sin_neg] at h
  linarith

theorem IsProperPosition.re_mul_nonneg {a b : ℂ[X]} (hratio : IsProperPosition a b)
    (har : IsRealPolynomial a) (hbr : IsRealPolynomial b) {ν : ℝ} (hroot : b.IsRoot ν) :
    0 ≤ (a.eval (ν : ℂ) * (b /ₘ (X - C (ν : ℂ))).eval (ν : ℂ)).re := by
  have hb' : b = (X - C (ν : ℂ)) ^ 1 * (b /ₘ (X - C (ν : ℂ))) := by
    rw [pow_one, mul_divByMonic_eq_iff_isRoot.mpr hroot]
  have ha' : a = (X - C (ν : ℂ)) ^ 0 * a := by rw [pow_zero, one_mul]
  have h := hratio.im_le_of_factor ν (u := Complex.I) (by simp) ha' hb'
  have hqr : IsRealPolynomial (b /ₘ (X - C (ν : ℂ))) :=
    hbr.divByMonic (isRealPolynomial_X_sub_C (Complex.ofReal_im ν)) (monic_X_sub_C _)
  rw [har.eval_ofReal, hqr.eval_ofReal, Complex.conj_ofReal, pow_zero, pow_one, one_mul,
    Complex.conj_I, ← Complex.ofReal_mul] at h
  rw [har.eval_ofReal, hqr.eval_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
  simpa using h

theorem eval_eq_eval_reverse_mul_pow (p : ℂ[X]) {x : ℂ} (hx : x ≠ 0) :
    p.eval x = p.reverse.eval x⁻¹ * x ^ p.natDegree := by
  let _ := invertibleOfNonzero hx
  exact (eval₂_reverse_mul_pow (RingHom.id ℂ) x p).symm

theorem IsProperPosition.im_leadingCoeff_le {a b : ℂ[X]} (hratio : IsProperPosition a b) {u : ℂ}
    (hu : 0 < u.im) :
    (a.leadingCoeff * u ^ a.natDegree * conj (b.leadingCoeff * u ^ b.natDegree)).im ≤ 0 := by
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu
  have hl : Continuous fun t : ℝ => (t : ℂ) * u⁻¹ :=
    Complex.continuous_ofReal.mul continuous_const
  have hcont : Continuous fun t : ℝ => (a.reverse.eval ((t : ℂ) * u⁻¹) * u ^ a.natDegree *
      conj (b.reverse.eval ((t : ℂ) * u⁻¹) * u ^ b.natDegree)).im :=
    Complex.continuous_im.comp (((a.reverse.continuous.comp hl).mul continuous_const).mul
      (Complex.continuous_conj.comp ((b.reverse.continuous.comp hl).mul continuous_const)))
  have hF : ∀ t : ℝ, 0 < t → (a.reverse.eval ((t : ℂ) * u⁻¹) * u ^ a.natDegree *
      conj (b.reverse.eval ((t : ℂ) * u⁻¹) * u ^ b.natDegree)).im ≤ 0 := by
    intro t ht
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hx0 : (t : ℂ)⁻¹ * u ≠ 0 := mul_ne_zero (inv_ne_zero ht0) hu0
    have hxim : 0 < ((t : ℂ)⁻¹ * u).im := by
      rw [← Complex.ofReal_inv, Complex.im_ofReal_mul]
      exact mul_pos (inv_pos.mpr ht) hu
    have h := hratio _ hxim
    rw [eval_eq_eval_reverse_mul_pow a hx0, eval_eq_eval_reverse_mul_pow b hx0, mul_inv,
      inv_inv] at h
    have e : a.reverse.eval ((t : ℂ) * u⁻¹) * ((t : ℂ)⁻¹ * u) ^ a.natDegree *
        conj (b.reverse.eval ((t : ℂ) * u⁻¹) * ((t : ℂ)⁻¹ * u) ^ b.natDegree) =
        (((t⁻¹) ^ (a.natDegree + b.natDegree) : ℝ) : ℂ) *
          (a.reverse.eval ((t : ℂ) * u⁻¹) * u ^ a.natDegree *
            conj (b.reverse.eval ((t : ℂ) * u⁻¹) * u ^ b.natDegree)) := by
      simp only [mul_pow, map_mul, map_pow, map_inv₀, Complex.conj_ofReal]
      push_cast
      ring
    rw [e, Complex.im_ofReal_mul] at h
    exact nonpos_of_pow_mul_nonpos (inv_pos.mpr ht) _ h
  have hlim := le_of_tendsto ((hcont.tendsto 0).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) fun t ht => hF t ht)
  simpa [← coeff_zero_eq_eval_zero, coeff_zero_reverse] using hlim

theorem IsProperPosition.natDegree_le {a b : ℂ[X]} (hratio : IsProperPosition a b) (ha : a ≠ 0)
    (hb : b ≠ 0) (har : IsRealPolynomial a) (hbr : IsRealPolynomial b) :
    a.natDegree ≤ b.natDegree + 1 ∧
      (a.natDegree = b.natDegree + 1 → (a.leadingCoeff * b.leadingCoeff).re ≤ 0) := by
  have hA : a.leadingCoeff.re ≠ 0 := fun h => leadingCoeff_ne_zero.mpr ha
    (by rw [har.leadingCoeff_eq, h, Complex.ofReal_zero])
  have hB : b.leadingCoeff.re ≠ 0 := fun h => leadingCoeff_ne_zero.mpr hb
    (by rw [hbr.leadingCoeff_eq, h, Complex.ofReal_zero])
  have key : ∀ θ : ℝ, 0 < θ → θ < Real.pi →
      Real.sin (((a.natDegree : ℝ) - b.natDegree) * θ) *
        (a.leadingCoeff.re * b.leadingCoeff.re) ≤ 0 := by
    intro θ h0 hπ
    have h := hratio.im_leadingCoeff_le (im_exp_mul_I_pos h0 hπ)
    have e : a.leadingCoeff * Complex.exp (θ * Complex.I) ^ a.natDegree *
        conj (b.leadingCoeff * Complex.exp (θ * Complex.I) ^ b.natDegree) =
        Complex.exp (θ * Complex.I) ^ a.natDegree * conj (Complex.exp (θ * Complex.I)) ^
          b.natDegree * ((a.leadingCoeff.re * b.leadingCoeff.re : ℝ) : ℂ) := by
      rw [har.leadingCoeff_eq, hbr.leadingCoeff_eq]
      simp only [map_mul, map_pow, Complex.conj_ofReal, Complex.ofReal_re]
      push_cast
      ring
    rwa [e, exp_pow_mul_conj_pow, Complex.im_mul_ofReal, Complex.exp_ofReal_mul_I_im] at h
  refine ⟨?_, fun hd => ?_⟩
  · by_contra hlt
    rw [not_le] at hlt
    obtain ⟨j, hj⟩ : ∃ j, a.natDegree = b.natDegree + j :=
      ⟨_, (Nat.add_sub_cancel' (by omega)).symm⟩
    refine mul_ne_zero hA hB (neg_eq_zero.mp (eq_zero_of_forall_sin_mul_nonneg
      (show 2 ≤ j by omega) fun θ h0 hπ => ?_))
    have h := key θ h0 hπ
    rw [hj, show (((b.natDegree + j : ℕ) : ℝ) - b.natDegree) * θ = j * θ by push_cast; ring] at h
    linarith
  · have h := key (Real.pi / 2) (by positivity) (by linarith [Real.pi_pos])
    rw [hd, show (((b.natDegree + 1 : ℕ) : ℝ) - b.natDegree) * (Real.pi / 2) = Real.pi / 2 by
      push_cast; ring, Real.sin_pi_div_two, one_mul] at h
    rw [har.leadingCoeff_eq, hbr.leadingCoeff_eq, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact h

theorem eval_divByMonic_eq_zero_of_isRoot {b : ℂ[X]} {ν ν' : ℂ} (hν : b.IsRoot ν)
    (hν' : b.IsRoot ν') (hne : ν' ≠ ν) : (b /ₘ (X - C ν)).eval ν' = 0 := by
  have h := congrArg (eval ν') (mul_divByMonic_eq_iff_isRoot.mpr hν)
  rw [eval_mul, eval_sub, eval_X, eval_C, hν'.eq_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)

theorem eval_divByMonic_ne_zero {b : ℂ[X]} (hb : b ≠ 0) {ν : ℂ} (hν : b.IsRoot ν)
    (h1 : rootMultiplicity ν b ≤ 1) : (b /ₘ (X - C ν)).eval ν ≠ 0 := by
  intro h0
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr h0
  have hdvd : (X - C ν) ^ 2 ∣ b := by
    refine ⟨q, ?_⟩
    conv_lhs => rw [← mul_divByMonic_eq_iff_isRoot.mpr hν]
    rw [hq, pow_two, mul_assoc]
  have := (le_rootMultiplicity_iff hb).mpr hdvd
  omega

theorem eval_divByMonic_mul_sub {b : ℂ[X]} {ν : ℂ} (hν : b.IsRoot ν) (s : ℂ) :
    (b /ₘ (X - C ν)).eval s * (s - ν) = b.eval s := by
  conv_rhs => rw [← mul_divByMonic_eq_iff_isRoot.mpr hν]
  rw [eval_mul, eval_sub, eval_X, eval_C, mul_comm]

theorem eval_derivative_divByMonic {b : ℂ[X]} {ν : ℂ} (hν : b.IsRoot ν) (s : ℂ) :
    (derivative (b /ₘ (X - C ν))).eval s * b.eval s -
      (b /ₘ (X - C ν)).eval s * (derivative b).eval s = -((b /ₘ (X - C ν)).eval s) ^ 2 := by
  obtain ⟨q, hq⟩ : ∃ q, q = b /ₘ (X - C ν) := ⟨_, rfl⟩
  have hb : b = (X - C ν) * q := by
    rw [hq]
    exact (mul_divByMonic_eq_iff_isRoot.mpr hν).symm
  rw [← hq, hb]
  simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
    eval_add, eval_mul, eval_sub, eval_X, eval_C]
  ring

theorem IsProperPosition.representation_of_simple {a b : ℂ[X]} (hratio : IsProperPosition a b)
    (hb : b ≠ 0) (har : IsRealPolynomial a) (hbr : IsRealPolynomial b)
    (hroots : ∀ w, b.IsRoot w → w.im = 0) (hsimple : ∀ w, rootMultiplicity w b ≤ 1) :
    ∃ (κ α : ℝ) (c : ℂ → ℝ), 0 ≤ α ∧ (∀ ν ∈ b.roots.toFinset, 0 ≤ c ν) ∧
      a = C (κ : ℂ) * b - C (α : ℂ) * X * b +
        ∑ ν ∈ b.roots.toFinset, C (c ν : ℂ) * (b /ₘ (X - C ν)) := by
  by_cases ha : a = 0
  · exact ⟨0, 0, 0, le_rfl, fun _ _ => le_rfl, by simp [ha]⟩
  obtain ⟨_, hlc⟩ := hratio.natDegree_le ha hb har hbr
  have hdeg := (hratio.natDegree_le ha hb har hbr).1
  have hQR : b * (a / b) + a % b = a := EuclideanDomain.div_add_mod a b
  have hR : (a % b).degree < b.degree := degree_mod_lt a hb
  have hQr : IsRealPolynomial (a / b) := har.div hbr
  have hQdeg : a / b ≠ 0 → a.natDegree = b.natDegree + (a / b).natDegree := by
    intro hQ0
    have hlt : (a % b).degree < (b * (a / b)).degree := hR.trans_le (degree_le_mul_left b hQ0)
    rw [← natDegree_mul hb hQ0]
    conv_lhs => rw [← hQR]
    exact natDegree_add_eq_left_of_degree_lt hlt
  have hQ1 : (a / b).natDegree ≤ 1 := by
    by_cases hQ0 : a / b = 0
    · rw [hQ0, natDegree_zero]
      exact zero_le_one
    · have := hQdeg hQ0
      omega
  obtain ⟨q₁, hq₁⟩ : ∃ r : ℝ, (a / b).coeff 1 = r := ⟨_, hQr.coeff_eq 1⟩
  obtain ⟨q₀, hq₀⟩ : ∃ r : ℝ, (a / b).coeff 0 = r := ⟨_, hQr.coeff_eq 0⟩
  have hQeq : a / b = C (q₁ : ℂ) * X + C (q₀ : ℂ) := by
    rw [← hq₁, ← hq₀]
    exact eq_X_add_C_of_natDegree_le_one hQ1
  have hq₁0 : q₁ ≤ 0 := by
    by_cases h1 : q₁ = 0
    · exact h1.le
    have h1' : (a / b).coeff 1 ≠ 0 := by rw [hq₁]; exact_mod_cast h1
    have hQ0 : a / b ≠ 0 := fun h => h1' (by rw [h, coeff_zero])
    have hn1 : (a / b).natDegree = 1 := le_antisymm hQ1 (le_natDegree_of_ne_zero h1')
    have hd := hQdeg hQ0
    rw [hn1] at hd
    have hlca : a.leadingCoeff = b.leadingCoeff * (a / b).coeff 1 := by
      have hlt : (a % b).degree < (b * (a / b)).degree :=
        hR.trans_le (degree_le_mul_left b hQ0)
      conv_lhs => rw [← hQR]
      rw [leadingCoeff_add_of_degree_lt' hlt, leadingCoeff_mul]
      congr 1
      rw [leadingCoeff, hn1]
    have h := hlc hd
    have hB : b.leadingCoeff.re ≠ 0 := fun h0 => leadingCoeff_ne_zero.mpr hb
      (by rw [hbr.leadingCoeff_eq, h0, Complex.ofReal_zero])
    rw [hlca, hq₁, hbr.leadingCoeff_eq, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Complex.ofReal_re] at h
    by_contra hc
    have := mul_pos (not_le.mp hc) (mul_self_pos.mpr hB)
    nlinarith
  have hS : ∀ ν ∈ b.roots.toFinset, b.IsRoot ν :=
    fun ν h => isRoot_of_mem_roots (Multiset.mem_toFinset.mp h)
  have hqne : ∀ ν ∈ b.roots.toFinset, (b /ₘ (X - C ν)).eval ν ≠ 0 :=
    fun ν h => eval_divByMonic_ne_zero hb (hS ν h) (hsimple ν)
  have hRν : ∀ ν ∈ b.roots.toFinset, (a % b).eval ν = a.eval ν := by
    intro ν h
    have := congrArg (eval ν) hQR
    rw [eval_add, eval_mul, (hS ν h).eq_zero, zero_mul, zero_add] at this
    exact this
  have hcard : b.roots.toFinset.card = b.natDegree := by
    rw [Multiset.toFinset_card_of_nodup
      (Multiset.nodup_iff_count_le_one.mpr fun w => by rw [count_roots]; exact hsimple w),
      IsAlgClosed.card_roots_eq_natDegree]
  have hRdecomp : a % b = ∑ ν ∈ b.roots.toFinset,
      C ((a % b).eval ν / (b /ₘ (X - C ν)).eval ν) * (b /ₘ (X - C ν)) := by
    rw [← sub_eq_zero]
    by_contra hP
    refine hP (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ b.roots.toFinset
      (fun ν' hν' => ?_) ?_)
    · rw [eval_sub, eval_finsetSum, Finset.sum_eq_single ν']
      · rw [eval_mul, eval_C, div_mul_cancel₀ _ (hqne ν' hν'), sub_self]
      · intro ν hν hne
        rw [eval_mul, eval_divByMonic_eq_zero_of_isRoot (hS ν hν) (hS ν' hν') (Ne.symm hne),
          mul_zero]
      · intro h
        exact absurd hν' h
    · rw [hcard]
      refine natDegree_lt_natDegree hP ((degree_sub_le _ _).trans_lt (max_lt hR ?_))
      refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff
        (bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr hb))).mpr fun ν _ => ?_)
      rw [← smul_eq_C_mul]
      exact (degree_smul_le _ _).trans_lt (degree_divByMonic_lt _ _ hb
        (by rw [degree_X_sub_C]; exact zero_lt_one))
  have hc' : ∀ ν ∈ b.roots.toFinset,
      (a % b).eval ν / (b /ₘ (X - C ν)).eval ν =
        ((((a % b).eval ν / (b /ₘ (X - C ν)).eval ν).re : ℝ) : ℂ) ∧
      0 ≤ ((a % b).eval ν / (b /ₘ (X - C ν)).eval ν).re := by
    intro ν hν
    have hq0 := hqne ν hν
    rw [hRν ν hν]
    obtain ⟨r, rfl⟩ : ∃ r : ℝ, ν = r :=
      ⟨ν.re, Complex.ext rfl (by simp [hroots ν (hS ν hν)])⟩
    have hres := hratio.re_mul_nonneg har hbr (hS _ hν)
    have hqr : IsRealPolynomial (b /ₘ (X - C (r : ℂ))) :=
      hbr.divByMonic (isRealPolynomial_X_sub_C (Complex.ofReal_im r)) (monic_X_sub_C _)
    rw [har.eval_ofReal, hqr.eval_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re] at hres
    rw [hqr.eval_ofReal, Ne, Complex.ofReal_eq_zero] at hq0
    rw [har.eval_ofReal, hqr.eval_ofReal, ← Complex.ofReal_div, Complex.ofReal_re]
    refine ⟨rfl, ?_⟩
    have e : (a.eval (r : ℂ)).re / ((b /ₘ (X - C (r : ℂ))).eval (r : ℂ)).re =
        (a.eval (r : ℂ)).re * ((b /ₘ (X - C (r : ℂ))).eval (r : ℂ)).re /
          ((b /ₘ (X - C (r : ℂ))).eval (r : ℂ)).re ^ 2 := by
      field_simp
    rw [e]
    exact div_nonneg hres (sq_nonneg _)
  refine ⟨q₀, -q₁, fun ν => ((a % b).eval ν / (b /ₘ (X - C ν)).eval ν).re, by linarith,
    fun ν hν => (hc' ν hν).2, ?_⟩
  have hsum : ∑ ν ∈ b.roots.toFinset,
      C ((a % b).eval ν / (b /ₘ (X - C ν)).eval ν) * (b /ₘ (X - C ν)) =
      ∑ ν ∈ b.roots.toFinset,
        C ((((a % b).eval ν / (b /ₘ (X - C ν)).eval ν).re : ℝ) : ℂ) * (b /ₘ (X - C ν)) :=
    Finset.sum_congr rfl fun ν hν => by rw [← (hc' ν hν).1]
  conv_lhs => rw [← hQR, hRdecomp, hQeq, hsum]
  rw [Complex.ofReal_neg, map_neg]
  ring

theorem IsProperPosition.representation {a b : ℂ[X]} (hratio : IsProperPosition a b) (hb : b ≠ 0)
    (har : IsRealPolynomial a) (hbr : IsRealPolynomial b) (hroots : ∀ w, b.IsRoot w → w.im = 0) :
    ∃ (κ α : ℝ) (c : ℂ → ℝ), 0 ≤ α ∧ (∀ ν ∈ b.roots.toFinset, 0 ≤ c ν) ∧
      a = C (κ : ℂ) * b - C (α : ℂ) * X * b +
        ∑ ν ∈ b.roots.toFinset, C (c ν : ℂ) * (b /ₘ (X - C ν)) := by
  by_cases ha : a = 0
  · exact ⟨0, 0, 0, le_rfl, fun _ _ => le_rfl, by simp [ha]⟩
  have hS : ∀ ν ∈ b.roots.toFinset, b.IsRoot ν :=
    fun ν h => isRoot_of_mem_roots (Multiset.mem_toFinset.mp h)
  have hSim : ∀ ν ∈ b.roots.toFinset, ν.im = 0 := fun ν h => hroots ν (hS ν h)
  obtain ⟨q, hqdef⟩ : ∃ q : ℂ[X],
      q = ∏ ν ∈ b.roots.toFinset, (X - C ν) ^ (rootMultiplicity ν b - 1) := ⟨_, rfl⟩
  obtain ⟨p, hpdef⟩ : ∃ p : ℂ[X], p = ∏ ν ∈ b.roots.toFinset, (X - C ν) := ⟨_, rfl⟩
  have hqm : q.Monic := by
    rw [hqdef]
    exact monic_prod_of_monic _ _ fun ν _ => (monic_X_sub_C ν).pow _
  have hpm : p.Monic := by
    rw [hpdef]
    exact monic_prod_of_monic _ _ fun ν _ => monic_X_sub_C ν
  have hqr : IsRealPolynomial q := by
    rw [hqdef]
    exact IsRealPolynomial.prod _ fun ν h => (isRealPolynomial_X_sub_C (hSim ν h)).pow _
  have hpr : IsRealPolynomial p := by
    rw [hpdef]
    exact IsRealPolynomial.prod _ fun ν h => isRealPolynomial_X_sub_C (hSim ν h)
  have hlc0 : b.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hb
  obtain ⟨bt, hbtdef⟩ : ∃ bt : ℂ[X], bt = C b.leadingCoeff * p := ⟨_, rfl⟩
  have hbt0 : bt ≠ 0 := by
    rw [hbtdef]
    exact mul_ne_zero (C_ne_zero.mpr hlc0) hpm.ne_zero
  have hbtr : IsRealPolynomial bt := by
    rw [hbtdef]
    exact (isRealPolynomial_C_of_im (hbr.coeff_im _)).mul hpr
  have hbq : b = q * bt := by
    conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := b)
      IsAlgClosed.card_roots_eq_natDegree, Finset.prod_multiset_map_count]
    rw [hqdef, hbtdef, hpdef, mul_left_comm, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun ν hν => ?_
    rw [count_roots, pow_sub_one_mul ((rootMultiplicity_pos hb).mpr (hS ν hν)).ne']
  have hdvd : q ∣ a := by
    rw [hqdef]
    refine Finset.prod_dvd_of_coprime (fun x _ y _ hxy => ?_) fun ν hν => ?_
    · have h : IsCoprime (X - C x) (X - C y) :=
        pairwise_coprime_X_sub_C (s := id) Function.injective_id hxy
      exact h.pow
    · obtain ⟨r, rfl⟩ : ∃ r : ℝ, ν = r := ⟨ν.re, Complex.ext rfl (by simp [hSim ν hν])⟩
      have := hratio.rootMultiplicity_le ha hb har hbr r
      exact (le_rootMultiplicity_iff ha).mp (by omega)
  have hat : a = q * (a /ₘ q) := by
    have h := modByMonic_add_div a q
    rwa [(modByMonic_eq_zero_iff_dvd hqm).mpr hdvd, zero_add, eq_comm] at h
  have hatr : IsRealPolynomial (a /ₘ q) := har.divByMonic hqr hqm
  have hbtroots : bt.roots = b.roots.toFinset.val := by
    rw [hbtdef, roots_C_mul _ hlc0, hpdef, roots_prod_X_sub_C]
  have hbtS : bt.roots.toFinset = b.roots.toFinset := by
    rw [hbtroots, Finset.val_toFinset]
  have hbtmem : ∀ w, bt.IsRoot w → w ∈ b.roots.toFinset := by
    intro w h
    have := (mem_roots hbt0).mpr h
    rwa [hbtroots] at this
  have hbtsimple : ∀ w, rootMultiplicity w bt ≤ 1 := by
    intro w
    rw [← count_roots, hbtroots]
    exact Multiset.nodup_iff_count_le_one.mp b.roots.toFinset.nodup w
  have hratio' : IsProperPosition (a /ₘ q) bt := by
    intro w hw
    have h := hratio w hw
    have hq0 : q.eval w ≠ 0 := by
      rw [hqdef, eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun ν hν => ?_
      rw [eval_pow]
      refine pow_ne_zero _ ?_
      rw [eval_sub, eval_X, eval_C, sub_ne_zero]
      intro h'
      rw [h', hSim ν hν] at hw
      exact lt_irrefl _ hw
    rw [hat, hbq, eval_mul, eval_mul, map_mul] at h
    have e : q.eval w * (a /ₘ q).eval w * (conj (q.eval w) * conj (bt.eval w)) =
        ((Complex.normSq (q.eval w) : ℝ) : ℂ) * ((a /ₘ q).eval w * conj (bt.eval w)) := by
      rw [← Complex.mul_conj]
      ring
    rw [e, Complex.im_ofReal_mul] at h
    exact nonpos_of_pow_mul_nonpos (Complex.normSq_pos.mpr hq0) 1 (by rwa [pow_one])
  obtain ⟨κ, α, c, hα, hc, hrep⟩ := hratio'.representation_of_simple hbt0 hatr hbtr
    (fun w h => hSim w (hbtmem w h)) hbtsimple
  rw [hbtS] at hc hrep
  have hquot : ∀ ν ∈ b.roots.toFinset, b /ₘ (X - C ν) = q * (bt /ₘ (X - C ν)) := by
    intro ν hν
    have hroot : bt.IsRoot ν := by
      rw [← mem_roots hbt0, hbtroots]
      exact hν
    have hbt' := (mul_divByMonic_eq_iff_isRoot.mpr hroot).symm
    conv_lhs => rw [hbq, hbt']
    rw [mul_left_comm, mul_divByMonic_cancel_left _ (monic_X_sub_C ν)]
  have hsum : ∑ ν ∈ b.roots.toFinset, C (c ν : ℂ) * (b /ₘ (X - C ν)) =
      ∑ ν ∈ b.roots.toFinset, C (c ν : ℂ) * (q * (bt /ₘ (X - C ν))) :=
    Finset.sum_congr rfl fun ν hν => by rw [hquot ν hν]
  refine ⟨κ, α, c, hα, hc, ?_⟩
  have hb2 : C (κ : ℂ) * b - C (α : ℂ) * X * b = q * (C (κ : ℂ) * bt - C (α : ℂ) * X * bt) := by
    rw [hbq]
    ring
  rw [hsum, hb2]
  conv_lhs => rw [hat, hrep]
  rw [mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun ν _ => by ring

end B0076
