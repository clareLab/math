module

public import SelbergDefinitions.Artin.MovingFix
public import SelbergOrthogonality.Reflection.Main

@[expose] public section

noncomputable section

open Complex
open scoped ComplexConjugate

namespace Selberg.Reflection.Data

variable {ι : Type*} [DecidableEq ι] (A : Data ι)

def fixF (hS : A.Small) : A.Fix :=
  ⟨A.Dk true (A.fixK hS), A.Dk false (A.fixK hS), A.ball_of_mem (A.fixK_mem hS),
    fun i t => A.fixK_T hS true i t, fun i t => A.fixK_T hS false i t⟩

lemma small_withU (hS : A.Small) {u : Nat.Primes → ℝ} (hu : ∀ p, |u p| ≤ A.κ / (p : ℝ)) :
    (A.withU u hu).Small :=
  ⟨hS.ℓ_big, hS.ℓ_big', hS.η_small1, hS.η_small2, hS.η_small3, hS.κ_small1, hS.κ_small2⟩

def linD (w : Nat.Primes → ℝ) (i : ι) (z : ℂ) : ℂ :=
  ∑' p : Nat.Primes, (w p : ℂ) * A.X.val i p * (p : ℂ) ^ (-(1 / 2 + z))

lemma linD_term_le (w : Nat.Primes → ℝ) (i : ι) {z : ℂ} (hz : A.lo ≤ z.re) (p : Nat.Primes) :
    ‖(w p : ℂ) * A.X.val i p * (p : ℂ) ^ (-(1 / 2 + z))‖ ≤ |w p| * (p : ℝ) ^ (-A.a) := by
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_prime_cpow]
  have h1 : (p : ℝ) ^ (-(1 / 2 + z)).re ≤ (p : ℝ) ^ (-A.a) := by
    apply Real.rpow_le_rpow_of_exponent_le (by linarith [prime_two_le p])
    simp only [Complex.neg_re, Complex.add_re]
    have : A.a ≤ 1 / 2 + z.re := by unfold lo at hz; unfold a; linarith
    norm_num
    linarith
  have h3 := A.X.val_norm i p
  calc |w p| * ‖A.X.val i p‖ * (p : ℝ) ^ (-(1 / 2 + z)).re ≤ |w p| * 1 * (p : ℝ) ^ (-A.a) := by
        gcongr
    _ = _ := by ring

lemma linD_summable {w : Nat.Primes → ℝ} (hw : Summable fun p => |w p| * (p : ℝ) ^ (-A.a))
    (i : ι) {z : ℂ} (hz : A.lo ≤ z.re) :
    Summable fun p : Nat.Primes => ‖(w p : ℂ) * A.X.val i p * (p : ℂ) ^ (-(1 / 2 + z))‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (A.linD_term_le w i hz) hw

lemma linD_le {w : Nat.Primes → ℝ} (hw : Summable fun p => |w p| * (p : ℝ) ^ (-A.a))
    (i : ι) {z : ℂ} (hz : A.lo ≤ z.re) :
    ‖A.linD w i z‖ ≤ ∑' p, |w p| * (p : ℝ) ^ (-A.a) :=
  (norm_tsum_le_tsum_norm (A.linD_summable hw i hz)).trans
    (Summable.tsum_le_tsum (A.linD_term_le w i hz) (A.linD_summable hw i hz) hw)

variable {A}

lemma T_withU_sub (hS : A.Small) {u' : Nat.Primes → ℝ} {hu' : ∀ p, |u' p| ≤ A.κ / (p : ℝ)}
    (hS' : (A.withU u' hu').Small) {Dp Dm : ι → ℝ → ℂ} (h : A.Γ.Ball Dp Dm) {lam : ℝ}
    (hl : ∀ p, |A.u p - u' p| ≤ lam * A.τ p)
    (hw : Summable fun p => |A.u p - u' p| * (p : ℝ) ^ (-A.a)) (i : ι) {z : ℂ}
    (hz : A.lo ≤ z.re) :
    ‖A.T Dp Dm i z - (A.withU u' hu').T Dp Dm i z‖ ≤
      lam * A.CU + ∑' p, |A.u p - u' p| * (p : ℝ) ^ (-A.a) := by
  set A' := A.withU u' hu'
  have hT := A.trace_admissible hS h
  have hT' : A.Admissible (fun p => A.tr Dp Dm p + u' p) := A'.trace_admissible hS' h
  have hs1 : Summable fun p : Nat.Primes => (A.u p : ℂ) * A.X.val i p * (p : ℂ) ^ (-(1 / 2 + z)) :=
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (A.Linterm_bound i hz)
      (A.Zl_summable.mul_left _)).of_norm
  have hs2 : Summable fun p : Nat.Primes => (u' p : ℂ) * A.X.val i p * (p : ℂ) ^ (-(1 / 2 + z)) :=
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (A'.Linterm_bound i hz)
      (A.Zl_summable.mul_left _)).of_norm
  have e : A.T Dp Dm i z - A'.T Dp Dm i z =
      (A.U (A.trace Dp Dm) i z - A.U (fun p => A.tr Dp Dm p + u' p) i z) +
        A.linD (fun p => A.u p - u' p) i z := by
    show (A.U (A.trace Dp Dm) i z + A.Lin i z + A.Int Dp Dm i z) -
      (A.U (fun p => A.tr Dp Dm p + u' p) i z +
        (∑' p : Nat.Primes, (u' p : ℂ) * A.X.val i p * (p : ℂ) ^ (-(1 / 2 + z))) +
        A.Int Dp Dm i z) = _
    have e2 : A.linD (fun p => A.u p - u' p) i z =
        (∑' p : Nat.Primes, (A.u p : ℂ) * A.X.val i p * (p : ℂ) ^ (-(1 / 2 + z))) -
          ∑' p : Nat.Primes, (u' p : ℂ) * A.X.val i p * (p : ℂ) ^ (-(1 / 2 + z)) := by
      rw [← hs1.tsum_sub hs2]
      unfold linD
      congr 1
      funext p
      push_cast
      ring
    rw [e2]
    unfold Lin
    ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ (A.linD_le hw i hz))
  exact A.U_sub_bound hT hT' (fun p => by
    show |A.tr Dp Dm p + A.u p - (A.tr Dp Dm p + u' p)| ≤ _
    rw [add_sub_add_left_eq_sub]; exact hl p) i hz

theorem fixK_dist (hS : A.Small) {u' : Nat.Primes → ℝ} {hu' : ∀ p, |u' p| ≤ A.κ / (p : ℝ)}
    (hS' : (A.withU u' hu').Small) {lam : ℝ} (hl : ∀ p, |A.u p - u' p| ≤ lam * A.τ p)
    (hw : Summable fun p => |A.u p - u' p| * (p : ℝ) ^ (-A.a)) :
    dist (A.fixK hS) ((A.withU u' hu').fixK hS') ≤
      2 * (lam * A.CU + ∑' p, |A.u p - u' p| * (p : ℝ) ^ (-A.a)) := by
  set A' := A.withU u' hu'
  set δ := lam * A.CU + ∑' p, |A.u p - u' p| * (p : ℝ) ^ (-A.a)
  set k := A.fixK hS
  set k' := A'.fixK hS'
  have hk : k ∈ A.Kset := A.fixK_mem hS
  have hk' : k' ∈ A.Kset := A'.fixK_mem hS'
  have hδ0 : 0 ≤ δ := by
    have hl0 : 0 ≤ lam := by
      have h := (abs_nonneg _).trans (hl ⟨2, Nat.prime_two⟩)
      exact nonneg_of_mul_nonneg_left h (A.τ_pos _)
    have := A.CU_nonneg
    have : 0 ≤ ∑' p, |A.u p - u' p| * (p : ℝ) ^ (-A.a) := tsum_nonneg fun p =>
      mul_nonneg (abs_nonneg (A.u p - u' p)) (Real.rpow_nonneg (prime_pos p).le (-A.a))
    positivity
  have h2 : dist (A.Phi hS k') (A'.Phi hS' k') ≤ δ := by
    refine (BoundedContinuousFunction.dist_le hδ0).mpr fun x => ?_
    rw [A.Phi_apply hS hk', A'.Phi_apply hS' hk', Complex.dist_eq]
    unfold phiFun
    have hℓ := A.Γ.ℓ_pos x.1.1 x.2
    show ‖A.T (A.Dk true k') (A.Dk false k') x.1.1 (pt (A.xb x.1.2) x.2) / (A.Γ.ℓ x.1.1 x.2 : ℂ) -
      A'.T (A.Dk true k') (A.Dk false k') x.1.1 (pt (A.xb x.1.2) x.2) /
        (A.Γ.ℓ x.1.1 x.2 : ℂ)‖ ≤ δ
    rw [← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hℓ.le, div_le_iff₀ hℓ]
    have := T_withU_sub hS hS' (A.ball_of_mem hk') hl hw x.1.1
      (z := pt (A.xb x.1.2) x.2) (by simp; exact (A.lo_lt_xb _).le)
    nlinarith [A.Γ.ℓ_one x.1.1 x.2]
  have h1 := A.Phi_lip hS hk hk'
  have e1 : dist k k' = dist (A.Phi hS k) (A'.Phi hS' k') := by
    rw [A.fixK_eq hS, A'.fixK_eq hS']
  have := dist_triangle (A.Phi hS k) (A.Phi hS k') (A'.Phi hS' k')
  linarith

theorem fixF_D_sub (hS : A.Small) {u' : Nat.Primes → ℝ} {hu' : ∀ p, |u' p| ≤ A.κ / (p : ℝ)}
    (hS' : (A.withU u' hu').Small) {lam : ℝ} (hl : ∀ p, |A.u p - u' p| ≤ lam * A.τ p)
    (hw : Summable fun p => |A.u p - u' p| * (p : ℝ) ^ (-A.a)) (i : ι) {z : ℂ}
    (hz : A.lo ≤ z.re) :
    ‖(A.fixF hS).D i z - ((A.withU u' hu').fixF hS').D i z‖ ≤
      2 * (lam * A.CU + ∑' p, |A.u p - u' p| * (p : ℝ) ^ (-A.a)) * A.Γ.ℓ i z.im := by
  set A' := A.withU u' hu'
  set δ := lam * A.CU + ∑' p, |A.u p - u' p| * (p : ℝ) ^ (-A.a)
  set k := A.fixK hS
  set k' := A'.fixK hS'
  have hk : k ∈ A.Kset := A.fixK_mem hS
  have hk' : k' ∈ A.Kset := A'.fixK_mem hS'
  have hd := fixK_dist hS hS' hl hw
  set ε := dist k k'
  have hD : ∀ b j s, ‖A.Dk b k j s - A.Dk b k' j s‖ ≤ ε * A.Γ.ℓ j s := by
    intro b j s
    unfold Dk
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (A.Γ.ℓ_pos j s).le, mul_comm]
    gcongr
    · exact (A.Γ.ℓ_pos j s).le
    · rw [← Complex.dist_eq]; exact BoundedContinuousFunction.dist_coe_le_dist _
  have h1 := A.T_sub_bound hS (A.ball_of_mem hk) (A.ball_of_mem hk') (hD true) (hD false) i hz
  have h2 := T_withU_sub hS hS' (A.ball_of_mem hk') hl hw i hz
  have hℓ := A.Γ.ℓ_one i z.im
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans h2
  show ‖A.T (A.Dk true k) (A.Dk false k) i z - A'.T (A.Dk true k') (A.Dk false k') i z‖ ≤ _
  calc _ = ‖(A.T (A.Dk true k) (A.Dk false k) i z - A.T (A.Dk true k') (A.Dk false k') i z) +
        (A.T (A.Dk true k') (A.Dk false k') i z - A'.T (A.Dk true k') (A.Dk false k') i z)‖ := by
        ring_nf
    _ ≤ ε / 2 * A.Γ.ℓ i z.im + δ := (norm_add_le _ _).trans (add_le_add h1 h2)
    _ ≤ 2 * δ * A.Γ.ℓ i z.im := by nlinarith

end Selberg.Reflection.Data
