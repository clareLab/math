-- Changed for B0159: F has a continuation with any pole order mF (it was 0).
module

public import SelbergOrthogonality.TwistPrimitive.ExplicitFormula
public import SelbergOrthogonality.Factorization
public import SelbergOrthogonality.GlobalLog

@[expose] public section

noncomputable section

open Complex Filter Set Complex.Hadamard
open scoped ComplexConjugate Topology

namespace Selberg.Explicit

theorem tsum_divisor {f : ℂ → ℂ} (hf : Differentiable ℂ f) {H : ℂ → ℂ}
    (hs : Summable (fun p : divisorZeroIndex₀ f univ => H (divisorZeroIndex₀_val p))) :
    HasSum (fun z : ℂ => if z = 0 then 0 else (analyticOrderNatAt f z : ℂ) * H z)
      (∑' p : divisorZeroIndex₀ f univ, H (divisorZeroIndex₀_val p)) := by
  classical
  set S : Set (Σ z : ℂ, Fin (Int.toNat (MeromorphicOn.divisor f univ z))) := {q | q.1 ≠ 0}
  set G : (Σ z : ℂ, Fin (Int.toNat (MeromorphicOn.divisor f univ z))) → ℂ :=
    S.indicator (fun q => H q.1) with hGdef
  have h : HasSum ((fun q : (Σ z : ℂ, Fin (Int.toNat (MeromorphicOn.divisor f univ z))) => H q.1) ∘
      ((↑) : S → _)) (∑' p : divisorZeroIndex₀ f univ, H (divisorZeroIndex₀_val p)) := hs.hasSum
  have hG' : HasSum G (∑' p : divisorZeroIndex₀ f univ, H (divisorZeroIndex₀_val p)) :=
    hasSum_subtype_iff_indicator.1 h
  refine hG'.sigma (fun z => ?_)
  have e : (fun i : Fin (Int.toNat (MeromorphicOn.divisor f univ z)) => G ⟨z, i⟩) =
      fun _ => if z = 0 then 0 else H z := by
    funext i
    by_cases hz : z = 0
    · simp [hGdef, S, hz]
    · simp [hGdef, S, hz]
  have hv : ∑ _i : Fin (Int.toNat (MeromorphicOn.divisor f univ z)),
      (if z = 0 then (0 : ℂ) else H z) =
      if z = 0 then 0 else (analyticOrderNatAt f z : ℂ) * H z := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      divisor_univ_eq_analyticOrderNatAt_int hf z, Int.toNat_natCast]
    by_cases hz : z = 0 <;> simp [hz]
  rw [e, ← hv]
  exact hasSum_fintype _

variable {a b c : Coeff} {A Ab Ac : Archimedean} {mF mb mc : ℕ} {g gb gc : ℂ → ℂ}

theorem prod_relation (hF : Continuation a A mF g) (hb : Continuation b Ab mb gb)
    (hc : Continuation c Ac mc gc) (hbc : a = b * c) (s : ℂ) :
    g s * (s - 1) ^ (mb + mc) = gb s * gc s * (s - 1) ^ mF := by
  have hev : (fun s => g s * (s - 1) ^ (mb + mc)) =ᶠ[𝓝 (2 : ℂ)]
      fun s => gb s * gc s * (s - 1) ^ mF := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with s hs
    have h1 := hF.series s hs
    have h2 := hb.series s hs
    have h3 := hc.series s hs
    have e := ArithmeticFunction.LSeries_mul' h2.summable h3.summable
    have hs1 : s - 1 ≠ 0 := by
      intro h
      rw [sub_eq_zero] at h
      rw [h] at hs
      simp at hs
    rw [← hbc, h1.LSeries_eq, h2.LSeries_eq, h3.LSeries_eq,
      div_eq_iff (pow_ne_zero _ hs1)] at e
    rw [e, pow_add]
    field_simp
  have hA : AnalyticOnNhd ℂ (fun s => g s * (s - 1) ^ (mb + mc)) univ := fun z _ =>
    (hF.entire.mul (by fun_prop)).analyticAt z
  have hB : AnalyticOnNhd ℂ (fun s => gb s * gc s * (s - 1) ^ mF) univ := fun z _ =>
    ((hb.entire.mul hc.entire).mul (by fun_prop)).analyticAt z
  exact congrFun (AnalyticOnNhd.eq_of_eventuallyEq hA hB hev) s

theorem factor_analyticAt (A' : Archimedean) {s : ℂ} (hs : 0 < s.re) :
    AnalyticAt ℂ A'.factor s := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticAt (s := {z : ℂ | 0 < z.re}) (fun z hz => ?_) (hU.mem_nhds hs)
  exact (factor_differentiableAt A' hz).differentiableWithinAt

theorem order_xi_eq {m' : ℕ} {g' : ℂ → ℂ} (hC : Continuation b Ab m' g') {ρ : ℂ}
    (hρ : 0 < ρ.re) : analyticOrderAt (xi Ab m' g') ρ = analyticOrderAt g' ρ := by
  have hev : xi Ab m' g' =ᶠ[𝓝 ρ] (fun s => s ^ m' * Ab.factor s) * g' := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hρ] with z hz
    rw [xi_eq_of_re_pos hz]
    rfl
  rw [analyticOrderAt_congr hev]
  have hP : AnalyticAt ℂ (fun s => s ^ m' * Ab.factor s) ρ :=
    (analyticAt_id.pow m').mul (factor_analyticAt Ab hρ)
  have hρ0 : ρ ≠ 0 := by
    intro h
    rw [h] at hρ
    simp at hρ
  rw [analyticOrderAt_mul hP (hC.entire.analyticAt ρ),
    hP.analyticOrderAt_eq_zero.2 (mul_ne_zero (pow_ne_zero _ hρ0) (factor_ne_zero Ab hρ)),
    zero_add]

theorem order_add (hF : Continuation a A mF g) (hb : Continuation b Ab mb gb)
    (hc : Continuation c Ac mc gc) (hbc : a = b * c) {ρ : ℂ} (hρ : ρ ≠ 1) :
    analyticOrderAt g ρ = analyticOrderAt gb ρ + analyticOrderAt gc ρ := by
  have e : g * (fun s => (s - 1) ^ (mb + mc)) = gb * gc * (fun s => (s - 1) ^ mF) := by
    funext s
    exact prod_relation hF hb hc hbc s
  have hP : AnalyticAt ℂ (fun s : ℂ => (s - 1) ^ (mb + mc)) ρ := by fun_prop
  have hQ : AnalyticAt ℂ (fun s : ℂ => (s - 1) ^ mF) ρ := by fun_prop
  have h1 := analyticOrderAt_mul (hF.entire.analyticAt ρ) hP
  rw [e, analyticOrderAt_mul ((hb.entire.analyticAt ρ).mul (hc.entire.analyticAt ρ)) hQ,
    analyticOrderAt_mul (hb.entire.analyticAt ρ) (hc.entire.analyticAt ρ),
    hP.analyticOrderAt_eq_zero.2 (pow_ne_zero _ (sub_ne_zero.2 hρ)),
    hQ.analyticOrderAt_eq_zero.2 (pow_ne_zero _ (sub_ne_zero.2 hρ)), add_zero, add_zero] at h1
  exact h1.symm

theorem label_add (hF : Continuation a A mF g) (hb : Continuation b Ab mb gb)
    (hc : Continuation c Ac mc gc) (hbc : a = b * c) {ρ : ℂ} (hρ : 0 < ρ.re) (hρ1 : ρ ≠ 1)
    (hfin : analyticOrderAt (xi A mF g) ρ ≠ ⊤) :
    analyticOrderNatAt (xi Ab mb gb) ρ + analyticOrderNatAt (xi Ac mc gc) ρ =
      analyticOrderNatAt (xi A mF g) ρ := by
  have e := order_add hF hb hc hbc hρ1
  rw [← order_xi_eq hF hρ, ← order_xi_eq hb hρ, ← order_xi_eq hc hρ] at e
  rw [e] at hfin
  have hb' : analyticOrderAt (xi Ab mb gb) ρ ≠ ⊤ := fun h => hfin (by rw [h, top_add])
  have hc' : analyticOrderAt (xi Ac mc gc) ρ ≠ ⊤ := fun h => hfin (by rw [h, add_top])
  unfold analyticOrderNatAt
  rw [e, ENat.toNat_add hb' hc']

theorem zero_of_factor (hF : Continuation a A mF g) (hb : Continuation b Ab mb gb)
    (hc : Continuation c Ac mc gc) (hbc : a = b * c) (hEb : GlobalEuler b) {ρ : ℂ}
    (hz : xi Ab mb gb ρ = 0) (h0 : ρ ≠ 0) (h1 : ρ ≠ 1) : xi A mF g ρ = 0 := by
  have hre := xi_zero_re hb hEb hz
  have key : ∀ σ : ℂ, 0 < σ.re → σ.re ≤ 1 → σ ≠ 1 → xi Ab mb gb σ = 0 → xi A mF g σ = 0 := by
    intro σ hσ0 hσ1 hσne hσz
    rw [xi_eq_of_re_pos hσ0] at hσz ⊢
    unfold xiR at hσz ⊢
    have hσ0' : σ ≠ 0 := by
      intro h
      rw [h] at hσ0
      simp at hσ0
    have hgb : gb σ = 0 := by
      rcases mul_eq_zero.1 hσz with h | h
      · exact absurd h (mul_ne_zero (pow_ne_zero _ hσ0') (factor_ne_zero Ab hσ0))
      · exact h
    have hp := prod_relation hF hb hc hbc σ
    rw [hgb, zero_mul, zero_mul] at hp
    have hg : g σ = 0 := by
      rcases mul_eq_zero.1 hp with h | h
      · exact h
      · exact absurd h (pow_ne_zero _ (sub_ne_zero.2 hσne))
    rw [hg, mul_zero]
  rcases hre.1.lt_or_eq with hpos | hzero
  · exact key ρ hpos hre.2 h1 hz
  · have hzr : xi Ab mb gb (1 - conj ρ) = 0 := by
      have e := xi_equation hb ρ
      rw [hz] at e
      have hroot : Ab.root ≠ 0 := by
        rw [← norm_ne_zero_iff, Ab.hr]
        exact one_ne_zero
      rcases mul_eq_zero.1 e.symm with h | h
      · exact absurd h hroot
      · exact (map_eq_zero _).1 h
    have hre1 : (1 - conj ρ).re = 1 := by simp [← hzero]
    have hne1 : 1 - conj ρ ≠ 1 := by
      intro h
      apply h0
      have : conj ρ = 0 := by linear_combination -h
      simpa using this
    have hF1 := key (1 - conj ρ) (by rw [hre1]; norm_num) hre1.le hne1 hzr
    rw [xi_equation hF ρ, hF1, map_zero, mul_zero]

end Selberg.Explicit
