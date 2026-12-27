module

public import SelbergOrthogonality.ZeroCount.RvM
public import SelbergOrthogonality.TwistContinuation

@[expose] public section

noncomputable section

open Complex Filter Topology Set
open scoped ComplexConjugate
open Selberg.Explicit

namespace Selberg.ZeroCount

structure Completed (a : Coeff) (A : Archimedean) (C : ℝ) (M : ℂ → ℂ) : Prop where
  pos : 0 < C
  diff : Differentiable ℂ M
  growth : QuadraticGrowth M
  series : ∀ s : ℂ, 1 < s.re →
    HasSum (fun n : ℕ => LSeries.term a s n * ((C : ℂ) * A.factor s)) (M s)
  fe : ∀ s : ℂ, M s = A.root * conj (M (1 - conj s))

variable {a : Coeff} {A : Archimedean} {C : ℝ} {M : ℂ → ℂ}

theorem Completed.cont (h : Completed a A C M) : Continuation a A 0 (twistFinitePart A C M) :=
  twistFinitePart_continuation h.pos h.diff h.growth h.series h.fe

theorem Completed.xi_eq (h : Completed a A C M) (s : ℂ) :
    xi A 0 (twistFinitePart A C M) s = (C : ℂ)⁻¹ * M s := by
  have hpos : ∀ z : ℂ, 0 < z.re → xiR A 0 (twistFinitePart A C M) z = (C : ℂ)⁻¹ * M z := by
    intro z hz
    have hf := A.factor_ne hz
    unfold xiR twistFinitePart
    rw [A.reciprocal_eq, pow_zero, one_mul]
    field_simp
  unfold xi
  split_ifs with h0
  · exact hpos s h0
  · have hre : 0 < (1 - conj s).re := by
      simp only [sub_re, one_re, conj_re]; linarith [not_lt.mp h0]
    rw [hpos _ hre, map_mul, map_inv₀, Complex.conj_ofReal, h.fe s]
    ring

theorem Completed.ord (h : Completed a A C M) (s : ℂ) :
    analyticOrderAt (xi A 0 (twistFinitePart A C M)) s = analyticOrderAt M s := by
  have hc : (C : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast h.pos.ne')
  rw [show xi A 0 (twistFinitePart A C M) = (fun _ => (C : ℂ)⁻¹) * M from
    funext fun z => by rw [h.xi_eq]; rfl,
    analyticOrderAt_mul analyticAt_const (h.diff.analyticAt s),
    (analyticAt_const.analyticOrderAt_eq_zero).mpr hc, zero_add]

theorem Completed.ordNat (h : Completed a A C M) (s : ℂ) :
    analyticOrderNatAt (xi A 0 (twistFinitePart A C M)) s = analyticOrderNatAt M s := by
  unfold analyticOrderNatAt
  rw [h.ord]

theorem Completed.zero_iff (h : Completed a A C M) {s : ℂ} (hs : htop A < s.im) :
    M s = 0 ↔ twistFinitePart A C M s = 0 := by
  rw [← xi_zero_iff_im h.cont hs, h.xi_eq]
  have hc : (C : ℂ) ≠ 0 := by exact_mod_cast h.pos.ne'
  simp [hc]

theorem Completed.ord_im (h : Completed a A C M) {s : ℂ} (hs : htop A < s.im) :
    analyticOrderNatAt M s = analyticOrderNatAt (twistFinitePart A C M) s := by
  rw [← h.ordNat, orderNat_xi_im h.cont hs]

theorem zerosIn_congr {f g : ℂ → ℂ} {t₀ U : ℝ}
    (h : ∀ ρ : ℂ, t₀ ≤ ρ.im →
      (f ρ = 0 ↔ g ρ = 0) ∧ analyticOrderNatAt f ρ = analyticOrderNatAt g ρ) :
    zerosIn f t₀ U = zerosIn g t₀ U := by
  classical
  unfold zerosIn
  refine finsum_congr fun ρ => ?_
  rw [finsum_eq_if, finsum_eq_if]
  by_cases ht : t₀ ≤ ρ.im
  · obtain ⟨h1, h2⟩ := h ρ ht
    rw [h2]
    simp only [h1]
  · rw [ite_eq_right fun hh => ht hh.2.1, ite_eq_right fun hh => ht hh.2.1]

theorem Completed.rvm (h : Completed a A C M) (ha : a 1 = 1) (he : GlobalEuler a) :
    ∃ K T₀ : ℝ, ∀ t₀ U : ℝ, T₀ ≤ t₀ → 1 ≤ U → U ≤ t₀ →
      |zerosIn M t₀ U - A.degree / (2 * Real.pi) * U * Real.log t₀| ≤
        K * (U + Real.log t₀) := by
  obtain ⟨K, T₀, hK⟩ := h.cont.rvm ha he
  refine ⟨K, max T₀ (htop A + 1), fun t₀ U ht hU hUt => ?_⟩
  have h1 : htop A < t₀ := by linarith [le_max_right T₀ (htop A + 1)]
  rw [zerosIn_congr (g := twistFinitePart A C M) fun ρ hρ =>
    ⟨h.zero_iff (by linarith), h.ord_im (by linarith)⟩]
  exact hK t₀ U (le_trans (le_max_left _ _) ht) hU hUt

theorem Completed.zero_re (h : Completed a A C M) (he : GlobalEuler a) {s : ℂ} (hs : M s = 0) :
    0 ≤ s.re ∧ s.re ≤ 1 :=
  xi_zero_re h.cont he (by rw [h.xi_eq, hs, mul_zero])

theorem Completed.ne_two (h : Completed a A C M) (he : GlobalEuler a) : M 2 ≠ 0 := fun h2 => by
  have := (h.zero_re he h2).2
  norm_num at this

end Selberg.ZeroCount
