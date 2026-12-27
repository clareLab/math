module

public import SelbergOrthogonality.ZeroCount.RvMComp

@[expose] public section

noncomputable section

open Complex Filter Topology Set
open scoped ComplexConjugate

namespace Selberg.ZeroCount

def conjA (A : Archimedean) : Archimedean where
  Q := A.Q
  hQ := A.hQ
  r := A.r
  weight := A.weight
  shift j := conj (A.shift j)
  hw := A.hw
  hs j := by simpa using A.hs j
  root := conj A.root
  hr := by simpa using A.hr

theorem natCast_cpow_conj (n : ℕ) (s : ℂ) : conj ((n : ℂ) ^ (conj s)) = (n : ℂ) ^ s := by
  have harg : ((n : ℂ)).arg ≠ Real.pi := by
    rw [Complex.natCast_arg]
    exact Real.pi_ne_zero.symm
  rw [Complex.cpow_conj _ _ harg, conj_conj, Complex.conj_natCast]

theorem conjA_factor (A : Archimedean) (s : ℂ) :
    (conjA A).factor s = conj (A.factor (conj s)) := by
  show ((A.Q : ℝ) : ℂ) ^ s * ∏ j : Fin A.r, Complex.Gamma (A.weight j * s + conj (A.shift j)) =
    conj (((A.Q : ℝ) : ℂ) ^ (conj s) * ∏ j : Fin A.r, Complex.Gamma (A.weight j * conj s + A.shift j))
  rw [map_mul, map_prod]
  congr 1
  · have harg : ((A.Q : ℝ) : ℂ).arg ≠ Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg A.hQ.le]
      exact Real.pi_ne_zero.symm
    rw [Complex.cpow_conj _ _ harg, Complex.conj_ofReal, conj_conj]
  · refine Finset.prod_congr rfl fun j _ => ?_
    rw [← Complex.Gamma_conj]
    congr 1
    simp [map_add, map_mul, Complex.conj_ofReal]

def coeffConj (a : Coeff) : Coeff := ⟨fun n => conj (a n), by simp⟩

theorem coeffConj_apply (a : Coeff) (n : ℕ) : coeffConj a n = conj (a n) := rfl

theorem term_conj (a : Coeff) (s : ℂ) (n : ℕ) :
    LSeries.term (coeffConj a) s n = conj (LSeries.term a (conj s) n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, map_div₀, coeffConj_apply,
      natCast_cpow_conj]

theorem coeffConj_one {a : Coeff} (ha : a 1 = 1) : coeffConj a 1 = 1 := by
  rw [coeffConj_apply, ha, map_one]

theorem globalEuler_conj {a : Coeff} (h : GlobalEuler a) : GlobalEuler (coeffConj a) := by
  obtain ⟨θ, K, b, hθ, hK, hb, hrep⟩ := h
  refine ⟨θ, K, fun p j => conj (b p j), hθ, hK, fun p hp j hj => by simpa using hb p hp j hj,
    fun s hs => ?_⟩
  have hs' : 1 < (conj s).re := by simpa using hs
  obtain ⟨hsum, heq⟩ := hrep (conj s) hs'
  have hlt : ∀ i, logTerm (fun p j => conj (b p j)) s i = conj (logTerm b (conj s) i) := by
    intro i
    unfold logTerm
    have e : -conj s = conj (-s) := by simp
    rw [map_mul, map_pow, e, natCast_cpow_conj]
  have hL : LSeries (coeffConj a) s = conj (LSeries a (conj s)) := by
    unfold LSeries
    rw [Complex.conj_tsum]
    exact tsum_congr fun n => term_conj a s n
  refine ⟨?_, ?_⟩
  · rw [show logTerm (fun p j => conj (b p j)) s = fun i => conj (logTerm b (conj s) i) from
      funext hlt]
    exact (Complex.hasSum_conj'.mpr hsum.hasSum).summable
  · rw [hL, heq, ← Complex.exp_conj, Complex.conj_tsum]
    congr 1
    exact tsum_congr fun i => (hlt i).symm

variable {a : Coeff} {A : Archimedean} {C : ℝ} {M : ℂ → ℂ}

theorem Completed.conj (h : Completed a A C M) :
    Completed (coeffConj a) (conjA A) C (fun s => conj (M (conj s))) where
  pos := h.pos
  diff := fun s => differentiableAt_conj_conj_iff.mpr (h.diff _)
  growth := by
    obtain ⟨K, hK, hb⟩ := h.growth
    exact ⟨K, hK, fun z => by simpa using hb (conj z)⟩
  series := fun s hs => by
    have h1 := h.series (conj s) (by simpa using hs)
    rw [← Complex.hasSum_conj'] at h1
    convert h1 using 1
    funext n
    rw [term_conj, conjA_factor, map_mul, map_mul, Complex.conj_ofReal]
  fe := fun s => by
    show conj (M (conj s)) = conj A.root * conj (conj (M (conj (1 - conj s))))
    rw [h.fe (conj s)]
    simp [map_sub]

theorem order_conj {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    analyticOrderAt (fun s => conj (f (conj s))) z = analyticOrderAt f (conj z) := by
  have hcz : Tendsto (fun s : ℂ => conj s) (𝓝 z) (𝓝 (conj z)) :=
    Complex.continuous_conj.tendsto z
  by_cases ht : analyticOrderAt f (conj z) = ⊤
  · rw [ht, analyticOrderAt_eq_top]
    rw [analyticOrderAt_eq_top] at ht
    filter_upwards [hcz.eventually ht] with s hs
    rw [hs, map_zero]
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp ht
    rw [← hn]
    have han : AnalyticAt ℂ (fun s => conj (f (conj s))) z :=
      Differentiable.analyticAt (fun s => differentiableAt_conj_conj_iff.mpr (hf _)) z
    rw [han.analyticOrderAt_eq_natCast]
    obtain ⟨g, hg, hg0, hev⟩ := ((hf.analyticAt (conj z)).analyticOrderAt_eq_natCast).mp hn.symm
    refine ⟨fun s => conj (g (conj s)), ?_, ?_, ?_⟩
    · rw [Complex.analyticAt_iff_eventually_differentiableAt] at hg ⊢
      filter_upwards [hcz.eventually hg] with s hs
      exact differentiableAt_conj_conj_iff.mpr hs
    · rw [map_ne_zero]
      exact hg0
    · filter_upwards [hcz.eventually hev] with s hs
      rw [hs, smul_eq_mul, smul_eq_mul, map_mul, map_pow, map_sub, conj_conj, conj_conj]

theorem orderNat_conj {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    analyticOrderNatAt (fun s => conj (f (conj s))) z = analyticOrderNatAt f (conj z) := by
  unfold analyticOrderNatAt
  rw [order_conj hf]

theorem zerosIn_conj {f : ℂ → ℂ} (hf : Differentiable ℂ f) (t₀ U : ℝ) :
    zerosIn (fun s => conj (f (conj s))) t₀ U = zerosIn f (-(t₀ + U)) U := by
  classical
  unfold zerosIn
  have key : ∀ ρ : ℂ, (∑ᶠ (_ : conj (f (conj ρ)) = 0 ∧ t₀ ≤ ρ.im ∧ ρ.im ≤ t₀ + U),
      (analyticOrderNatAt (fun s => conj (f (conj s))) ρ : ℝ)) =
      (fun w : ℂ => ∑ᶠ (_ : f w = 0 ∧ -(t₀ + U) ≤ w.im ∧ w.im ≤ -(t₀ + U) + U),
        (analyticOrderNatAt f w : ℝ)) (conj ρ) := by
    intro ρ
    have hiff : (conj (f (conj ρ)) = 0 ∧ t₀ ≤ ρ.im ∧ ρ.im ≤ t₀ + U) ↔
        (f (conj ρ) = 0 ∧ -(t₀ + U) ≤ (conj ρ).im ∧ (conj ρ).im ≤ -(t₀ + U) + U) := by
      rw [map_eq_zero, conj_im]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, by linarith, by linarith⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, by linarith, by linarith⟩
    simp only [finsum_eq_if, orderNat_conj hf, hiff]
  rw [finsum_congr key]
  exact finsum_comp_equiv (M := ℝ)
    (f := fun w : ℂ => ∑ᶠ (_ : f w = 0 ∧ -(t₀ + U) ≤ w.im ∧ w.im ≤ -(t₀ + U) + U),
      (analyticOrderNatAt f w : ℝ))
    (⟨fun z => conj z, fun z => conj z, fun z => conj_conj z, fun z => conj_conj z⟩ : ℂ ≃ ℂ)

end Selberg.ZeroCount
