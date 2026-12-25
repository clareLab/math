module

public import B0123.LogQuotient
public import SelbergOrthogonality.DensityUpper.ZeroDisc
public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

@[expose] public section

noncomputable section

namespace B0123

open Complex Filter Topology Metric B0072
open scoped ComplexConjugate

theorem abs_sub_le_of_card_le {θ : ℝ → ℝ} {σ σ₀ : ℝ} (hσ : σ ≤ σ₀)
    (hθ : ContinuousOn θ (Set.Icc σ σ₀)) {S : Set ℝ}
    (hS : ∀ x ∈ Set.Icc σ σ₀, Real.cos (θ x) = 0 → x ∈ S) {N : ℝ}
    (hN : ∀ T : Finset ℝ, (↑T : Set ℝ) ⊆ S → (T.card : ℝ) ≤ N) :
    |θ σ - θ σ₀| ≤ Real.pi * (N + 1) := by
  have hN0 : 0 ≤ N := by simpa using hN ∅ (by simp)
  by_contra hcon
  rw [not_le] at hcon
  set α := min (θ σ) (θ σ₀) with hα
  set β := max (θ σ) (θ σ₀) with hβ
  have hαβ : Real.pi * (N + 1) < β - α := by rwa [hα, hβ, max_sub_min_eq_abs']
  set n := ⌊N⌋₊ with hn
  have hnN : (n : ℝ) ≤ N := Nat.floor_le hN0
  have hNn : N < n + 1 := Nat.lt_floor_add_one N
  set k₀ : ℤ := ⌊(α - Real.pi / 2) / Real.pi⌋ + 1 with hk₀
  have hpi := Real.pi_pos
  set L : ℕ → ℝ := fun i => Real.pi / 2 + ((k₀ + i : ℤ) : ℝ) * Real.pi with hL
  have hk1 : α < Real.pi / 2 + (k₀ : ℝ) * Real.pi := by
    have := Int.lt_floor_add_one ((α - Real.pi / 2) / Real.pi)
    rw [div_lt_iff₀ hpi] at this
    push_cast [hk₀]
    linarith
  have hk2 : Real.pi / 2 + (k₀ : ℝ) * Real.pi ≤ α + Real.pi := by
    have := Int.floor_le ((α - Real.pi / 2) / Real.pi)
    rw [le_div_iff₀ hpi] at this
    push_cast [hk₀]
    linarith
  have hLmem : ∀ i ∈ Finset.range (n + 1), L i ∈ Set.uIcc (θ σ) (θ σ₀) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hi' : (i : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp hi
    rw [Set.uIcc, Set.mem_Icc]
    simp only [hL]
    push_cast
    constructor
    · have : (0 : ℝ) ≤ i * Real.pi := by positivity
      rw [← hα]
      nlinarith
    · rw [← hβ]
      have : (i : ℝ) * Real.pi ≤ n * Real.pi := by gcongr
      nlinarith
  have hivt : ∀ i ∈ Finset.range (n + 1), ∃ x ∈ Set.Icc σ σ₀, θ x = L i := by
    intro i hi
    have h := intermediate_value_uIcc (a := σ) (b := σ₀)
      (by rwa [Set.uIcc_of_le hσ]) (hLmem i hi)
    obtain ⟨x, hx, hxe⟩ := h
    exact ⟨x, by rwa [Set.uIcc_of_le hσ] at hx, hxe⟩
  choose! x hx using hivt
  have hinj : Set.InjOn x (Finset.range (n + 1)) := by
    intro i hi j hj hij
    have h1 := (hx i hi).2
    have h2 := (hx j hj).2
    rw [hij, h2] at h1
    simp only [hL] at h1
    have h3 : ((k₀ + j : ℤ) : ℝ) = ((k₀ + i : ℤ) : ℝ) :=
      mul_right_cancel₀ hpi.ne' (add_left_cancel h1)
    have h4 : (k₀ + j : ℤ) = k₀ + i := by exact_mod_cast h3
    omega
  set T := (Finset.range (n + 1)).image x with hT
  have hcard : T.card = n + 1 := by
    rw [hT, Finset.card_image_of_injOn hinj, Finset.card_range]
  have hsub : (↑T : Set ℝ) ⊆ S := by
    intro y hy
    rw [hT, Finset.coe_image] at hy
    obtain ⟨i, hi, rfl⟩ := hy
    refine hS (x i) (hx i hi).1 ?_
    rw [(hx i hi).2, Real.cos_eq_zero_iff]
    exact ⟨k₀ + i, by simp only [hL]; push_cast; ring⟩
  have := hN T hsub
  rw [hcard] at this
  push_cast at this
  linarith

theorem card_le_of_jensen {f : ℂ → ℂ} {c : ℂ} {r R M : ℝ} (hr : 0 < r) (hrR : r < R)
    (hM : 1 ≤ M) (hf : Differentiable ℂ f) (hfc : f c ≠ 0) (hb : ∀ z ∈ sphere c R, ‖f z‖ ≤ M)
    (T : Finset ℂ) (hT : ∀ z ∈ T, z ∈ closedBall c r ∧ f z = 0) :
    (T.card : ℝ) ≤ Real.log (M / ‖f c‖) / Real.log (R / r) := by
  have hR : 0 < R := hr.trans hrR
  have hJ := AnalyticOnNhd.sum_divisor_le (c := c) (r := r) (R := R) (M := M)
    (by rwa [abs_of_pos hr]) (by rwa [abs_of_pos hr, abs_of_pos hR]) hM
    (fun z _ => hf.analyticAt z) hfc (by rwa [abs_of_pos hR])
  rw [abs_of_pos hr] at hJ
  have han : AnalyticOnNhd ℂ f (closedBall c r) := fun z _ => hf.analyticAt z
  have hfin := (MeromorphicOn.divisor f (closedBall c r)).finiteSupport (isCompact_closedBall c r)
  have hU : AnalyticOnNhd ℂ f Set.univ := fun z _ => hf.analyticAt z
  have hntop : ∀ u, analyticOrderAt f u ≠ ⊤ := fun u =>
    hU.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (Set.mem_univ c)
      (Set.mem_univ u)
      (by rw [(hf.analyticAt c).analyticOrderAt_eq_zero.mpr hfc]; exact ENat.zero_ne_top)
  have hone : ∀ u ∈ T, (1 : ℤ) ≤ MeromorphicOn.divisor f (closedBall c r) u := by
    intro u hu
    rw [Selberg.divisor_eq_orderNat han (hT u hu).1]
    have h0 : analyticOrderAt f u ≠ 0 :=
      analyticOrderAt_ne_zero.mpr ⟨hf.analyticAt u, (hT u hu).2⟩
    have : 1 ≤ analyticOrderNatAt f u := by
      rw [Nat.one_le_iff_ne_zero, analyticOrderNatAt, Ne, ENat.toNat_eq_zero, not_or]
      exact ⟨h0, hntop u⟩
    exact_mod_cast this
  have hnn : ∀ u, (0 : ℤ) ≤ MeromorphicOn.divisor f (closedBall c r) u := fun u => by
    by_cases hu : u ∈ closedBall c r
    · rw [Selberg.divisor_eq_orderNat han hu]
      positivity
    · rw [Function.notMem_support.mp fun h =>
        hu ((MeromorphicOn.divisor f (closedBall c r)).supportWithinDomain h)]
  have hsum : ((T.card : ℤ) : ℝ) ≤
      ((∑ᶠ u, MeromorphicOn.divisor f (closedBall c r) u : ℤ) : ℝ) := by
    norm_cast
    rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset ∪ T) (by
      intro u hu
      simp only [Finset.coe_union, Set.Finite.coe_toFinset]
      exact Or.inl hu)]
    calc (T.card : ℤ) = ∑ u ∈ T, (1 : ℤ) := by simp
      _ ≤ ∑ u ∈ T, MeromorphicOn.divisor f (closedBall c r) u := Finset.sum_le_sum hone
      _ ≤ ∑ u ∈ hfin.toFinset ∪ T, MeromorphicOn.divisor f (closedBall c r) u :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun u _ _ => hnn u
  push_cast at hsum
  exact hsum.trans hJ
theorem differentiable_conj_comp {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    Differentiable ℂ fun z => conj (F (conj z)) := fun z => by
  have h := (hF (conj z)).conj_conj
  rw [Complex.conj_conj] at h
  exact h

theorem abs_im_sub_le_of_jensen {ℓ A B : ℂ → ℂ} {σ₀ C : ℝ} {k : ℕ} (hσ₀ : 2 ≤ σ₀) (hC : 1 ≤ C)
    (hℓ : ContinuousOn ℓ {s | 1 / 2 < s.re}) (hA : Differentiable ℂ A) (hB : Differentiable ℂ B)
    (hid : ∀ s : ℂ, 1 / 2 < s.re → A s = cexp (ℓ s) * B s)
    (hQ : ∀ t : ℝ, 1 / 3 ≤ (cexp (ℓ (σ₀ + t * I))).re)
    (hB0 : ∀ t : ℝ, 1 / 2 ≤ ‖B (σ₀ + t * I)‖)
    (hAb : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 2 * σ₀ → ‖A z‖ ≤ C * (1 + |z.im|) ^ k)
    (hBb : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 2 * σ₀ → ‖B z‖ ≤ C * (1 + |z.im|) ^ k) :
    ∃ D : ℝ, ∀ t σ : ℝ, 1 / 2 < σ → σ ≤ σ₀ →
      |(ℓ (σ + t * I)).im - (ℓ (σ₀ + t * I)).im| ≤ D * Real.log (2 + |t|) + D := by
  set r := σ₀ - 1 / 2 with hr
  have hr0 : 0 < r := by linarith
  have hrR : r < σ₀ := by linarith
  set lr := Real.log (σ₀ / r) with hlr
  have hlr0 : 0 < lr := Real.log_pos (by rw [one_lt_div hr0]; linarith)
  set K₁ := Real.log 12 + 2 * Real.log C + 2 * k * Real.log σ₀ with hK₁
  set K₂ := 2 * (k : ℝ) with hK₂
  have hlogC : 0 ≤ Real.log C := Real.log_nonneg hC
  have hlogσ : 0 ≤ Real.log σ₀ := Real.log_nonneg (by linarith)
  have hK₁0 : 0 ≤ K₁ := by
    have : 0 ≤ Real.log 12 := Real.log_nonneg (by norm_num)
    positivity
  refine ⟨Real.pi * ((K₁ + K₂) / lr + 1), fun t σ hσ hσσ => ?_⟩
  set H : ℂ → ℂ := fun z =>
    (A (z + t * I) * conj (B (conj z + t * I)) + conj (A (conj z + t * I)) * B (z + t * I)) / 2
    with hH
  have hHd : Differentiable ℂ H := by
    have h1 : Differentiable ℂ fun z => conj (B (conj z + t * I)) :=
      differentiable_conj_comp (F := fun w => B (w + t * I)) (hB.comp (by fun_prop))
    have h2 : Differentiable ℂ fun z => conj (A (conj z + t * I)) :=
      differentiable_conj_comp (F := fun w => A (w + t * I)) (hA.comp (by fun_prop))
    have h3 : Differentiable ℂ fun z => A (z + t * I) := hA.comp (by fun_prop)
    have h4 : Differentiable ℂ fun z => B (z + t * I) := hB.comp (by fun_prop)
    exact ((h3.mul h1).add (h2.mul h4)).div_const 2
  have hHreal : ∀ x : ℝ, H x = ((A (x + t * I) * conj (B (x + t * I))).re : ℂ) := by
    intro x
    simp only [hH, Complex.conj_ofReal]
    rw [show conj (A (↑x + ↑t * I)) * B (↑x + ↑t * I) =
      conj (A (↑x + ↑t * I) * conj (B (↑x + ↑t * I))) by simp [mul_comm]]
    rw [Complex.add_conj]
    push_cast
    ring
  have hprod : ∀ x : ℝ, 1 / 2 < x → A (x + t * I) * conj (B (x + t * I)) =
      cexp (ℓ (x + t * I)) * ((‖B (x + t * I)‖ ^ 2 : ℝ) : ℂ) := by
    intro x hx
    rw [hid _ (by simpa using hx), mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hzero : ∀ x : ℝ, 1 / 2 < x → Real.cos (ℓ (x + t * I)).im = 0 → H x = 0 := by
    intro x hx hc
    rw [hHreal, hprod x hx, Complex.re_mul_ofReal, Complex.exp_re, hc, mul_zero, zero_mul,
      ofReal_zero]
  have hHc : ‖H σ₀‖ ≥ 1 / 12 := by
    rw [hHreal, hprod σ₀ (by linarith), Complex.re_mul_ofReal, norm_real, Real.norm_eq_abs]
    have h1 := hQ t
    have h2 := hB0 t
    have h3 : (1 / 2) ^ 2 ≤ ‖B (σ₀ + t * I)‖ ^ 2 := by gcongr
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  set M := C ^ 2 * (1 + |t| + σ₀) ^ (2 * k) with hM
  have hM1 : 1 ≤ M := by
    have : 1 ≤ (1 + |t| + σ₀) ^ (2 * k) := one_le_pow₀ (by linarith [abs_nonneg t])
    have : 1 ≤ C ^ 2 := one_le_pow₀ hC
    nlinarith
  have hsph : ∀ z ∈ sphere (σ₀ : ℂ) σ₀, ‖H z‖ ≤ M := by
    intro z hz
    have hz' : ‖z - σ₀‖ = σ₀ := by simpa [dist_eq_norm] using hz
    have hre : |z.re - σ₀| ≤ σ₀ := by
      have := Complex.abs_re_le_norm (z - σ₀)
      simpa [hz'] using this
    have him : |z.im| ≤ σ₀ := by
      have := Complex.abs_im_le_norm (z - σ₀)
      simpa [hz'] using this
    have hbd : ∀ w : ℂ, w.re = z.re → |w.im| ≤ |t| + σ₀ → ‖A w‖ * ‖B w‖ ≤ M ∧
        ‖A w‖ ≤ C * (1 + |t| + σ₀) ^ k ∧ ‖B w‖ ≤ C * (1 + |t| + σ₀) ^ k := by
      intro w hw hwi
      have h0 : 0 ≤ w.re := by rw [hw]; linarith [(abs_le.mp hre).1]
      have h2 : w.re ≤ 2 * σ₀ := by rw [hw]; linarith [(abs_le.mp hre).2]
      have hp : (1 + |w.im|) ^ k ≤ (1 + |t| + σ₀) ^ k :=
        pow_le_pow_left₀ (by positivity) (by linarith) k
      have hA' := (hAb w h0 h2).trans (mul_le_mul_of_nonneg_left hp (by linarith))
      have hB' := (hBb w h0 h2).trans (mul_le_mul_of_nonneg_left hp (by linarith))
      refine ⟨?_, hA', hB'⟩
      calc ‖A w‖ * ‖B w‖ ≤ (C * (1 + |t| + σ₀) ^ k) * (C * (1 + |t| + σ₀) ^ k) :=
            mul_le_mul hA' hB' (norm_nonneg _) (by positivity)
        _ = M := by rw [hM, mul_comm 2 k, pow_mul]; ring
    have e1 : (z + t * I).re = z.re := by simp
    have e2 : (conj z + t * I).re = z.re := by simp
    have e3 : |(z + t * I).im| ≤ |t| + σ₀ := by
      simp only [add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
      linarith [abs_add_le z.im t]
    have e4 : |(conj z + t * I).im| ≤ |t| + σ₀ := by
      simp only [add_im, conj_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
        add_zero]
      have := abs_add_le (-z.im) t
      rw [abs_neg] at this
      linarith
    obtain ⟨-, hA1, -⟩ := hbd _ e1 e3
    obtain ⟨-, -, hB2⟩ := hbd _ e2 e4
    obtain ⟨-, hA3, -⟩ := hbd _ e2 e4
    obtain ⟨-, -, hB4⟩ := hbd _ e1 e3
    simp only [hH, norm_div, Complex.norm_ofNat]
    have := norm_add_le (A (z + t * I) * conj (B (conj z + t * I)))
      (conj (A (conj z + t * I)) * B (z + t * I))
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj] at this
    have hM' : M = (C * (1 + |t| + σ₀) ^ k) * (C * (1 + |t| + σ₀) ^ k) := by
      rw [hM, mul_comm 2 k, pow_mul]; ring
    have h5 : ‖A (z + t * I)‖ * ‖B (conj z + t * I)‖ ≤ M := by
      rw [hM']; exact mul_le_mul hA1 hB2 (norm_nonneg _) (by positivity)
    have h6 : ‖A (conj z + t * I)‖ * ‖B (z + t * I)‖ ≤ M := by
      rw [hM']; exact mul_le_mul hA3 hB4 (norm_nonneg _) (by positivity)
    linarith
  have hHc0 : H σ₀ ≠ 0 := fun h => by rw [h, norm_zero] at hHc; norm_num at hHc
  set N := Real.log (M / ‖H σ₀‖) / lr with hN
  have hcount : ∀ T : Finset ℝ, (↑T : Set ℝ) ⊆
      {x : ℝ | x ∈ Set.Icc σ σ₀ ∧ H x = 0} → (T.card : ℝ) ≤ N := by
    intro T hT
    have h := card_le_of_jensen (f := H) (c := σ₀) hr0 hrR hM1 hHd hHc0 hsph
      (T.map ⟨((↑) : ℝ → ℂ), Complex.ofReal_injective⟩) (by
        intro z hz
        rw [Finset.mem_map] at hz
        obtain ⟨x, hx, rfl⟩ := hz
        obtain ⟨⟨h1, h2⟩, h3⟩ := hT hx
        refine ⟨?_, h3⟩
        show dist (x : ℂ) σ₀ ≤ r
        rw [dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs,
          abs_of_nonpos (by linarith)]
        linarith)
    rwa [Finset.card_map] at h
  have hθ : ContinuousOn (fun x : ℝ => (ℓ (x + t * I)).im) (Set.Icc σ σ₀) := by
    have hpc : Continuous fun x : ℝ => (x : ℂ) + t * I := by fun_prop
    refine Complex.continuous_im.comp_continuousOn (hℓ.comp hpc.continuousOn ?_)
    intro x hx
    simp only [Set.mem_ofPred_eq, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, add_zero]
    linarith [hx.1]
  have hmain := abs_sub_le_of_card_le hσσ hθ (S := {x : ℝ | x ∈ Set.Icc σ σ₀ ∧ H x = 0})
    (fun x hx hc => ⟨hx, hzero x (by linarith [hx.1]) hc⟩) hcount
  refine hmain.trans ?_
  have hlogM : Real.log (M / ‖H σ₀‖) ≤ K₁ + K₂ * Real.log (2 + |t|) := by
    have hHpos : 0 < ‖H σ₀‖ := norm_pos_iff.mpr hHc0
    have h1 : M / ‖H σ₀‖ ≤ 12 * M := by
      rw [div_le_iff₀ hHpos]
      nlinarith
    have h2 : 1 + |t| + σ₀ ≤ σ₀ * (2 + |t|) := by nlinarith [abs_nonneg t]
    calc Real.log (M / ‖H σ₀‖) ≤ Real.log (12 * M) :=
          Real.log_le_log (by positivity) h1
      _ = Real.log 12 + 2 * Real.log C + (2 * k) * Real.log (1 + |t| + σ₀) := by
          rw [hM, Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity)
            (by positivity), Real.log_pow, Real.log_pow]
          push_cast
          ring
      _ ≤ Real.log 12 + 2 * Real.log C + (2 * k) * (Real.log σ₀ + Real.log (2 + |t|)) := by
          gcongr
          rw [← Real.log_mul (by linarith) (by positivity)]
          exact Real.log_le_log (by positivity) h2
      _ = K₁ + K₂ * Real.log (2 + |t|) := by rw [hK₁, hK₂]; ring
  have hlog2 : 1 / 2 ≤ Real.log (2 + |t|) := by
    have : Real.log 2 ≤ Real.log (2 + |t|) :=
      Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
    have h2 : 1 / 2 < Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    linarith
  have hNle : N ≤ (K₁ + K₂) / lr * Real.log (2 + |t|) + K₁ / lr := by
    rw [hN, div_le_iff₀ hlr0]
    have hk0 : 0 ≤ K₂ := by positivity
    have : 0 ≤ Real.log (2 + |t|) := by linarith
    field_simp
    nlinarith
  have hpi := Real.pi_pos
  calc Real.pi * (N + 1) ≤ Real.pi * ((K₁ + K₂) / lr * Real.log (2 + |t|) + K₁ / lr + 1) := by
        gcongr
    _ ≤ Real.pi * ((K₁ + K₂) / lr + 1) * Real.log (2 + |t|) +
        Real.pi * ((K₁ + K₂) / lr + 1) := by
        have hK : K₁ / lr ≤ (K₁ + K₂) / lr := by
          gcongr
          linarith [show 0 ≤ K₂ by positivity]
        have : 0 ≤ (K₁ + K₂) / lr := by positivity
        nlinarith

end B0123
