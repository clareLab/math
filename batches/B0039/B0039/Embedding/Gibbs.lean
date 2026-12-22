module

public import B0039.Embedding.Uniform
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

namespace B0039

open Topology Filter Set Real

noncomputable section

theorem nonneg_deriv_of_min {g : ℝ → ℝ} {g' : ℝ} (hd : HasDerivAt g g' 0)
    (hmin : ∀ τ ∈ Icc (0 : ℝ) 1, g 0 ≤ g τ) : 0 ≤ g' := by
  by_contra hneg
  push Not at hneg
  have h1 : Tendsto (slope g 0) (𝓝[>] 0) (𝓝 g') :=
    (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
      (nhdsWithin_mono _ fun τ (hτ : 0 < τ) => ne_of_gt hτ)
  have h2 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), slope g 0 τ < 0 := h1.eventually_lt_const hneg
  have h3 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ < 1 :=
    ((continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).eventually_lt_const one_pos
  have h4 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  obtain ⟨τ, ⟨hτ1, hτ2⟩, hτ3⟩ := ((h2.and h3).and h4).exists
  have h5 := hmin τ ⟨le_of_lt hτ3, hτ2.le⟩
  rw [slope_def_field, sub_zero] at hτ1
  have h6 := (div_lt_iff₀ (show (0 : ℝ) < τ from hτ3)).1 hτ1
  linarith

section Gibbs

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]

def zrow (K : ℝ) (D : V → V → ℝ) (x : V) : ℝ := ∑ y, (2 : ℝ) ^ (-K * D x y)

def phi (K : ℝ) (m : ℕ) (D : V → V → ℝ) : ℝ := ∑ x, zrow K D x ^ m

omit [DecidableEq V] in
theorem zrow_pos (K : ℝ) (D : V → V → ℝ) (x : V) : 0 < zrow K D x :=
  Finset.sum_pos (fun _ _ => Real.rpow_pos_of_pos two_pos _) Finset.univ_nonempty

omit [DecidableEq V] [Nonempty V] in
theorem continuous_zrow (K : ℝ) (x : V) : Continuous fun D : V → V → ℝ => zrow K D x :=
  continuous_finsetSum _ fun y _ => continuous_const.rpow
    (continuous_const.mul ((continuous_apply y).comp (continuous_apply x)))
    fun _ => Or.inl two_ne_zero

omit [DecidableEq V] [Nonempty V] in
theorem continuous_phi (K : ℝ) (m : ℕ) : Continuous (phi (V := V) K m) :=
  continuous_finsetSum _ fun x _ => (continuous_zrow K x).pow m

omit [DecidableEq V] [Nonempty V] in
theorem first_order_condition {K : ℝ} (hK : 0 < K) (m : ℕ) {c : V → V → ℝ}
    {Ds : V → V → ℝ} (hDs : Ds ∈ boundedRealizableSet c)
    (hmin : IsMinOn (phi K (m + 1)) (boundedRealizableSet c) Ds)
    {D : V → V → ℝ} (hD : D ∈ boundedRealizableSet c) :
    ∑ x, zrow K Ds x ^ m * ∑ y, (2 : ℝ) ^ (-K * Ds x y) * (D x y - Ds x y) ≤ 0 := by
  let a : V → V → ℝ := fun x y => -K * Ds x y
  let b : V → V → ℝ := fun x y => -K * (D x y - Ds x y)
  let g : ℝ → ℝ := fun τ => ∑ x, (∑ y, (2 : ℝ) ^ (a x y + τ * b x y)) ^ (m + 1)
  have hg : ∀ τ, g τ = phi K (m + 1) (Ds + τ • (D - Ds)) := by
    intro τ
    simp only [g, phi, zrow, a, b, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 1
    ring
  have hseg : ∀ τ ∈ Icc (0 : ℝ) 1, Ds + τ • (D - Ds) ∈ boundedRealizableSet c := by
    intro τ hτ
    have e : Ds + τ • (D - Ds) = (1 - τ) • Ds + τ • D := by
      funext x y
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    rw [e]
    exact convex_boundedRealizableSet c hDs hD (by linarith [hτ.2]) hτ.1 (by ring)
  have hmin' : ∀ τ ∈ Icc (0 : ℝ) 1, g 0 ≤ g τ := by
    intro τ hτ
    rw [hg, hg, zero_smul, add_zero]
    exact isMinOn_iff.1 hmin _ (hseg τ hτ)
  have hinner : ∀ x y, HasDerivAt (fun τ => (2 : ℝ) ^ (a x y + τ * b x y))
      (Real.log 2 * b x y * (2 : ℝ) ^ (a x y)) 0 := by
    intro x y
    have hf : HasDerivAt (fun τ : ℝ => a x y + τ * b x y) (b x y) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (b x y)).const_add (a x y)
    simpa using hf.const_rpow two_pos
  have hrow : ∀ x, HasDerivAt (fun τ => (∑ y, (2 : ℝ) ^ (a x y + τ * b x y)) ^ (m + 1))
      (((m + 1 : ℕ) : ℝ) * (∑ y, (2 : ℝ) ^ (a x y)) ^ m *
        ∑ y, Real.log 2 * b x y * (2 : ℝ) ^ (a x y)) 0 := by
    intro x
    have h1 := (HasDerivAt.fun_sum (u := Finset.univ) fun y _ => hinner x y).fun_pow (m + 1)
    simpa using h1
  have hd : HasDerivAt g (∑ x, ((m + 1 : ℕ) : ℝ) * (∑ y, (2 : ℝ) ^ (a x y)) ^ m *
      ∑ y, Real.log 2 * b x y * (2 : ℝ) ^ (a x y)) 0 :=
    HasDerivAt.fun_sum (u := Finset.univ) fun x _ => hrow x
  have hnn := nonneg_deriv_of_min hd hmin'
  have e : ∑ x, ((m + 1 : ℕ) : ℝ) * (∑ y, (2 : ℝ) ^ (a x y)) ^ m *
      ∑ y, Real.log 2 * b x y * (2 : ℝ) ^ (a x y) =
      -(((m + 1 : ℕ) : ℝ) * K * Real.log 2) *
        ∑ x, zrow K Ds x ^ m * ∑ y, (2 : ℝ) ^ (-K * Ds x y) * (D x y - Ds x y) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [a, b, zrow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [e] at hnn
  have hpos : 0 < ((m + 1 : ℕ) : ℝ) * K * Real.log 2 := by
    have := Real.log_pos one_lt_two
    positivity
  nlinarith

def gibbsLaw (K : ℝ) (m : ℕ) (D : V → V → ℝ) : V × V → ℝ :=
  fun p => zrow K D p.1 ^ m * (2 : ℝ) ^ (-K * D p.1 p.2) / phi K (m + 1) D

omit [DecidableEq V] in
theorem phi_pos (K : ℝ) (m : ℕ) (D : V → V → ℝ) : 0 < phi K m D :=
  Finset.sum_pos (fun x _ => pow_pos (zrow_pos K D x) m) Finset.univ_nonempty

omit [DecidableEq V] [Nonempty V] in
theorem marg_gibbsLaw (K : ℝ) (m : ℕ) (D : V → V → ℝ) (x : V) :
    marg (gibbsLaw K m D) x = zrow K D x ^ (m + 1) / phi K (m + 1) D := by
  simp only [marg, gibbsLaw]
  rw [← Finset.sum_div, ← Finset.mul_sum, pow_succ]
  rfl

omit [DecidableEq V] in
theorem isLaw_gibbsLaw (K : ℝ) (m : ℕ) (D : V → V → ℝ) : IsLaw (gibbsLaw K m D) := by
  refine ⟨fun p => ?_, ?_⟩
  · have := zrow_pos K D p.1
    have := phi_pos K (m + 1) D
    unfold gibbsLaw
    positivity
  · rw [Fintype.sum_prod_type]
    have h := fun x => marg_gibbsLaw K m D x
    unfold marg at h
    simp only [h, ← Finset.sum_div]
    exact div_self (phi_pos K (m + 1) D).ne'

omit [DecidableEq V] in
theorem condLaw_gibbsLaw (K : ℝ) (m : ℕ) (D : V → V → ℝ) (x : V) :
    condLaw (gibbsLaw K m D) x = fun y => (2 : ℝ) ^ (-(K * D x y)) / zrow K D x := by
  funext y
  unfold condLaw
  rw [marg_gibbsLaw]
  unfold gibbsLaw
  have h1 := (zrow_pos K D x).ne'
  have h2 := (phi_pos K (m + 1) D).ne'
  rw [neg_mul]
  field_simp
  ring

omit [DecidableEq V] in
theorem condEntropy_gibbsLaw (K : ℝ) (m : ℕ) (D : V → V → ℝ) :
    condEntropy (gibbsLaw K m D) =
      K * expect (gibbsLaw K m D) D + ∑ x, marg (gibbsLaw K m D) x * logb 2 (zrow K D x) := by
  rw [condEntropy_eq]
  have h : ∀ x, entropy (condLaw (gibbsLaw K m D) x) =
      ∑ y, (2 : ℝ) ^ (-(K * D x y)) / zrow K D x * (K * D x y) + logb 2 (zrow K D x) := by
    intro x
    rw [condLaw_gibbsLaw]
    exact entropy_eq_of_gibbs (fun y => K * D x y) (zrow K D x)
      (by simp only [zrow, neg_mul]) (zrow_pos K D x)
  simp only [h, mul_add, Finset.sum_add_distrib]
  congr 1
  unfold expect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hc := congrFun (condLaw_gibbsLaw K m D x) y
  unfold condLaw at hc
  have hm := (marg_gibbsLaw K m D x)
  have h1 := (zrow_pos K D x).ne'
  have h2 := (phi_pos K (m + 1) D).ne'
  have hmz : marg (gibbsLaw K m D) x ≠ 0 := by
    rw [hm]
    positivity
  rw [← hc]
  field_simp

omit [DecidableEq V] in
theorem entropy_marg_gibbsLaw (K : ℝ) (m : ℕ) (D : V → V → ℝ) :
    entropy (marg (gibbsLaw K m D)) =
      logb 2 (phi K (m + 1) D) -
        (m + 1) * ∑ x, marg (gibbsLaw K m D) x * logb 2 (zrow K D x) := by
  unfold entropy
  have hsum : ∑ x, marg (gibbsLaw K m D) x = 1 := by
    rw [sum_marg]
    exact (isLaw_gibbsLaw K m D).2
  have h : ∀ x, negMulLog (marg (gibbsLaw K m D) x) / log 2 =
      marg (gibbsLaw K m D) x * logb 2 (phi K (m + 1) D) -
        (m + 1) * (marg (gibbsLaw K m D) x * logb 2 (zrow K D x)) := by
    intro x
    have h1 := zrow_pos K D x
    have h2 := phi_pos K (m + 1) D
    rw [marg_gibbsLaw, negMulLog, Real.log_div (pow_pos h1 _).ne' h2.ne', Real.log_pow, logb,
      logb]
    have := (Real.log_pos one_lt_two).ne'
    field_simp
    push_cast
    ring
  simp only [h, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hsum, one_mul]

theorem gibbs_row_bound {C : ℝ} (hCpos : 0 < C) (hC : EntropyEnergyComparison C) (c : V → V → ℝ)
    (hsymm : ∀ x y, c x y = c y x) (hone : ∀ x y, x ≠ y → 1 ≤ c x y) (hdiag : ∀ x, 0 ≤ c x x)
    (hkraft : ∀ x, ∑ y ∈ Finset.univ.erase x, (2 : ℝ) ^ (-c x y) ≤ 1) (m : ℕ)
    {Ds : V → V → ℝ} (hDs : Ds ∈ boundedRealizableSet c)
    (hmin : IsMinOn (phi (4 * C) (m + 1)) (boundedRealizableSet c) Ds) (x : V) :
    logb 2 (zrow (4 * C) Ds x) ≤ 4 * C + logb 2 (Fintype.card V) / (m + 1) := by
  set K := 4 * C with hKdef
  have hK : 0 < K := by positivity
  set μ := gibbsLaw K m Ds with hμdef
  have hμ : IsLaw μ := isLaw_gibbsLaw K m Ds
  have hM : ∀ D ∈ boundedRealizableSet c, expect μ D ≤ expect μ Ds := by
    intro D hD
    have h1 := first_order_condition hK m hDs hmin hD
    have h2 : expect μ D - expect μ Ds =
        (∑ x, zrow K Ds x ^ m * ∑ y, (2 : ℝ) ^ (-K * Ds x y) * (D x y - Ds x y)) /
          phi K (m + 1) Ds := by
      unfold expect
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [μ, gibbsLaw]
      ring
    have h3 : (∑ x, zrow K Ds x ^ m * ∑ y, (2 : ℝ) ^ (-K * Ds x y) * (D x y - Ds x y)) /
        phi K (m + 1) Ds ≤ 0 := div_nonpos_of_nonpos_of_nonneg h1 (phi_pos K (m + 1) Ds).le
    linarith
  have hfd := condEntropy_le_of_expect_le hCpos hC c hsymm hone hdiag hkraft hμ hM
  rw [condEntropy_gibbsLaw] at hfd
  have hL : ∑ x, marg μ x * logb 2 (zrow K Ds x) ≤ K := by
    rw [← hKdef] at hfd
    linarith
  have hHm : entropy (marg μ) ≤ logb 2 (Fintype.card V) := by
    refine entropy_le_logb_card ⟨fun x => marg_nonneg hμ.1 x, ?_⟩
    rw [sum_marg]
    exact hμ.2
  rw [entropy_marg_gibbsLaw] at hHm
  have hN : (m + 1 : ℝ) * logb 2 (zrow K Ds x) ≤ logb 2 (phi K (m + 1) Ds) := by
    have h1 : zrow K Ds x ^ (m + 1) ≤ phi K (m + 1) Ds :=
      Finset.single_le_sum (f := fun x => zrow K Ds x ^ (m + 1))
        (fun x _ => (pow_pos (zrow_pos K Ds x) _).le) (Finset.mem_univ x)
    have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (pow_pos (zrow_pos K Ds x) (m + 1)) h1
    rw [Real.logb_pow] at h2
    push_cast at h2
    exact h2
  have hm1 : (0 : ℝ) < m + 1 := by positivity
  refine le_of_mul_le_mul_left ?_ hm1
  rw [mul_add, mul_div_cancel₀ _ hm1.ne']
  nlinarith

theorem exists_hadamard_map_of_kraft {C : ℝ} (hCpos : 0 < C) (hC : EntropyEnergyComparison C)
    (c : V → V → ℝ)
    (hsymm : ∀ x y, c x y = c y x) (hone : ∀ x y, x ≠ y → 1 ≤ c x y) (hdiag : ∀ x, 0 ≤ c x x)
    (hkraft : ∀ x, ∑ y ∈ Finset.univ.erase x, (2 : ℝ) ^ (-c x y) ≤ 1) :
    ∃ (X : HadamardSpace) (f : V → X), (∀ x y, x ≠ y → dist (f x) (f y) ^ 2 ≤ c x y) ∧
      ∀ x, ∑ y, (2 : ℝ) ^ (-(4 * C) * dist (f x) (f y) ^ 2) ≤ (2 : ℝ) ^ (4 * C) := by
  have hc0 : ∀ x y, x ≠ y → 0 ≤ c x y := fun x y h => by linarith [hone x y h]
  have hcomp : IsCompact (boundedRealizableSet c) := isCompact_boundedRealizableSet c
  have hne : (boundedRealizableSet c).Nonempty := ⟨_, zero_mem_boundedRealizableSet c hc0⟩
  have hmin : ∀ m : ℕ, ∃ Ds ∈ boundedRealizableSet c,
      IsMinOn (phi (4 * C) (m + 1)) (boundedRealizableSet c) Ds :=
    fun m => hcomp.exists_isMinOn hne (continuous_phi _ _).continuousOn
  choose Ds hDs hDsmin using hmin
  obtain ⟨D, hD, φ, hφ, hlim⟩ := hcomp.tendsto_subseq hDs
  have hbound : ∀ x, logb 2 (zrow (4 * C) D x) ≤ 4 * C := by
    intro x
    have hz := ((continuous_zrow (4 * C) x).tendsto D).comp hlim
    have h1 : Tendsto (fun k => logb 2 (zrow (4 * C) (Ds (φ k)) x)) atTop
        (𝓝 (logb 2 (zrow (4 * C) D x))) := by
      have h := ((Real.continuousAt_log (zrow_pos (4 * C) D x).ne').tendsto.comp hz).div_const
        (Real.log 2)
      simpa only [Real.logb, Function.comp_apply] using h
    have h2 : Tendsto (fun k : ℕ => 4 * C + logb 2 (Fintype.card V) / ((φ k : ℝ) + 1)) atTop
        (𝓝 (4 * C + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).atTop_add tendsto_const_nhds))
    have h3 : ∀ k, logb 2 (zrow (4 * C) (Ds (φ k)) x) ≤
        4 * C + logb 2 (Fintype.card V) / ((φ k : ℝ) + 1) := fun k =>
      gibbs_row_bound hCpos hC c hsymm hone hdiag hkraft (φ k) (hDs (φ k)) (hDsmin (φ k)) x
    have h4 := le_of_tendsto_of_tendsto' h1 h2 h3
    rwa [add_zero] at h4
  obtain ⟨X, f, hf⟩ := hD.1
  refine ⟨X, f, fun x y hxy => ?_, fun x => ?_⟩
  · rw [← hf]
    exact hD.2 x y hxy
  · have h := hbound x
    rw [Real.logb_le_iff_le_rpow (by norm_num) (zrow_pos (4 * C) D x)] at h
    simpa only [zrow, hf] using h

end Gibbs

end

end B0039
