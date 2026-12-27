module

public import B0098.Matrix.Smoothing

@[expose] public section

namespace B0098

open Matrix Statements
open scoped ComplexOrder MatrixOrder

noncomputable def clip (a x : ℝ) : ℝ := if x ≤ a then 1 else Real.sqrt (a / x)

theorem clip_nonneg (a x : ℝ) : 0 ≤ clip a x := by
  unfold clip
  split_ifs
  · exact zero_le_one
  · exact Real.sqrt_nonneg _

theorem clip_le_one {a : ℝ} (ha : 0 ≤ a) (x : ℝ) : clip a x ≤ 1 := by
  unfold clip
  split_ifs with h
  · exact le_rfl
  · replace h : a < x := not_le.mp h
    have hx : 0 < x := ha.trans_lt h
    calc Real.sqrt (a / x) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt ((div_le_one hx).mpr h.le)
      _ = 1 := Real.sqrt_one

theorem clip_mul_mul {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    clip a x * x * clip a x = min x a := by
  unfold clip
  split_ifs with h
  · rw [one_mul, mul_one, min_eq_left h]
  · replace h : a < x := not_le.mp h
    have hx' : 0 < x := ha.trans_lt h
    rw [mul_comm, ← mul_assoc, Real.mul_self_sqrt (div_nonneg ha hx), div_mul_cancel₀ a hx'.ne',
      min_eq_right h.le]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem posSemidef_cfc_clip {ω : Matrix ι ι ℂ} (hω : ω.IsHermitian) (a : ℝ) :
    (hω.cfc (clip a)).PosSemidef :=
  posSemidef_cfc hω fun _ => clip_nonneg _ _

theorem posSemidef_one_sub_cfc_clip {ω : Matrix ι ι ℂ} (hω : ω.IsHermitian) {a : ℝ}
    (ha : 0 ≤ a) : (1 - hω.cfc (clip a)).PosSemidef := by
  rw [← cfc_const_one hω]
  exact posSemidef_cfc_sub hω fun _ => clip_le_one ha _

theorem cfc_clip_mul_mul {ω : Matrix ι ι ℂ} (hω : ω.PosSemidef) {a : ℝ} (ha : 0 ≤ a) :
    hω.1.cfc (clip a) * ω * (hω.1.cfc (clip a))ᴴ = hω.1.cfc (fun x => min x a) := by
  calc hω.1.cfc (clip a) * ω * (hω.1.cfc (clip a))ᴴ =
        hω.1.cfc (clip a) * hω.1.cfc (fun x => x) * hω.1.cfc (clip a) := by
        rw [conjTranspose_cfc, cfc_id_eq]
    _ = hω.1.cfc (fun x => clip a x * x * clip a x) := by rw [cfc_mul_cfc, cfc_mul_cfc]
    _ = hω.1.cfc (fun x => min x a) :=
        cfc_congr_eigenvalues hω.1 fun k => clip_mul_mul ha (hω.eigenvalues_nonneg k)

theorem smul_one_sub_cfc_clip_mul_mul {ω : Matrix ι ι ℂ} (hω : ω.PosSemidef) {a : ℝ}
    (ha : 0 ≤ a) :
    (a • (1 : Matrix ι ι ℂ) - hω.1.cfc (clip a) * ω * (hω.1.cfc (clip a))ᴴ).PosSemidef := by
  have h := posSemidef_cfc_sub hω.1 (f := fun x => min x a) (g := fun _ => a)
    fun _ => min_le_right _ _
  rwa [cfc_const_eq, ← cfc_clip_mul_mul hω ha] at h

theorem sub_cfc_clip_mul_mul {ω : Matrix ι ι ℂ} (hω : ω.PosSemidef) {a : ℝ} (ha : 0 ≤ a) :
    (ω - hω.1.cfc (clip a) * ω * (hω.1.cfc (clip a))ᴴ).PosSemidef := by
  have h := posSemidef_cfc_sub hω.1 (f := fun x => min x a) (g := fun x => x)
    fun _ => min_le_left _ _
  rwa [cfc_id_eq, ← cfc_clip_mul_mul hω ha] at h

theorem re_trace_one_sub_cfc_clip_mul_le {ω : Matrix ι ι ℂ} (hω : ω.PosSemidef) {a : ℝ}
    (ha : 0 ≤ a) :
    ((1 - hω.1.cfc (clip a)) * ω).trace.re ≤ ∑ k, max (hω.1.eigenvalues k - a) 0 := by
  have e : (1 - hω.1.cfc (clip a)) * ω = hω.1.cfc (fun x => (1 - clip a x) * x) := by
    calc (1 - hω.1.cfc (clip a)) * ω =
          hω.1.cfc (fun x => 1 - clip a x) * hω.1.cfc (fun x => x) := by
          rw [cfc_sub, cfc_const_one, cfc_id_eq]
      _ = hω.1.cfc (fun x => (1 - clip a x) * x) := cfc_mul_cfc _ _ _
  rw [e, ← sum_eigenvalues_eq_re_trace]
  refine Finset.sum_le_sum fun k _ => ?_
  have hl := hω.eigenvalues_nonneg k
  have hc0 := clip_nonneg a (hω.1.eigenvalues k)
  have hc1 := clip_le_one ha (hω.1.eigenvalues k)
  have h1 := clip_mul_mul ha hl
  have hm : hω.1.eigenvalues k - min (hω.1.eigenvalues k) a ≤
      max (hω.1.eigenvalues k - a) 0 := by
    rcases le_total (hω.1.eigenvalues k) a with h | h
    · rw [min_eq_left h, sub_self]
      exact le_max_right _ _
    · rw [min_eq_right h]
      exact le_max_left _ _
  nlinarith [mul_nonneg (mul_nonneg hc0 hl) (sub_nonneg.mpr hc1)]

noncomputable def infLamMaxTraceBall (ε : ℝ) (ω : Matrix ι ι ℂ) : ℝ :=
  sInf {c | ∃ τ : Matrix ι ι ℂ, Subnormalised τ ∧ traceDistance ω τ ≤ ε ∧ lamMax τ = c}

theorem bddBelow_lamMax_traceBall (ε : ℝ) (ω : Matrix ι ι ℂ) :
    BddBelow {c | ∃ τ : Matrix ι ι ℂ, Subnormalised τ ∧ traceDistance ω τ ≤ ε ∧ lamMax τ = c} :=
  ⟨0, fun _ ⟨_, hτ, _, hc⟩ => hc ▸ lamMax_nonneg hτ.1⟩

theorem infLamMaxTraceBall_nonneg (ε : ℝ) (ω : Matrix ι ι ℂ) : 0 ≤ infLamMaxTraceBall ε ω :=
  Real.sInf_nonneg fun _ ⟨_, hτ, _, hc⟩ => hc ▸ lamMax_nonneg hτ.1

theorem smoothMinEntropyTrace_le_of_lamMax_le {ε : ℝ} {ω σ : Matrix ι ι ℂ}
    (h : lamMax σ ≤ infLamMaxTraceBall ε ω) : smoothMinEntropyTrace ε ω ≤ minEntropy σ := by
  unfold smoothMinEntropyTrace
  rw [iSup_minEntropy_le_iff (fun τ hτ => hτ.1.1) σ]
  intro τ hτ
  exact h.trans (csInf_le (bddBelow_lamMax_traceBall ε ω) ⟨τ, hτ.1, hτ.2, rfl⟩)

theorem traceDistance_self (ω : Matrix ι ι ℂ) : traceDistance ω ω = 0 := by
  rw [traceDistance, sub_self, sub_self, traceNorm_of_posSemidef PosSemidef.zero, trace_zero,
    Complex.zero_re, abs_zero]
  norm_num

theorem traceDistance_nonneg (ω τ : Matrix ι ι ℂ) : 0 ≤ traceDistance ω τ :=
  add_nonneg (div_nonneg (traceNorm_nonneg _) zero_le_two) (div_nonneg (abs_nonneg _) zero_le_two)

theorem sum_max_sub_lamMax_le_traceDistance {ω τ : Matrix ι ι ℂ} (hω : ω.PosSemidef)
    (hτ : τ.PosSemidef) :
    ∑ k, max (hω.1.eigenvalues k - lamMax τ) 0 ≤ traceDistance ω τ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact traceDistance_nonneg ω τ
  have hQ := posSemidef_cfc_heaviside hω.1 (fun x => x - lamMax τ)
  have hQ1 := posSemidef_one_sub_cfc_heaviside' hω.1 (fun x => x - lamMax τ)
  have hD : (ω - τ).IsHermitian := hω.1.sub hτ.1
  have e1 : ∑ k, max (hω.1.eigenvalues k - lamMax τ) 0 =
      (hω.1.cfc (fun x => heaviside (x - lamMax τ)) * (ω - lamMax τ • 1)).trace.re := by
    have e : ω - lamMax τ • (1 : Matrix ι ι ℂ) = hω.1.cfc (fun x => x - lamMax τ) := by
      rw [cfc_sub, cfc_id_eq, cfc_const_eq]
    rw [e, cfc_mul_cfc, ← sum_eigenvalues_eq_re_trace]
    exact Finset.sum_congr rfl fun k _ => (heaviside_mul_self_eq_max _).symm
  have e2 : (hω.1.cfc (fun x => heaviside (x - lamMax τ)) * (ω - lamMax τ • 1)).trace.re =
      (hω.1.cfc (fun x => heaviside (x - lamMax τ)) * (ω - τ)).trace.re -
        (hω.1.cfc (fun x => heaviside (x - lamMax τ)) * (lamMax τ • 1 - τ)).trace.re := by
    rw [show ω - lamMax τ • (1 : Matrix ι ι ℂ) = (ω - τ) - (lamMax τ • 1 - τ) by abel,
      Matrix.mul_sub, trace_sub, Complex.sub_re]
  have h2 := re_trace_mul_nonneg hQ ((lamMax_le_iff hτ.1 (lamMax τ)).mp le_rfl)
  have h3 := re_trace_mul_le_sum_max hD hQ hQ1
  have h4 := traceDistance_eq_max hD
  have h5 := le_max_left (∑ k, max (hD.eigenvalues k) 0) (∑ k, max (-hD.eigenvalues k) 0)
  linarith

theorem sum_max_sub_infLamMaxTraceBall_le {ω : Matrix ι ι ℂ} (hω : Subnormalised ω) {ε : ℝ}
    (hε : 0 ≤ ε) : ∑ k, max (hω.1.1.eigenvalues k - infLamMaxTraceBall ε ω) 0 ≤ ε := by
  have hne : {c | ∃ τ : Matrix ι ι ℂ, Subnormalised τ ∧ traceDistance ω τ ≤ ε ∧
      lamMax τ = c}.Nonempty := ⟨lamMax ω, ω, hω, by rw [traceDistance_self]; exact hε, rfl⟩
  have hcont : Continuous fun c : ℝ => ∑ k, max (hω.1.1.eigenvalues k - c) 0 :=
    continuous_finsetSum _ fun k _ => (continuous_const.sub continuous_id).max continuous_const
  have hclosed : IsClosed {c : ℝ | ∑ k, max (hω.1.1.eigenvalues k - c) 0 ≤ ε} :=
    isClosed_le hcont continuous_const
  have hsub : {c | ∃ τ : Matrix ι ι ℂ, Subnormalised τ ∧ traceDistance ω τ ≤ ε ∧
      lamMax τ = c} ⊆ {c : ℝ | ∑ k, max (hω.1.1.eigenvalues k - c) 0 ≤ ε} := by
    rintro c ⟨τ, hτ, hd, rfl⟩
    exact (sum_max_sub_lamMax_le_traceDistance hω.1 hτ.1).trans hd
  exact (hclosed.closure_subset_iff.mpr hsub)
    (csInf_mem_closure hne (bddBelow_lamMax_traceBall ε ω))

end B0098
