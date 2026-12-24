module

public import B0085.ChainSmoothing
public import B0085.Embed
public import Mathlib.Topology.Order.Basic

@[expose] public section

namespace B0085

open Matrix Statements B0031.Statements Filter
open scoped ComplexOrder Kronecker Topology

theorem chainSlack_zero (m : ℕ) : chainSlack 0 m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show chainSlack 0 m + Real.sqrt (2 * Real.sqrt 2 * 0 + 2 * chainSlack 0 m) = 0
    rw [ih]
    simp

theorem continuous_chainSlack (m : ℕ) : Continuous fun ε => chainSlack ε m := by
  induction m with
  | zero => exact continuous_const
  | succ m ih =>
    show Continuous fun ε => chainSlack ε m + Real.sqrt (2 * Real.sqrt 2 * ε + 2 * chainSlack ε m)
    exact ih.add (Real.continuous_sqrt.comp ((continuous_const.mul continuous_id).add
      (continuous_const.mul ih)))

noncomputable def chainDistance (k : ℕ) (ε : ℝ) : ℝ :=
  if chainSlack ε k ≤ 1 / 2 then
    Real.sqrt (2 * chainSlack ε k - chainSlack ε k ^ 2) else 1

noncomputable def chainLoss (k : ℕ) (ε : ℝ) : ℝ :=
  max (Real.log k + 2 * Real.log 2 + 1) (Real.log (1 / (1 - ε ^ 2)))

theorem tendsto_chainDistance (k : ℕ) : Tendsto (chainDistance k) (𝓝[>] 0) (𝓝 0) := by
  have hlim : Tendsto (fun ε => chainSlack ε k) (𝓝 0) (𝓝 0) := by
    have h := (continuous_chainSlack k).tendsto 0
    rwa [chainSlack_zero] at h
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), chainSlack ε k ≤ 1 / 2 :=
    hlim.eventually (Iic_mem_nhds (by norm_num))
  have hf : Tendsto (fun ε => Real.sqrt (2 * chainSlack ε k - chainSlack ε k ^ 2)) (𝓝 0)
      (𝓝 0) := by
    have hc : Continuous fun ε => Real.sqrt (2 * chainSlack ε k - chainSlack ε k ^ 2) :=
      Real.continuous_sqrt.comp ((continuous_const.mul (continuous_chainSlack k)).sub
        ((continuous_chainSlack k).pow 2))
    have h := hc.tendsto 0
    simpa [chainSlack_zero] using h
  refine (hf.congr' ?_).mono_left nhdsWithin_le_nhds
  filter_upwards [hev] with ε hε
  rw [chainDistance, ite_eq_left hε]

section Marginals

variable {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℕ} {E : Type} [Fintype E]
  [DecidableEq E]

def conditioningMarginal (ρ : Matrix (E × Idx d) (E × Idx d) ℂ) : Matrix E E ℂ :=
  Matrix.of fun a b => ∑ x : Idx d, ρ (a, x) (b, x)

omit [Fintype E] [DecidableEq E] in
theorem posSemidef_conditioningMarginal {ρ : Matrix (E × Idx d) (E × Idx d) ℂ}
    (hρ : ρ.PosSemidef) : (conditioningMarginal ρ).PosSemidef := by
  have e : conditioningMarginal ρ =
      ∑ x : Idx d, ρ.submatrix (fun a => (a, x)) (fun a => (a, x)) := by
    ext a b
    simp [conditioningMarginal, Matrix.sum_apply]
  rw [e]
  exact posSemidef_sum _ fun x _ => hρ.submatrix _

omit [DecidableEq E] in
theorem trace_conditioningMarginal (ρ : Matrix (E × Idx d) (E × Idx d) ℂ) :
    (conditioningMarginal ρ).trace = ρ.trace := by
  simp [conditioningMarginal, Matrix.trace, Fintype.sum_prod_type]

omit [Fintype E] [DecidableEq E] in
theorem marginalOn_kronecker_one (S : Finset κ) (ω : Matrix E E ℂ) :
    marginalOn S (ω ⊗ₖ (1 : Matrix (Idx d) (Idx d) ℂ)) =
      (Fintype.card (IdxOut d S) : ℂ) • (ω ⊗ₖ (1 : Matrix (IdxIn d S) (IdxIn d S) ℂ)) := by
  ext ⟨x1, x2⟩ ⟨y1, y2⟩
  simp only [marginalOn, Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  by_cases hxy : x2 = y2
  · subst hxy
    simp
  · have hne : ∀ v : IdxOut d S, join S x2 v ≠ join S y2 v := by
      intro v h
      apply hxy
      funext i
      have h1 := congrFun h i.1
      simpa [Statements.join, i.2] using h1
    simp [hxy, hne]

theorem card_idx_eq (S : Finset κ) :
    Fintype.card (Idx d) = Fintype.card (IdxIn d S) * Fintype.card (IdxOut d S) := by
  rw [← Fintype.card_prod]
  exact Fintype.card_congr (Equiv.piEquivPiSubtypeProd (· ∈ S) fun i => Fin (d i))

end Marginals

theorem marginalOn_smul {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℕ} {E : Type}
    (S : Finset κ) (c : ℝ) (ρ : Matrix (E × Idx d) (E × Idx d) ℂ) :
    marginalOn S (c • ρ) = c • marginalOn S ρ := by
  ext x y
  simp only [marginalOn, Matrix.smul_apply, Finset.smul_sum]

theorem posSemidef_marginalOn {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℕ} {E : Type}
    [Fintype E] [DecidableEq E] (S : Finset κ) {ρ : Matrix (E × Idx d) (E × Idx d) ℂ}
    (hρ : ρ.PosSemidef) : (marginalOn S ρ).PosSemidef := by
  rw [marginalOn_eq_partialTrace]
  exact posSemidef_partialTrace _ ((posSemidef_submatrix_equiv _).mpr hρ)

theorem trace_marginalOn {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℕ} {E : Type}
    [Fintype E] [DecidableEq E] (S : Finset κ) (ρ : Matrix (E × Idx d) (E × Idx d) ℂ) :
    (marginalOn S ρ).trace = ρ.trace := by
  rw [marginalOn_eq_partialTrace, trace_partialTrace, trace_submatrix_equiv]

theorem trace_marginalAB {n : ℕ} (X : Matrix (BitTriple n) (BitTriple n) ℂ) :
    (marginalAB X).trace = X.trace := by
  simp [Matrix.trace, marginalAB, Fintype.sum_prod_type]

theorem trace_rhoPow (n : ℕ) : (rhoPow n).trace.re = 1 := by
  rw [← trace_marginalAB, (marginal_rhoPow n).1, trace_submatrix_equiv,
    trace_piKronecker_singleMarginal, Complex.one_re]

theorem posSemidef_marginalAB_rhoPow (n : ℕ) : (marginalAB (rhoPow n)).PosSemidef := by
  rw [(marginal_rhoPow n).1]
  exact (posSemidef_submatrix_equiv _).mpr posSemidef_piKronecker_singleMarginal

theorem exists_ball_feasible {E X : Type} [Fintype E] [DecidableEq E] [Fintype X]
    [DecidableEq X] {ρ : Matrix (E × X) (E × X) ℂ} (hρ : ρ.PosSemidef) (h1 : ρ.trace.re = 1)
    (normalized : Bool) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    ∃ r : ℝ, ∃ M : Matrix (E × X) (E × X) ℂ, ∃ μ : Matrix E E ℂ,
      smoothMinEntropy normalized ε ρ = r ∧ M.PosSemidef ∧ M.trace.re ≤ 1 ∧
        purifiedDistance ρ M ≤ ε ∧ μ.PosSemidef ∧ μ.trace.re ≤ 1 ∧
          (Real.exp (-(r - 1)) • (μ ⊗ₖ (1 : Matrix X X ℂ)) - M).PosSemidef := by
  have hlo := (neg_log_card_le_condMinEntropy hρ h1).trans
    (condMinEntropy_le_smoothMinEntropy hρ h1 normalized hε0)
  have hhi := smoothMinEntropy_le hρ h1 normalized hε0 hε1
  obtain ⟨r, hr⟩ : ∃ r : ℝ, smoothMinEntropy normalized ε ρ = r :=
    ⟨_, (EReal.coe_toReal (lt_of_le_of_lt hhi (EReal.coe_lt_top _)).ne
      ((EReal.bot_lt_coe _).trans_le hlo).ne').symm⟩
  have hlt : ((r - 1 / 2 : ℝ) : EReal) < smoothMinEntropy normalized ε ρ := by
    rw [hr]
    exact EReal.coe_lt_coe_iff.mpr (by linarith)
  rw [smoothMinEntropy, lt_sSup_iff] at hlt
  obtain ⟨_, ⟨M, ⟨hM, htr, hP⟩, rfl⟩, hlt'⟩ := hlt
  obtain ⟨μ, hμ, hμtr, hpos⟩ := mem_minEntropyFeasible_of_le
    (mem_minEntropyFeasible_of_le_condMinEntropy hlt'.le (by norm_num : (0 : ℝ) < 1 / 2))
    (by linarith : r - 1 ≤ r - 1 / 2 - 1 / 2)
  refine ⟨r, M, μ, hr, hM, ?_, hP, hμ, hμtr, hpos⟩
  cases normalized
  · exact htr
  · exact le_of_eq htr

section Classification

variable (κ : Type) [Fintype κ] [DecidableEq κ]

noncomputable def chainLevel (F : Finset (Finset κ)) (j : Fin (Fintype.card κ + 1)) :
    Finset κ :=
  (F.filter fun T => T.card + j.val ≤ Fintype.card κ).sup id

variable {κ}

theorem antitone_chainLevel (F : Finset (Finset κ)) : Antitone (chainLevel κ F) := by
  intro j j' hjj'
  refine Finset.sup_mono fun T hT => ?_
  rw [Finset.mem_filter] at hT ⊢
  exact ⟨hT.1, le_trans (Nat.add_le_add_left (Fin.le_def.mp hjj') _) hT.2⟩

theorem chainLevel_eq {F : Finset (Finset κ)} (hF : IsChain (· ⊆ ·) (F : Set (Finset κ)))
    {T : Finset κ} (hT : T ∈ F) :
    chainLevel κ F ⟨Fintype.card κ - T.card, by
      have := Finset.card_le_univ T
      omega⟩ = T := by
  have hcard := Finset.card_le_univ T
  apply le_antisymm
  · refine Finset.sup_le fun U hU => ?_
    rw [Finset.mem_filter] at hU
    have hUT : U.card ≤ T.card := by
      simp only at hU
      omega
    by_cases hUeq : U = T
    · exact hUeq.le
    · rcases hF hU.1 hT hUeq with h | h
      · exact h
      · exact (Finset.eq_of_subset_of_card_le h hUT).ge
  · exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hT, by simp only; omega⟩)

theorem simultaneousSmoothing_of_isChain (F : Finset (Finset κ)) (normalized : Bool)
    (hF : IsChain (· ⊆ ·) (F : Set (Finset κ))) : SimultaneousSmoothing κ F normalized := by
  set k := Fintype.card κ + 1 with hk
  refine ⟨chainDistance k, chainLoss k, tendsto_chainDistance k, ?_⟩
  intro ε hε0 hε1 d dE ρ hρ hρ1
  have hmarg : ∀ T : Finset κ, (marginalOn T ρ).PosSemidef ∧ (marginalOn T ρ).trace.re = 1 :=
    fun T => ⟨posSemidef_marginalOn T hρ, by rw [trace_marginalOn]; exact hρ1⟩
  by_cases hsmall : chainSlack ε k ≤ 1 / 2
  · choose r M μ hr hMμ using fun j => exists_ball_feasible (hmarg (chainLevel κ F j)).1
      (hmarg (chainLevel κ F j)).2 normalized hε0.le hε1
    obtain ⟨σ, hσ, hσ1, hP, hH⟩ := chain_smoothing κ d dE k (chainLevel κ F) ε ρ M μ
      (fun j => r j - 1) (antitone_chainLevel F) hε0.le hρ hρ1
      (fun j => ⟨(hMμ j).1, (hMμ j).2.1, (hMμ j).2.2.1⟩)
      (fun j => ⟨(hMμ j).2.2.2.1, (hMμ j).2.2.2.2.1, (hMμ j).2.2.2.2.2⟩) (by linarith)
    refine ⟨σ, hσ, hσ1, ?_, ?_⟩
    · rw [chainDistance, ite_eq_left hsmall]
      exact hP
    · intro T hT
      have hTe := chainLevel_eq hF hT
      rw [← hTe, hr]
      have hlog : -Real.log 2 ≤ Real.log (1 - chainSlack ε k) := by
        rw [← Real.log_inv, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
        exact Real.log_le_log (by norm_num) (by linarith)
      have hL := le_max_left (Real.log k + 2 * Real.log 2 + 1) (Real.log (1 / (1 - ε ^ 2)))
      refine le_trans ?_ (hH _)
      rw [← EReal.coe_sub]
      refine EReal.coe_le_coe_iff.mpr ?_
      rw [chainLoss]
      linarith
  · set N := Fintype.card (Idx d) with hN
    have hNpos : 0 < N := by
      rcases Nat.eq_zero_or_pos N with h | h
      · have : IsEmpty (Idx d) := Fintype.card_eq_zero_iff.mp h
        simp [Matrix.trace] at hρ1
      · exact h
    have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
    set ω := conditioningMarginal ρ with hω
    have hωpsd : ω.PosSemidef := posSemidef_conditioningMarginal hρ
    have hω1 : ω.trace.re = 1 := by rw [hω, trace_conditioningMarginal]; exact hρ1
    set σ := ((N : ℝ)⁻¹) • (ω ⊗ₖ (1 : Matrix (Idx d) (Idx d) ℂ)) with hσ
    have hσpsd : σ.PosSemidef :=
      (posSemidef_kronecker_one hωpsd).smul (inv_nonneg.mpr hNr.le)
    refine ⟨σ, hσpsd, ?_, ?_, ?_⟩
    · rw [hσ, trace_smul, trace_kronecker, trace_one, Complex.real_smul, Complex.re_ofReal_mul,
        Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero, hω1, one_mul,
        ← hN, inv_mul_cancel₀ hNr.ne']
    · rw [chainDistance, ite_eq_right hsmall]
      exact purifiedDistance_le_one hρ hσpsd
    · intro T _
      have hprod : 0 < Fintype.card (IdxIn d T) * Fintype.card (IdxOut d T) := by
        rw [← card_idx_eq]
        exact hNpos
      obtain ⟨hin, hout⟩ := mul_ne_zero_iff.mp hprod.ne'
      have hinr : (0 : ℝ) < Fintype.card (IdxIn d T) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hin)
      have hcard : (Fintype.card (IdxOut d T) : ℝ) * (N : ℝ)⁻¹ =
          (Fintype.card (IdxIn d T) : ℝ)⁻¹ := by
        rw [hN, card_idx_eq (d := d) T]
        push_cast
        have hout' : (Fintype.card (IdxOut d T) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hout
        field_simp
      have hH : ((Real.log (Fintype.card (IdxIn d T)) : ℝ) : EReal) ≤
          condMinEntropy (marginalOn T σ) := by
        apply le_condMinEntropy
        refine ⟨ω, hωpsd, hω1.le, ?_⟩
        rw [hσ, marginalOn_smul, marginalOn_kronecker_one, ← Complex.ofReal_natCast,
          ofReal_smul_eq, smul_smul, mul_comm ((N : ℝ)⁻¹), hcard, Real.exp_neg, Real.exp_log hinr,
          sub_self]
        exact PosSemidef.zero
      have hS := smoothMinEntropy_le (hmarg T).1 (hmarg T).2 normalized hε0.le hε1
      have hL := le_max_right (Real.log k + 2 * Real.log 2 + 1) (Real.log (1 / (1 - ε ^ 2)))
      have hε2 : 0 < 1 - ε ^ 2 := by nlinarith
      have hlog : Real.log ((Fintype.card (IdxIn d T) : ℝ) / (1 - ε ^ 2)) =
          Real.log (Fintype.card (IdxIn d T)) + Real.log (1 / (1 - ε ^ 2)) := by
        rw [div_eq_mul_one_div, Real.log_mul hinr.ne' (by positivity)]
      refine le_trans (EReal.sub_le_sub hS le_rfl) (le_trans ?_ hH)
      rw [← EReal.coe_sub]
      refine EReal.coe_le_coe_iff.mpr ?_
      rw [hlog, chainLoss]
      linarith

theorem weak_of_simultaneous {F : Finset (Finset κ)} {normalized : Bool}
    (h : SimultaneousSmoothing κ F normalized) : WeakSimultaneousSmoothing κ F normalized := by
  obtain ⟨g, L, hg, hS⟩ := h
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), g ε < 1 := hg.eventually (gt_mem_nhds one_pos)
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo 0 1 := Ioo_mem_nhdsGT one_pos
  obtain ⟨ε, hε1, hε2⟩ := (h1.and h2).exists
  exact ⟨ε, g ε, L ε, hε2.1, hε2.2, hε1, fun d dE ρ hρ hρ1 => hS ε hε2.1 hε2.2 d dE ρ hρ hρ1⟩

theorem isChain_of_weak {F : Finset (Finset κ)} {normalized : Bool}
    (h : WeakSimultaneousSmoothing κ F normalized) : IsChain (· ⊆ ·) (F : Set (Finset κ)) := by
  obtain ⟨ε, γ, L, hε0, hε1, hγ, hW⟩ := h
  intro T₁ hT₁ T₂ hT₂ _
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨b₀, hb₁, hb₂⟩ := Finset.not_subset.mp hcon.1
  obtain ⟨c₀, hc₂, hc₁⟩ := Finset.not_subset.mp hcon.2
  have hbc : b₀ ≠ c₀ := fun h => hc₁ (h ▸ hb₁)
  set g := max γ 0 with hg
  have hg1 : g < 1 := max_lt hγ one_pos
  have hg0 : 0 ≤ g := le_max_right _ _
  have hg2 : 0 < 1 - g ^ 2 := by nlinarith
  obtain ⟨n, hn⟩ := exists_nat_gt (max (max (2000000 * Real.log 3 ^ 2 * Real.log (2 / ε ^ 2))
    (2000 * (L + if normalized then Real.log 2 else 0)))
    (2000000 * Real.log (1 / (1 - g ^ 2))))
  have hn1 : 2000000 * Real.log 3 ^ 2 * Real.log (2 / ε ^ 2) ≤ n :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hn.le
  have hn2 : 2000 * (L + if normalized then Real.log 2 else 0) ≤ n :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hn.le
  have hn3 : 2000000 * Real.log (1 / (1 - g ^ 2)) < n := (le_max_right _ _).trans_lt hn
  have hexp : Real.exp (-(n : ℝ) / 2000000) < 1 - g ^ 2 := by
    rw [← Real.exp_log hg2]
    apply Real.exp_lt_exp.mpr
    have e : Real.log (1 - g ^ 2) = -Real.log (1 / (1 - g ^ 2)) := by
      rw [one_div, Real.log_inv, neg_neg]
    rw [e]
    linarith
  have hρpsd : ((rhoPow n).submatrix (embedEquiv (n := n) hbc) (embedEquiv hbc)).PosSemidef :=
    (posSemidef_submatrix_equiv _).mpr (posSemidef_rhoPow n)
  have hρ1 : ((rhoPow n).submatrix (embedEquiv (n := n) hbc) (embedEquiv hbc)).trace.re = 1 := by
    rw [trace_submatrix_equiv]
    exact trace_rhoPow n
  obtain ⟨σ, hσ, hσ1, hP, hH⟩ := hW (embedDim (2 ^ n) b₀ c₀) (2 ^ n) _ hρpsd hρ1
  have hσσ : (σ.submatrix (embedEquiv (n := n) hbc).symm (embedEquiv hbc).symm).submatrix
      (embedEquiv hbc) (embedEquiv hbc) = σ := by
    rw [submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
  have hσ' : (σ.submatrix (embedEquiv (n := n) hbc).symm (embedEquiv hbc).symm).PosSemidef :=
    (posSemidef_submatrix_equiv _).mpr hσ
  have hσ'1 : (σ.submatrix (embedEquiv (n := n) hbc).symm (embedEquiv hbc).symm).trace.re ≤ 1 := by
    rw [trace_submatrix_equiv, hσ1]
  have hAB := hH T₁ hT₁
  rw [marginalOn_embed_left hbc hb₁ hc₁, ← hσσ, marginalOn_embed_left hbc hb₁ hc₁,
    smoothMinEntropy_submatrix _ _ (posSemidef_marginalAB_rhoPow n),
    condMinEntropy_submatrix] at hAB
  have hACpsd : (marginalAC (rhoPow n)).PosSemidef := by
    rw [marginalAC_rhoPow_eq]
    exact posSemidef_marginalAB_rhoPow n
  have hAC := hH T₂ hT₂
  rw [marginalOn_embed_right hbc hc₂ hb₂, ← hσσ, marginalOn_embed_right hbc hc₂ hb₂,
    smoothMinEntropy_submatrix _ _ hACpsd, condMinEntropy_submatrix] at hAC
  have hF := fidelity_bound_of_smoothed normalized ε L n hε0 hε1 hn1 hn2 _ hσ' hσ'1 hAB hAC
  have hP' : purifiedDistance (rhoPow n)
      (σ.submatrix (embedEquiv (n := n) hbc).symm (embedEquiv hbc).symm) ≤ γ := by
    rw [← purifiedDistance_submatrix (embedEquiv hbc) (posSemidef_rhoPow n) hσ', hσσ]
    exact hP
  have hlow : Real.sqrt (1 - Real.exp (-(n : ℝ) / 2000000)) ≤ purifiedDistance (rhoPow n)
      (σ.submatrix (embedEquiv (n := n) hbc).symm (embedEquiv hbc).symm) := by
    rw [purifiedDistance_eq_of_trace (trace_rhoPow n)]
    apply Real.sqrt_le_sqrt
    have h1 := pow_le_pow_left₀ (fidelity_nonneg (posSemidef_rhoPow n) hσ') hF 2
    rw [exp_quarter_sq] at h1
    linarith
  have hgl : g < Real.sqrt (1 - Real.exp (-(n : ℝ) / 2000000)) := by
    rw [← Real.sqrt_sq hg0]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have hγg : γ ≤ g := le_max_left _ _
  linarith

theorem chain_classification : ChainClassification := by
  intro κ _ _ F normalized
  exact ⟨⟨simultaneousSmoothing_of_isChain F normalized, fun h =>
      isChain_of_weak (weak_of_simultaneous h)⟩,
    ⟨fun h => weak_of_simultaneous (simultaneousSmoothing_of_isChain F normalized h),
      isChain_of_weak⟩⟩

end Classification

end B0085
