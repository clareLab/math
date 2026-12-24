module

public import B0098.Matrix.Kraus
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section

namespace B0098

open Matrix Statements
open scoped ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem exists_trace_eq_traceNorm_fromCols {ρ σ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef) :
    ∃ B : Matrix ι (ι ⊕ ι) ℂ, B * Bᴴ = σ ∧
      ((fromCols (hρ.1.cfc Real.sqrt) 0 : Matrix ι (ι ⊕ ι) ℂ)ᴴ * B).trace =
        (traceNorm (hρ.1.cfc Real.sqrt * hσ.1.cfc Real.sqrt) : ℂ) := by
  obtain ⟨W, hW, -, htr⟩ := exists_polar (hρ.1.cfc Real.sqrt * hσ.1.cfc Real.sqrt)
    (posSemidef_conjTranspose_mul_self _)
  have hR : (σ - hσ.1.cfc Real.sqrt * W * (hσ.1.cfc Real.sqrt * W)ᴴ).PosSemidef := by
    have h := posSemidef_sub_congr hW (hσ.1.cfc Real.sqrt)
    rw [Matrix.mul_one, cfc_sqrt_mul_conjTranspose hσ] at h
    convert h using 2
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  refine ⟨fromCols (hσ.1.cfc Real.sqrt * W) (hR.1.cfc Real.sqrt), ?_, ?_⟩
  · rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows,
      cfc_sqrt_mul_conjTranspose hR]
    abel
  · rw [trace_mul_comm, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows,
      conjTranspose_zero, Matrix.mul_zero, add_zero, conjTranspose_cfc, trace_mul_cycle, htr]

theorem purifiedDistance_self {ρ : Matrix ι ι ℂ} (hρ : Subnormalised ρ) :
    purifiedDistance ρ ρ = 0 := by
  have hF : fidelity ρ ρ = 1 := by
    rw [fidelity_eq hρ.1 hρ.1, cfc_sqrt_mul_self hρ.1, traceNorm_of_posSemidef hρ.1,
      ← sq, Real.sqrt_sq (by linarith [hρ.2])]
    ring
  rw [purifiedDistance, hF]
  norm_num

theorem isClosed_nonneg_complex : IsClosed {z : ℂ | 0 ≤ z} := by
  have h : {z : ℂ | 0 ≤ z} = {z | (0 : ℝ) ≤ z.re} ∩ {z | (0 : ℝ) = z.im} := by
    ext z
    exact Complex.le_def
  rw [h]
  exact (isClosed_le continuous_const Complex.continuous_re).inter
    (isClosed_eq continuous_const Complex.continuous_im)

theorem isClosed_posSemidef_smul_one_sub {κ : Type} [Fintype κ] (c : ℝ) :
    IsClosed {B : Matrix ι κ ℂ | (c • (1 : Matrix ι ι ℂ) - B * Bᴴ).PosSemidef} := by
  have h : {B : Matrix ι κ ℂ | (c • (1 : Matrix ι ι ℂ) - B * Bᴴ).PosSemidef} =
      ⋂ v : ι → ℂ, {B | 0 ≤ star v ⬝ᵥ ((c • (1 : Matrix ι ι ℂ) - B * Bᴴ) *ᵥ v)} := by
    ext B
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · exact fun hB v => hB.dotProduct_mulVec_nonneg v
    · intro hB
      refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ hB
      rw [IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, star_trivial,
        conjTranspose_mul, conjTranspose_conjTranspose]
  rw [h]
  refine isClosed_iInter fun v => isClosed_nonneg_complex.preimage ?_
  exact continuous_const.dotProduct ((continuous_const.sub
    (continuous_id.matrix_mul continuous_id.matrix_conjTranspose)).matrix_mulVec continuous_const)

theorem smoothing_attained : SmoothingAttained := by
  intro ι _ _ ε ρ hρ hε
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨ρ, hρ, by rw [purifiedDistance_self hρ]; exact hε, ?_⟩
    have hmin : ∀ τ : Matrix ι ι ℂ, minEntropy τ = ⊤ := fun τ => by
      unfold minEntropy
      rw [lamMax_of_isEmpty, ite_eq_left le_rfl]
    rw [hmin]
    exact le_antisymm le_top (le_iSup₂_of_le ρ ⟨hρ, by rw [purifiedDistance_self hρ]; exact hε⟩
      (hmin ρ).ge)
  set A₀ : Matrix ι (ι ⊕ ι) ℂ := fromCols (hρ.1.1.cfc Real.sqrt) 0 with hA₀
  have hA₀ρ : A₀ * A₀ᴴ = ρ := by
    rw [hA₀, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows,
      conjTranspose_zero, Matrix.zero_mul, add_zero, cfc_sqrt_mul_conjTranspose hρ.1]
  set g : Matrix ι (ι ⊕ ι) ℂ → ℝ := fun B => (A₀ᴴ * B).trace.re +
    Real.sqrt ((1 - ρ.trace.re) * (1 - (B * Bᴴ).trace.re)) with hg
  set K : Set (Matrix ι (ι ⊕ ι) ℂ) := {B | (B * Bᴴ).trace.re ≤ 1 ∧ 1 - g B ^ 2 ≤ ε ^ 2 ∧
    0 ≤ g B} with hK
  have hKball : ∀ B ∈ K, Subnormalised (B * Bᴴ) ∧ purifiedDistance ρ (B * Bᴴ) ≤ ε := by
    rintro B ⟨h1, h2, h3⟩
    have hτ := posSemidef_self_mul_conjTranspose B
    refine ⟨⟨hτ, h1⟩, ?_⟩
    have hF : g B ≤ fidelity ρ (B * Bᴴ) := by
      rw [fidelity_eq hρ.1 hτ]
      have h := norm_trace_le_traceNorm_sqrt hρ.1 hτ hA₀ρ rfl
      have h' := Complex.re_le_norm (A₀ᴴ * B).trace
      simp only [hg]
      linarith
    unfold purifiedDistance
    calc Real.sqrt (1 - fidelity ρ (B * Bᴴ) ^ 2) ≤ Real.sqrt (ε ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = ε := Real.sqrt_sq hε
  have hballK : ∀ τ : Matrix ι ι ℂ, Subnormalised τ → purifiedDistance ρ τ ≤ ε →
      ∃ B ∈ K, B * Bᴴ = τ := by
    intro τ hτ hP
    obtain ⟨B, hB, htr⟩ := exists_trace_eq_traceNorm_fromCols hρ.1 hτ.1
    have hgB : g B = fidelity ρ τ := by
      simp only [hg]
      rw [hA₀, htr, Complex.ofReal_re, hB, fidelity_eq hρ.1 hτ.1]
    have hF0 := fidelity_nonneg ρ τ
    have hF1 := fidelity_le_one hρ hτ
    refine ⟨B, ⟨by rw [hB]; exact hτ.2, ?_, by rw [hgB]; exact hF0⟩, hB⟩
    rw [hgB]
    have h1 : purifiedDistance ρ τ ^ 2 = 1 - fidelity ρ τ ^ 2 := by
      unfold purifiedDistance
      rw [Real.sq_sqrt (by nlinarith)]
    nlinarith [Real.sqrt_nonneg (1 - fidelity ρ τ ^ 2), sq_nonneg (purifiedDistance ρ τ),
      mul_le_mul hP hP (Real.sqrt_nonneg _) hε]
  have hcont1 : Continuous fun B : Matrix ι (ι ⊕ ι) ℂ => (B * Bᴴ).trace.re :=
    Complex.continuous_re.comp
      (continuous_id.matrix_mul continuous_id.matrix_conjTranspose).matrix_trace
  have hcontg : Continuous g :=
    (Complex.continuous_re.comp (continuous_const.matrix_mul continuous_id).matrix_trace).add
      (Real.continuous_sqrt.comp (continuous_const.mul (continuous_const.sub hcont1)))
  have hKclosed : IsClosed K :=
    (isClosed_le hcont1 continuous_const).inter ((isClosed_le
      (continuous_const.sub (hcontg.pow 2)) continuous_const).inter
        (isClosed_le continuous_const hcontg))
  have hbox : K ⊆
      Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Metric.closedBall (0 : ℂ) 1 := by
    rintro B ⟨h1, -, -⟩ i - j -
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsum : (B * Bᴴ).trace.re = ∑ i, ∑ j, ‖B i j‖ ^ 2 := by
      rw [← frobeniusNorm_sq_eq_re_trace', frobeniusNorm_sq]
    have hle : ‖B i j‖ ^ 2 ≤ 1 := by
      have h2 : ‖B i j‖ ^ 2 ≤ ∑ j', ‖B i j'‖ ^ 2 :=
        Finset.single_le_sum (f := fun j' => ‖B i j'‖ ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ j)
      have h3 : ∑ j', ‖B i j'‖ ^ 2 ≤ ∑ i', ∑ j', ‖B i' j'‖ ^ 2 :=
        Finset.single_le_sum (f := fun i' => ∑ j', ‖B i' j'‖ ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      linarith
    nlinarith [norm_nonneg (B i j)]
  have hKcompact : IsCompact K := (isCompact_univ_pi fun _ =>
    isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset hKclosed hbox
  have hρK := hballK ρ hρ (by rw [purifiedDistance_self hρ]; exact hε)
  have hbdd : BddBelow ((fun B => lamMax (B * Bᴴ)) '' K) :=
    ⟨0, fun _ ⟨B, _, hB⟩ => hB ▸ lamMax_nonneg (posSemidef_self_mul_conjTranspose B)⟩
  have hne : ((fun B => lamMax (B * Bᴴ)) '' K).Nonempty := by
    obtain ⟨B, hB, -⟩ := hρK
    exact ⟨_, B, hB, rfl⟩
  set t := sInf ((fun B => lamMax (B * Bᴴ)) '' K) with ht
  set C : ℕ → Set (Matrix ι (ι ⊕ ι) ℂ) := fun k =>
    K ∩ {B | ((t + 1 / (k + 1)) • (1 : Matrix ι ι ℂ) - B * Bᴴ).PosSemidef} with hC
  have hCne : ∀ k, (C k).Nonempty := by
    intro k
    obtain ⟨_, ⟨B, hB, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne
      (show t < t + 1 / ((k : ℝ) + 1) by
        have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith)
    exact ⟨B, hB, (lamMax_le_iff (posSemidef_self_mul_conjTranspose B).1 _).mp hlt.le⟩
  have hCdec : ∀ k, C (k + 1) ⊆ C k := by
    rintro k B ⟨hB, hBc⟩
    refine ⟨hB, ?_⟩
    have hle : t + 1 / ((↑(k + 1) : ℝ) + 1) ≤ t + 1 / ((k : ℝ) + 1) := by
      have : (k : ℝ) + 1 ≤ ((↑(k + 1) : ℝ) + 1) := by push_cast; linarith
      have := one_div_le_one_div_of_le (by positivity) this
      linarith
    exact (lamMax_le_iff (posSemidef_self_mul_conjTranspose B).1 _).mp
      (((lamMax_le_iff (posSemidef_self_mul_conjTranspose B).1 _).mpr hBc).trans hle)
  have hCclosed : ∀ k, IsClosed (C k) := fun k =>
    hKclosed.inter (isClosed_posSemidef_smul_one_sub _)
  obtain ⟨B₀, hB₀⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C hCdec
    hCne (hKcompact.of_isClosed_subset (hCclosed 0) Set.inter_subset_left) hCclosed
  simp only [Set.mem_iInter] at hB₀
  have hB₀K : B₀ ∈ K := (hB₀ 0).1
  have hmin : lamMax (B₀ * B₀ᴴ) ≤ t := by
    refine le_of_forall_pos_lt_add fun δ hδ => ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    have h := (lamMax_le_iff (posSemidef_self_mul_conjTranspose B₀).1 _).mpr (hB₀ k).2
    linarith
  obtain ⟨hsub₀, hP₀⟩ := hKball B₀ hB₀K
  refine ⟨B₀ * B₀ᴴ, hsub₀, hP₀, le_antisymm ?_ (le_iSup₂_of_le _ ⟨hsub₀, hP₀⟩ le_rfl)⟩
  refine iSup₂_le fun τ hτ => ?_
  obtain ⟨B, hBK, rfl⟩ := hballK τ hτ.1 hτ.2
  refine (minEntropy_le_iff (posSemidef_self_mul_conjTranspose B) _).mpr ?_
  exact hmin.trans (csInf_le hbdd ⟨B, hBK, rfl⟩)

end B0098
