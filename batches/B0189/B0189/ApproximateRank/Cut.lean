module

public import B0189.ApproximateRank.Basic
public import B0189.ProjectiveRank.Laws
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Trace

@[expose] public section

noncomputable section

namespace B0189

open Statements Module Matrix
open scoped InnerProductSpace

section Spectral

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem exists_eigenbasis {B : E →ₗ[ℂ] E} (hB : B.IsSymmetric) :
    ∃ (n : ℕ) (b : OrthonormalBasis (Fin n) ℂ E) (μ : Fin n → ℝ),
      (∀ i, B (b i) = (μ i : ℂ) • b i) ∧ (B.trace ℂ E).re = ∑ i, μ i :=
  ⟨_, hB.eigenvectorBasis rfl, hB.eigenvalues rfl, hB.apply_eigenvectorBasis rfl,
    hB.re_trace_eq_sum_eigenvalues rfl⟩

theorem exists_le_finrank_add_of_isSymmetric (K : Submodule ℂ E) {B : E →ₗ[ℂ] E}
    (hB : B.IsSymmetric) (hpos : ∀ x, 0 ≤ (⟪x, B x⟫_ℂ).re) {t : ℝ} (ht : 0 < t) :
    ∃ L : Submodule ℂ E, L ≤ K ∧ (finrank ℂ K : ℝ) ≤ finrank ℂ L + (B.trace ℂ E).re / t ∧
      ∀ u ∈ L, (⟪u, B u⟫_ℂ).re ≤ t * ‖u‖ ^ 2 := by
  classical
  obtain ⟨n, b, μ, hBb, htr⟩ := exists_eigenbasis hB
  have hn : finrank ℂ E = n := by
    rw [finrank_eq_card_basis b.toBasis, Fintype.card_fin]
  have hμ : ∀ i, 0 ≤ μ i := by
    intro i
    have h := hpos (b i)
    rw [hBb i, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i] at h
    simpa using h
  have hcoef : ∀ i x, ⟪b i, B x⟫_ℂ = (μ i : ℂ) * ⟪b i, x⟫_ℂ := by
    intro i x
    rw [← hB (b i) x, hBb i, inner_smul_left, Complex.conj_ofReal]
  set s : Finset (Fin n) := Finset.univ.filter fun i => μ i ≤ t with hs
  set h' : Finset (Fin n) := Finset.univ.filter fun i => ¬ μ i ≤ t with hh'
  let M : Submodule ℂ E := Submodule.span ℂ (Set.range fun i : s => b i)
  have hli : LinearIndependent ℂ (fun i : s => b i) :=
    b.orthonormal.linearIndependent.comp _ Subtype.val_injective
  have hM : finrank ℂ M = s.card := by
    show finrank ℂ (Submodule.span ℂ (Set.range fun i : s => b i)) = s.card
    rw [finrank_span_eq_card hli]
    simp
  have hcard : s.card + h'.card = n := by
    rw [hs, hh', Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  refine ⟨M ⊓ K, inf_le_right, ?_, ?_⟩
  · have h1 := Submodule.finrank_sup_add_finrank_inf_eq M K
    have h2 : finrank ℂ (M ⊔ K : Submodule ℂ E) ≤ n := hn ▸ Submodule.finrank_le _
    have h3 : (h'.card : ℝ) * t ≤ (B.trace ℂ E).re := by
      rw [htr]
      calc (h'.card : ℝ) * t = ∑ _i ∈ h', t := by simp
        _ ≤ ∑ i ∈ h', μ i := Finset.sum_le_sum fun i hi =>
            (not_le.1 (Finset.mem_filter.1 hi).2).le
        _ ≤ ∑ i, μ i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun i _ _ => hμ i
    have h4 : (h'.card : ℝ) ≤ (B.trace ℂ E).re / t := by
      rw [le_div_iff₀ ht]
      exact h3
    have h5 : finrank ℂ K ≤ finrank ℂ (M ⊓ K : Submodule ℂ E) + h'.card := by omega
    have h6 : (finrank ℂ K : ℝ) ≤ finrank ℂ (M ⊓ K : Submodule ℂ E) + h'.card := by
      exact_mod_cast h5
    linarith
  · intro u hu
    have hzero : ∀ i, ¬ μ i ≤ t → ⟪b i, u⟫_ℂ = 0 := by
      intro i hi
      have hle : M ≤ (ℂ ∙ b i)ᗮ := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
        refine b.orthonormal.2 fun hij => ?_
        have hj := (Finset.mem_filter.1 j.2).2
        rw [← hij] at hj
        exact hi hj
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (hle (Submodule.mem_inf.1 hu).1)
    have hinner : ⟪u, B u⟫_ℂ = ∑ i, ((μ i * ‖⟪b i, u⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [← b.sum_inner_mul_inner u (B u)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hcoef, ← inner_conj_symm, mul_left_comm, Complex.conj_mul']
      push_cast
      ring
    rw [hinner, Complex.re_sum, ← b.sum_sq_norm_inner_right u, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Complex.ofReal_re]
    by_cases hi : μ i ≤ t
    · exact mul_le_mul_of_nonneg_right hi (sq_nonneg _)
    · rw [hzero i hi]
      simp

end Spectral

theorem re_inner_mul_mul_self {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {p q : H →L[ℂ] H} (hp : IsSelfAdjoint p) (hq : IsStarProjection q)
    (x : H) : (⟪x, (p * q * p) x⟫_ℂ).re = ‖q (p x)‖ ^ 2 := by
  have h1 : ⟪x, p (q (p x))⟫_ℂ = ⟪p x, q (p x)⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right p x (q (p x)), hp.adjoint_eq]
  have h2 : ⟪p x, q (p x)⟫_ℂ = ⟪q (p x), q (p x)⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right q (p x) (q (p x)), hq.isSelfAdjoint.adjoint_eq,
      ← mul_apply_eq_comp q q, hq.isIdempotentElem.eq]
  rw [mul_apply_eq_comp, mul_apply_eq_comp, h1, h2, ← RCLike.re_to_complex,
    inner_self_eq_norm_sq]

section Assembly

variable {d : ℕ}

theorem trace_toEuclideanCLM (M : Matrix (Fin d) (Fin d) ℂ) :
    LinearMap.trace ℂ _ (toEuclideanCLM (𝕜 := ℂ) M : EuclideanSpace ℂ (Fin d) →ₗ[ℂ] _) =
      M.trace := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin d) ℂ), Matrix.trace]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe, inner_single_toEuclideanCLM,
    Matrix.diag_apply]

theorem exists_cut_subspace {n : ℕ} (P : Fin n → Matrix (Fin d) (Fin d) ℂ)
    (hP : ∀ v, IsStarProjection (P v)) (F : Finset (Fin n)) (v : Fin n) {t : ℝ} (ht : 0 < t) :
    ∃ L : Submodule ℂ (EuclideanSpace ℂ (Fin d)), L ≤ LinearMap.range (toEuclideanLin (P v)) ∧
      ((P v).rank : ℝ) ≤ finrank ℂ L + (∑ w ∈ F, (P v * P w).trace.re) / t ∧
      ∀ u ∈ L, ∀ w ∈ F, ‖toEuclideanCLM (𝕜 := ℂ) (P w) u‖ ^ 2 ≤ t * ‖u‖ ^ 2 := by
  classical
  set M := P v * (∑ w ∈ F, P w) * P v with hMdef
  have hS : IsSelfAdjoint (∑ w ∈ F, P w) := by
    unfold IsSelfAdjoint
    rw [star_sum]
    exact Finset.sum_congr rfl fun w _ => (hP w).isSelfAdjoint.star_eq
  have hM : IsSelfAdjoint M := by
    have h := hS.conjugate (P v)
    rwa [(hP v).isSelfAdjoint.star_eq] at h
  have hB : (toEuclideanCLM (𝕜 := ℂ) M : EuclideanSpace ℂ (Fin d) →ₗ[ℂ] _).IsSymmetric :=
    (hM.map toEuclideanCLM).isSymmetric
  have hsum : toEuclideanCLM (𝕜 := ℂ) M = ∑ w ∈ F, toEuclideanCLM (𝕜 := ℂ) (P v) *
      toEuclideanCLM (𝕜 := ℂ) (P w) * toEuclideanCLM (𝕜 := ℂ) (P v) := by
    rw [hMdef, map_mul, map_mul, map_sum, Finset.mul_sum, Finset.sum_mul]
  have hval : ∀ x, (⟪x, toEuclideanCLM (𝕜 := ℂ) M x⟫_ℂ).re =
      ∑ w ∈ F, ‖toEuclideanCLM (𝕜 := ℂ) (P w) (toEuclideanCLM (𝕜 := ℂ) (P v) x)‖ ^ 2 := by
    intro x
    rw [hsum, sum_apply, inner_sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun w _ =>
      re_inner_mul_mul_self ((hP v).isSelfAdjoint.map _) ((hP w).map _) x
  have hpos : ∀ x, 0 ≤ (⟪x, (toEuclideanCLM (𝕜 := ℂ) M :
      EuclideanSpace ℂ (Fin d) →ₗ[ℂ] _) x⟫_ℂ).re := fun x => by
    rw [ContinuousLinearMap.coe_coe, hval]
    positivity
  have htr : (LinearMap.trace ℂ _ (toEuclideanCLM (𝕜 := ℂ) M :
      EuclideanSpace ℂ (Fin d) →ₗ[ℂ] _)).re = ∑ w ∈ F, (P v * P w).trace.re := by
    rw [trace_toEuclideanCLM, hMdef, Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, (hP v).isIdempotentElem.eq]
  obtain ⟨L, hLK, hdim, hL⟩ :=
    exists_le_finrank_add_of_isSymmetric (LinearMap.range (toEuclideanLin (P v))) hB hpos ht
  refine ⟨L, hLK, ?_, fun u hu w hw => ?_⟩
  · rw [rank_eq_finrank_range, ← htr]
    exact hdim
  · have hfix : toEuclideanCLM (𝕜 := ℂ) (P v) u = u := by
      obtain ⟨y, hy⟩ := LinearMap.mem_range.1 (hLK hu)
      rw [← hy]
      change toEuclideanCLM (𝕜 := ℂ) (P v) (toEuclideanCLM (𝕜 := ℂ) (P v) y) =
        toEuclideanCLM (𝕜 := ℂ) (P v) y
      rw [← mul_apply_eq_comp, ← map_mul, (hP v).isIdempotentElem.eq]
    have h1 := hL u hu
    rw [ContinuousLinearMap.coe_coe, hval] at h1
    simp only [hfix] at h1
    refine le_trans ?_ h1
    exact Finset.single_le_sum (f := fun w => ‖toEuclideanCLM (𝕜 := ℂ) (P w) u‖ ^ 2)
      (fun _ _ => sq_nonneg _) hw

end Assembly

theorem traceApproximateValues_subset_approximateValues (G : Graph) :
    traceApproximateValues G ⊆ approximateValues G := by
  classical
  rintro c ⟨hc, h⟩
  refine ⟨hc, fun ε hε => ?_⟩
  set k : ℝ := (c + 1) * G.n / ε ^ 2 + 1 with hk
  have hk0 : 0 ≤ (c + 1) * G.n / ε ^ 2 := by positivity
  have hk1 : 1 ≤ k := by linarith
  set δ : ℝ := min 1 (min (1 / (2 * k)) (ε / (1 + (c + ε) * k))) with hδ
  have hδpos : 0 < δ := lt_min one_pos (lt_min (by positivity) (by positivity))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδk : δ * k ≤ 1 / 2 := by
    have h1 : δ ≤ 1 / (2 * k) := (min_le_right _ _).trans (min_le_left _ _)
    calc δ * k ≤ 1 / (2 * k) * k := mul_le_mul_of_nonneg_right h1 (by linarith)
      _ = 1 / 2 := by field_simp
  have hδε : δ * (1 + (c + ε) * k) ≤ ε := by
    have h1 : δ ≤ ε / (1 + (c + ε) * k) := (min_le_right _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at h1
  obtain ⟨d, r, P, hr, hP, hcost, hov⟩ := h δ hδpos
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hdr : (d : ℝ) ≤ (c + δ) * r := by rwa [div_le_iff₀ hrR] at hcost
  let F : Fin G.n → Finset (Fin G.n) := fun v => Finset.univ.filter fun w => ¬ G.rel v w
  have hcut := fun v => exists_cut_subspace P (fun v => (hP v).1) (F v) v (pow_pos hε 2)
  choose L hLK hLdim hL using hcut
  have hterm : ∀ v w, ¬ G.rel v w → (P v * P w).trace.re ≤ δ * d := by
    intro v w hvw
    have h1 := hov v w hvw
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      simp [Matrix.trace]
    · rwa [div_le_iff₀ (by exact_mod_cast hd)] at h1
  have htr : ∀ v, ∑ w ∈ F v, (P v * P w).trace.re ≤ G.n * (δ * d) := by
    intro v
    calc ∑ w ∈ F v, (P v * P w).trace.re ≤ ∑ _w ∈ F v, δ * d :=
          Finset.sum_le_sum fun w hw => hterm v w (Finset.mem_filter.1 hw).2
      _ ≤ ∑ _w : Fin G.n, δ * d :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
      _ = G.n * (δ * d) := by simp
  set X : ℝ := G.n * (δ * d) / ε ^ 2 with hX
  have hXle : X ≤ δ * k * r := by
    have h1 : G.n * (δ * d) ≤ G.n * (δ * ((c + 1) * r)) := by
      gcongr
      nlinarith
    calc X ≤ G.n * (δ * ((c + 1) * r)) / ε ^ 2 := by rw [hX]; gcongr
      _ = δ * ((c + 1) * G.n / ε ^ 2) * r := by ring
      _ ≤ δ * k * r := by gcongr; linarith
  have hdimv : ∀ v, (r : ℝ) - X ≤ finrank ℂ (L v) := by
    intro v
    have h1 := hLdim v
    rw [(hP v).2] at h1
    have h2 : (∑ w ∈ F v, (P v * P w).trace.re) / ε ^ 2 ≤ X := by
      rw [hX]
      gcongr
      exact htr v
    linarith
  set r' : ℕ := ⌈(r : ℝ) - X⌉₊ with hr'
  have hr'R : (r : ℝ) * (1 - δ * k) ≤ r' := by
    have := Nat.le_ceil ((r : ℝ) - X)
    nlinarith
  have hr'pos : 0 < r' := by
    have h1 : (0 : ℝ) < r' := lt_of_lt_of_le (by nlinarith) hr'R
    exact_mod_cast h1
  have hr'le : ∀ v, r' ≤ finrank ℂ (L v) := fun v => Nat.ceil_le.2 (hdimv v)
  choose S hSL hSdim using fun v => exists_le_finrank_eq (L v) (hr'le v)
  refine ⟨d, r', fun v => (toEuclideanCLM (𝕜 := ℂ) (n := Fin d)).symm (S v).starProjection,
    hr'pos, fun v => ⟨isStarProjection_starProjection.map _, by rw [rank_starProjection, hSdim v]⟩,
    ?_, fun v w hvw => ?_⟩
  · have hr'R0 : (0 : ℝ) < r' := by exact_mod_cast hr'pos
    rw [div_le_iff₀ hr'R0]
    have h1 : (c + δ) ≤ (c + ε) * (1 - δ * k) := by nlinarith
    calc (d : ℝ) ≤ (c + δ) * r := hdr
      _ ≤ (c + ε) * (1 - δ * k) * r := by gcongr
      _ = (c + ε) * (r * (1 - δ * k)) := by ring
      _ ≤ (c + ε) * r' := by gcongr
  · rw [map_mul, StarAlgEquiv.apply_symm_apply, StarAlgEquiv.apply_symm_apply]
    refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun x => ?_
    rw [mul_apply_eq_comp]
    set y := (S w).starProjection x with hy
    have hyL : y ∈ L w := hSL w ((S w).starProjection_apply_mem x)
    have hwv : v ∈ F w := Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h' => hvw (G.symm _ _ h')⟩
    have h1 := hL w y hyL v hwv
    have h2 : ‖toEuclideanCLM (𝕜 := ℂ) (P v) y‖ ≤ ε * ‖y‖ := by
      rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero, mul_pow]
      exact h1
    obtain ⟨_, hK⟩ := isStarProjection_iff_eq_starProjection_range.1
      ((hP v).1.map (toEuclideanCLM (𝕜 := ℂ) (n := Fin d)))
    have hSR : S v ≤ (toEuclideanCLM (𝕜 := ℂ) (P v)).range := (hSL v).trans (hLK v)
    have h3 : ‖(S v).starProjection y‖ ≤ ‖toEuclideanCLM (𝕜 := ℂ) (P v) y‖ := by
      rw [hK, ← Submodule.starProjection_comp_starProjection_of_le hSR,
        ContinuousLinearMap.comp_apply]
      exact Submodule.norm_starProjection_apply_le _ _
    have h4 : ‖y‖ ≤ ‖x‖ := Submodule.norm_starProjection_apply_le _ x
    calc ‖(S v).starProjection y‖ ≤ ε * ‖y‖ := h3.trans h2
      _ ≤ ε * ‖x‖ := by gcongr

theorem complementApproximateProjectiveRank_le_normalizedTrace (G : Graph) :
    complementApproximateProjectiveRank G ≤
      complementApproximateProjectiveRankNormalizedTrace G := by
  rcases (traceApproximateValues G).eq_empty_or_nonempty with he | hne
  · exact absurd (approximateValues_nonempty G) (by
      rw [Set.not_nonempty_iff_eq_empty, ← Set.subset_empty_iff, ← he]
      exact approximateValues_subset_traceApproximateValues G)
  exact csInf_le_csInf (approximateValues_bddBelow G) hne
    (traceApproximateValues_subset_approximateValues G)

theorem complementApproximateProjectiveRankNormalizedTrace_eq_complementApproximateProjectiveRank :
    complementApproximateProjectiveRankNormalizedTrace = complementApproximateProjectiveRank :=
  funext fun G => le_antisymm (complementApproximateProjectiveRankNormalizedTrace_le G)
    (complementApproximateProjectiveRank_le_normalizedTrace G)


end B0189

end
