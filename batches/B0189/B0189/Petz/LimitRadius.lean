module

public import B0189.Petz.Spectral
public import B0189.ProjectiveRank.Laws
public import B0189.ProjectiveRank.Monotone

@[expose] public section

noncomputable section

namespace B0189

open Statements Module Matrix Filter Topology
open scoped InnerProductSpace ComplexOrder

section Eigen

variable {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}

theorem toEuclideanCLM_eigenvectorBasis (hA : A.IsHermitian) (j : Fin d) :
    toEuclideanCLM (𝕜 := ℂ) A (hA.eigenvectorBasis j) =
      (hA.eigenvalues j : ℂ) • hA.eigenvectorBasis j := by
  have h := toEuclideanCLM_cfc_eigenvectorBasis hA (fun x => x) j
  rwa [cfc_id' ℝ A hA.isSelfAdjoint] at h

theorem eigenvalues_eq_of_eq_smul_one (hA : A.IsHermitian) {c : ℝ} (h : A = (c : ℂ) • 1)
    (j : Fin d) : hA.eigenvalues j = c := by
  subst h
  have h1 := toEuclideanCLM_eigenvectorBasis hA j
  rw [map_smul, map_one] at h1
  change (c : ℂ) • hA.eigenvectorBasis j = _ at h1
  exact_mod_cast (smul_left_injective ℂ (hA.eigenvectorBasis.orthonormal.ne_zero j) h1).symm

theorem eigenvalues_sq_eq (hA : A.IsHermitian) {c : ℝ} (h : A * A = (c : ℂ) • A) (j : Fin d) :
    hA.eigenvalues j * hA.eigenvalues j = c * hA.eigenvalues j := by
  have h1 := toEuclideanCLM_eigenvectorBasis hA j
  have h2 : toEuclideanCLM (𝕜 := ℂ) (A * A) (hA.eigenvectorBasis j) =
      ((hA.eigenvalues j * hA.eigenvalues j : ℝ) : ℂ) • hA.eigenvectorBasis j := by
    rw [map_mul, mul_apply_eq_comp, h1, map_smul, h1, smul_smul]
    push_cast
    rfl
  rw [h, map_smul] at h2
  change (c : ℂ) • toEuclideanCLM (𝕜 := ℂ) A (hA.eigenvectorBasis j) = _ at h2
  rw [h1, smul_smul] at h2
  have h3 := smul_left_injective ℂ (hA.eigenvectorBasis.orthonormal.ne_zero j) h2
  exact_mod_cast h3.symm

def eigenSpan (hA : A.IsHermitian) (p : Fin d → Prop) [DecidablePred p] :
    Submodule ℂ (EuclideanSpace ℂ (Fin d)) :=
  Submodule.span ℂ (Set.range fun i : {i // p i} => hA.eigenvectorBasis i)

theorem finrank_eigenSpan (hA : A.IsHermitian) (p : Fin d → Prop) [DecidablePred p] :
    finrank ℂ (eigenSpan hA p) = (Finset.univ.filter p).card := by
  have hli : LinearIndependent ℂ (fun i : {i // p i} => hA.eigenvectorBasis i) :=
    hA.eigenvectorBasis.orthonormal.linearIndependent.comp _ Subtype.val_injective
  rw [eigenSpan, finrank_span_eq_card hli, Fintype.card_subtype]

end Eigen

section Counting

theorem card_filter_val_lt (K n : ℕ) :
    (Finset.univ.filter fun t : Fin K => (t : ℕ) < n).card = min K n := by
  rw [← Finset.card_range (min K n), ← Finset.card_map Fin.valEmbedding]
  congr 1
  ext m
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
    Finset.mem_range, lt_min_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t.2, ht⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨m, h1⟩, h2, rfl⟩

theorem card_filter_threshold (K : ℕ) {h x : ℝ} (hh : 0 < h) (hx : 0 ≤ x) :
    (Finset.univ.filter fun t : Fin K => ((t : ℕ) + 1 : ℝ) * h ≤ x).card = min K ⌊x / h⌋₊ := by
  rw [← card_filter_val_lt]
  congr 1
  refine Finset.filter_congr fun t _ => ?_
  rw [Nat.lt_iff_add_one_le, Nat.le_floor_iff (div_nonneg hx hh.le), le_div_iff₀ hh]
  push_cast
  rfl

theorem card_filter_threshold_le (K : ℕ) {h x : ℝ} (hh : 0 < h) (hx : 0 ≤ x) :
    ((Finset.univ.filter fun t : Fin K => ((t : ℕ) + 1 : ℝ) * h ≤ x).card : ℝ) ≤ x / h := by
  rw [card_filter_threshold K hh hx]
  calc ((min K ⌊x / h⌋₊ : ℕ) : ℝ) ≤ ⌊x / h⌋₊ := by exact_mod_cast min_le_right _ _
    _ ≤ x / h := Nat.floor_le (div_nonneg hx hh.le)

theorem le_card_filter_threshold (K : ℕ) {h x : ℝ} (hh : 0 < h) (hx : 0 ≤ x)
    (hxK : x ≤ K * h) :
    x / h - 1 ≤ ((Finset.univ.filter fun t : Fin K => ((t : ℕ) + 1 : ℝ) * h ≤ x).card : ℝ) := by
  rw [card_filter_threshold K hh hx]
  have hK : ⌊x / h⌋₊ ≤ K := Nat.floor_le_of_le (by rwa [div_le_iff₀ hh])
  rw [min_eq_right hK]
  exact (Nat.sub_one_lt_floor _).le

theorem sum_card_filter_comm {α β : Type} [Fintype α] [Fintype β] (p : α → β → Prop)
    [∀ a b, Decidable (p a b)] :
    ∑ a, (Finset.univ.filter fun b => p a b).card =
      ∑ b, (Finset.univ.filter fun a => p a b).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

end Counting

def limitRadiusValues (G : Graph) : Set ℝ :=
  {b | 0 ≤ b ∧ ∃ (d : ℕ) (S : Matrix (Fin d) (Fin d) ℂ)
    (T : Fin G.n → Matrix (Fin d) (Fin d) ℂ), S.PosDef ∧ S.trace = 1 ∧
    (∀ v, (T v).PosSemidef ∧ (T v).trace = 1) ∧ (∀ v w, ¬ G.rel v w → T v * T w = 0) ∧
    ∀ v, limUnder atTop (fun a : ℝ => expPetzRenyiDivergence a (T v) S) ≤ b}

theorem petzRenyiLimitRadius_eq (G : Graph) :
    petzRenyiLimitRadius G = sInf (limitRadiusValues G) := rfl

theorem limitRadiusValues_bddBelow (G : Graph) : BddBelow (limitRadiusValues G) :=
  ⟨0, fun _ h => h.1⟩

theorem zero_mem_limitRadiusValues {G : Graph} (hG : G.n = 0) : (0 : ℝ) ∈ limitRadiusValues G := by
  refine ⟨le_rfl, 1, 1, fun v => absurd v.2 (by omega), Matrix.PosDef.one, by simp,
    fun v => absurd v.2 (by omega), fun v => absurd v.2 (by omega),
    fun v => absurd v.2 (by omega)⟩

theorem mem_limitRadiusValues_of_mem_projectiveValues {G : Graph} (hG : 0 < G.n) {c : ℝ}
    (hc : c ∈ projectiveValues G.rel) : c ∈ limitRadiusValues G := by
  classical
  obtain ⟨d, r, U, hr, hU, hGU, rfl⟩ := hc
  let P : Fin G.n → Matrix (Fin d) (Fin d) ℂ :=
    fun v => (toEuclideanCLM (𝕜 := ℂ) (n := Fin d)).symm (U v).starProjection
  have hP : ∀ v, IsStarProjection (P v) := fun v => isStarProjection_starProjection.map _
  have hPr : ∀ v, (P v).rank = r := fun v => by rw [rank_starProjection, hU v]
  have hPo : ∀ v w, ¬ G.rel v w → P v * P w = 0 := fun v w h => by
    rw [← map_mul, ContinuousLinearMap.mul_def, (hGU v w h).starProjection_comp_starProjection,
      map_zero]
  have hrd : r ≤ d := by
    rw [← hU ⟨0, hG⟩]
    exact (Submodule.finrank_le _).trans (by simp)
  have hd : 0 < d := hr.trans_le hrd
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  let T : Fin G.n → Matrix (Fin d) (Fin d) ℂ := fun v => (((r : ℝ)⁻¹ : ℝ) : ℂ) • P v
  let S : Matrix (Fin d) (Fin d) ℂ := (((d : ℝ)⁻¹ : ℝ) : ℂ) • 1
  have hPpsd : ∀ v, (P v).PosSemidef := fun v => by
    have h := posSemidef_conjTranspose_mul_self (P v)
    rwa [← star_eq_conjTranspose, (hP v).isSelfAdjoint.star_eq, (hP v).isIdempotentElem.eq] at h
  have hT : ∀ v, (T v).PosSemidef := fun v =>
    (hPpsd v).smul (Complex.zero_le_real.2 (inv_nonneg.2 hrR.le))
  have hTtr : ∀ v, (T v).trace = 1 := fun v => by
    change ((((r : ℝ)⁻¹ : ℝ) : ℂ) • P v).trace = 1
    rw [Matrix.trace_smul, trace_eq_rank (hP v).isIdempotentElem, hPr v, smul_eq_mul]
    have : (r : ℂ) = ((r : ℝ) : ℂ) := by norm_cast
    rw [this, ← Complex.ofReal_mul, inv_mul_cancel₀ hrR.ne', Complex.ofReal_one]
  have hS : S.PosDef := Matrix.PosDef.one.smul (Complex.zero_lt_real.2 (inv_pos.2 hdR))
  have hStr : S.trace = 1 := by
    change ((((d : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).trace = 1
    rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    have : (d : ℂ) = ((d : ℝ) : ℂ) := by norm_cast
    rw [this, ← Complex.ofReal_mul, inv_mul_cancel₀ hdR.ne', Complex.ofReal_one]
  have hTo : ∀ v w, ¬ G.rel v w → T v * T w = 0 := fun v w h => by
    change ((((r : ℝ)⁻¹ : ℝ) : ℂ) • P v) * ((((r : ℝ)⁻¹ : ℝ) : ℂ) • P w) = 0
    rw [smul_mul_smul_comm, hPo v w h, smul_zero]
  have hTT : ∀ v, T v * T v = (((r : ℝ)⁻¹ : ℝ) : ℂ) • T v := fun v => by
    change ((((r : ℝ)⁻¹ : ℝ) : ℂ) • P v) * ((((r : ℝ)⁻¹ : ℝ) : ℂ) • P v) =
      (((r : ℝ)⁻¹ : ℝ) : ℂ) • ((((r : ℝ)⁻¹ : ℝ) : ℂ) • P v)
    rw [smul_mul_smul_comm, (hP v).isIdempotentElem.eq, smul_smul]
  refine ⟨by positivity, d, S, T, hS, hStr, fun v => ⟨hT v, hTtr v⟩, hTo, fun v => ?_⟩
  obtain ⟨M, hMt, -, i, j, hij, hM⟩ := tendsto_expPetzRenyiDivergence (hT v) (hTtr v) hS
  rw [hMt.limUnder_eq, ← hM]
  have hl : 0 < (hT v).1.eigenvalues i := by
    rcases ((hT v).eigenvalues_nonneg i).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hij
      exact absurd hij (lt_irrefl 0)
  have hl' : (hT v).1.eigenvalues i = (r : ℝ)⁻¹ := by
    have h := eigenvalues_sq_eq (hT v).1 (hTT v) i
    exact mul_right_cancel₀ hl.ne' h
  have hm : hS.1.eigenvalues j = (d : ℝ)⁻¹ := eigenvalues_eq_of_eq_smul_one hS.1 rfl j
  rw [hl', hm, inv_div_inv]

theorem projectiveValues_subset_limitRadiusValues {G : Graph} (hG : 0 < G.n) :
    projectiveValues G.rel ⊆ limitRadiusValues G :=
  fun _ hc => mem_limitRadiusValues_of_mem_projectiveValues hG hc

theorem petzRenyiLimitRadius_le (G : Graph) :
    petzRenyiLimitRadius G ≤ complementProjectiveRank G := by
  rw [petzRenyiLimitRadius_eq, complementProjectiveRank_eq]
  rcases Nat.eq_zero_or_pos G.n with hG | hG
  · exact (csInf_le (limitRadiusValues_bddBelow G) (zero_mem_limitRadiusValues hG)).trans
      (sInf_projectiveValues_nonneg _)
  · exact csInf_le_csInf (limitRadiusValues_bddBelow G) (projectiveValues_nonempty G.refl)
      (projectiveValues_subset_limitRadiusValues hG)

section Layers

variable {G : Graph} {d : ℕ} {S : Matrix (Fin d) (Fin d) ℂ}
  {T : Fin G.n → Matrix (Fin d) (Fin d) ℂ}

theorem sInf_projectiveValues_le_of_layers (hS : S.PosDef) (hStr : S.trace = 1)
    (hT : ∀ v, (T v).PosSemidef) (hTtr : ∀ v, (T v).trace = 1)
    (hTo : ∀ v w, ¬ G.rel v w → T v * T w = 0) {b : ℝ} (hb : 0 < b)
    (hratio : ∀ v i j, 0 < (hT v).1.eigenvalues i *
        ‖⟪hS.1.eigenvectorBasis j, (hT v).1.eigenvectorBasis i⟫_ℂ‖ ^ 2 →
      (hT v).1.eigenvalues i ≤ b * hS.1.eigenvalues j)
    {h : ℝ} (hh : 0 < h) (hdh : d * h < 1) :
    sInf (projectiveValues G.rel) ≤ b / (1 - d * h) := by
  classical
  set K : ℕ := ⌈1 / h⌉₊ with hK
  have hKh : 1 ≤ K * h := by
    have h1 := Nat.le_ceil (1 / h)
    rw [← hK, div_le_iff₀ hh] at h1
    exact h1
  have hl0 : ∀ v i, 0 ≤ (hT v).1.eigenvalues i := fun v i => (hT v).eigenvalues_nonneg i
  have hsumT : ∀ v, ∑ i, (hT v).1.eigenvalues i = 1 := fun v =>
    sum_eigenvalues_eq_one (hT v).1 (hTtr v)
  have hl1 : ∀ v i, (hT v).1.eigenvalues i ≤ 1 := fun v i => by
    rw [← hsumT v]
    exact Finset.single_le_sum (fun j _ => hl0 v j) (Finset.mem_univ i)
  let U : Fin G.n → Fin K → Submodule ℂ (EuclideanSpace ℂ (Fin d)) := fun v t =>
    eigenSpan (hT v).1 fun i => ((t : ℕ) + 1 : ℝ) * h ≤ (hT v).1.eigenvalues i
  let D : Fin K → Submodule ℂ (EuclideanSpace ℂ (Fin d)) := fun t =>
    eigenSpan hS.1 fun j => ((t : ℕ) + 1 : ℝ) * h ≤ b * hS.1.eigenvalues j
  have hfinU : ∀ v t, finrank ℂ (U v t) = (Finset.univ.filter fun i =>
      ((t : ℕ) + 1 : ℝ) * h ≤ (hT v).1.eigenvalues i).card := fun v t => finrank_eigenSpan _ _
  have hfinD : ∀ t, finrank ℂ (D t) = (Finset.univ.filter fun j =>
      ((t : ℕ) + 1 : ℝ) * h ≤ b * hS.1.eigenvalues j).card := fun t => finrank_eigenSpan _ _
  have hUD : ∀ v t, U v t ≤ D t := by
    intro v t
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨i, hi⟩, rfl⟩
    change (hT v).1.eigenvectorBasis i ∈ D t
    rw [← hS.1.eigenvectorBasis.sum_repr' ((hT v).1.eigenvectorBasis i)]
    refine Submodule.sum_mem _ fun j _ => ?_
    by_cases hz : ⟪hS.1.eigenvectorBasis j, (hT v).1.eigenvectorBasis i⟫_ℂ = 0
    · rw [hz, zero_smul]
      exact Submodule.zero_mem _
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, ?_⟩, rfl⟩)
      have hpos : 0 < ((t : ℕ) + 1 : ℝ) * h := by positivity
      have hl : 0 < (hT v).1.eigenvalues i := hpos.trans_le hi
      have hc : 0 < ‖⟪hS.1.eigenvectorBasis j, (hT v).1.eigenvectorBasis i⟫_ℂ‖ ^ 2 :=
        pow_pos (norm_pos_iff.2 hz) 2
      exact hi.trans (hratio v i j (mul_pos hl hc))
  have hrange : ∀ v t, U v t ≤ LinearMap.range (toEuclideanLin (T v)) := by
    intro v t
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨i, hi⟩, rfl⟩
    have hl : 0 < (hT v).1.eigenvalues i :=
      (by positivity : (0 : ℝ) < ((t : ℕ) + 1 : ℝ) * h).trans_le hi
    refine LinearMap.mem_range.2
      ⟨(((hT v).1.eigenvalues i : ℂ))⁻¹ • (hT v).1.eigenvectorBasis i, ?_⟩
    change toEuclideanCLM (𝕜 := ℂ) (T v) (_ • _) = _
    rw [map_smul, toEuclideanCLM_eigenvectorBasis, smul_smul,
      inv_mul_cancel₀ (by exact_mod_cast hl.ne'), one_smul]
  have hUo : ∀ v w, ¬ G.rel v w → ∀ t, U v t ⟂ U w t := by
    intro v w hvw t
    have h0 : (T v)ᴴ * T w = 0 := by rw [(hT v).1.eq, hTo v w hvw]
    exact (isOrtho_range h0).mono (hrange v t) (hrange w t)
  let e : Fin K → EuclideanSpace ℂ (Fin K) := fun t => EuclideanSpace.single t 1
  have he : LinearIndependent ℂ e := EuclideanSpace.orthonormal_single.linearIndependent
  have hfin : ∀ V : Fin K → Submodule ℂ (EuclideanSpace ℂ (Fin d)),
      finrank ℂ (LinearMap.range (tensorFamily e V)) = ∑ t, finrank ℂ (V t) := fun V => by
    rw [LinearMap.finrank_range_of_inj (tensorFamily_injective he V), Module.finrank_pi_fintype]
  let Ut : Fin G.n → Submodule ℂ (EuclideanSpace ℂ (Fin K × Fin d)) := fun v =>
    LinearMap.range (tensorFamily e (U v))
  let W : Submodule ℂ (EuclideanSpace ℂ (Fin K × Fin d)) := LinearMap.range (tensorFamily e D)
  have hUtW : ∀ v, Ut v ≤ W := by
    rintro v _ ⟨x, rfl⟩
    exact ⟨fun t => ⟨x t, hUD v t (x t).2⟩, by rw [tensorFamily_apply, tensorFamily_apply]⟩
  have hUto : ∀ v w, ¬ G.rel v w → Ut v ⟂ Ut w := fun v w hvw =>
    isOrtho_range_tensorFamily e (U v) e (U w) fun t t' => by
      by_cases htt : t = t'
      · subst htt
        exact Or.inr (hUo v w hvw t)
      · exact Or.inl (EuclideanSpace.orthonormal_single.2 htt)
  have hUtfin : ∀ v, finrank ℂ (Ut v) = ∑ i, (Finset.univ.filter fun t : Fin K =>
      ((t : ℕ) + 1 : ℝ) * h ≤ (hT v).1.eigenvalues i).card := fun v => by
    rw [← sum_card_filter_comm (fun (t : Fin K) i => ((t : ℕ) + 1 : ℝ) * h ≤
      (hT v).1.eigenvalues i)]
    exact (hfin (U v)).trans (Finset.sum_congr rfl fun t _ => hfinU v t)
  have hWfin : finrank ℂ W = ∑ j, (Finset.univ.filter fun t : Fin K =>
      ((t : ℕ) + 1 : ℝ) * h ≤ b * hS.1.eigenvalues j).card := by
    rw [← sum_card_filter_comm (fun (t : Fin K) j => ((t : ℕ) + 1 : ℝ) * h ≤
      b * hS.1.eigenvalues j)]
    exact (hfin D).trans (Finset.sum_congr rfl fun t _ => hfinD t)
  have hdimU : ∀ v, 1 / h - d ≤ (finrank ℂ (Ut v) : ℝ) := by
    intro v
    rw [hUtfin, Nat.cast_sum]
    calc (1 / h - d : ℝ) = ∑ i, ((hT v).1.eigenvalues i / h - 1) := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_div, hsumT v]
          simp
      _ ≤ _ := Finset.sum_le_sum fun i _ =>
          le_card_filter_threshold K hh (hl0 v i) ((hl1 v i).trans hKh)
  have hdimW : (finrank ℂ W : ℝ) ≤ b / h := by
    rw [hWfin, Nat.cast_sum]
    calc _ ≤ ∑ j, b * hS.1.eigenvalues j / h := Finset.sum_le_sum fun j _ =>
          card_filter_threshold_le K hh (mul_nonneg hb.le (hS.eigenvalues_pos j).le)
      _ = b / h := by
          rw [← Finset.sum_div, ← Finset.mul_sum, sum_eigenvalues_eq_one hS.1 hStr, mul_one]
  have hdpos : 0 < 1 / h - d := by
    rw [sub_pos, lt_div_iff₀ hh]
    exact hdh
  set r : ℕ := ⌈1 / h - d⌉₊ with hr
  have hrpos : 0 < r := Nat.ceil_pos.2 hdpos
  have hrle : ∀ v, r ≤ finrank ℂ (Ut v) := fun v => Nat.ceil_le.2 (hdimU v)
  choose U' hU'U hU'r using fun v => exists_le_finrank_eq (Ut v) (hrle v)
  have hmem := div_mem_projectiveValues_of_le hrpos U' W (fun v => (hU'U v).trans (hUtW v)) hU'r
    (fun v w hvw => (hUto v w hvw).mono (hU'U v) (hU'U w))
  have e1 : 1 / h - d = (1 - d * h) / h := by
    field_simp
  calc sInf (projectiveValues G.rel) ≤ (finrank ℂ W : ℝ) / r :=
        csInf_le (projectiveValues_bddBelow _) hmem
    _ ≤ (b / h) / (1 / h - d) := div_le_div₀ (by positivity) hdimW hdpos (Nat.le_ceil _)
    _ = b / (1 - d * h) := by rw [e1, div_div_div_cancel_right₀ hh.ne']

end Layers

theorem complementProjectiveRank_le_of_mem_limitRadiusValues {G : Graph} (hG : 0 < G.n) {b : ℝ}
    (hb : b ∈ limitRadiusValues G) : complementProjectiveRank G ≤ b := by
  obtain ⟨-, d, S, T, hS, hStr, hT, hTo, hD⟩ := hb
  have hM : ∀ v, ∃ M, limUnder atTop (fun a : ℝ => expPetzRenyiDivergence a (T v) S) = M ∧
      (∀ i j, 0 < (hT v).1.1.eigenvalues i *
          ‖⟪hS.1.eigenvectorBasis j, (hT v).1.1.eigenvectorBasis i⟫_ℂ‖ ^ 2 →
        (hT v).1.1.eigenvalues i / hS.1.eigenvalues j ≤ M) ∧
      ∃ i j, 0 < (hT v).1.1.eigenvalues i *
          ‖⟪hS.1.eigenvectorBasis j, (hT v).1.1.eigenvectorBasis i⟫_ℂ‖ ^ 2 ∧
        (hT v).1.1.eigenvalues i / hS.1.eigenvalues j = M := fun v => by
    obtain ⟨M, hMt, h1, h2⟩ := tendsto_expPetzRenyiDivergence (hT v).1 (hT v).2 hS
    exact ⟨M, hMt.limUnder_eq, h1, h2⟩
  have hratio : ∀ v i j, 0 < (hT v).1.1.eigenvalues i *
      ‖⟪hS.1.eigenvectorBasis j, (hT v).1.1.eigenvectorBasis i⟫_ℂ‖ ^ 2 →
      (hT v).1.1.eigenvalues i ≤ b * hS.1.eigenvalues j := by
    intro v i j hij
    obtain ⟨M, hMeq, h1, -⟩ := hM v
    have h2 := (h1 i j hij).trans (hMeq ▸ hD v)
    rwa [div_le_iff₀ (hS.eigenvalues_pos j)] at h2
  have hbpos : 0 < b := by
    obtain ⟨M, hMeq, -, i, j, hij, hMi⟩ := hM ⟨0, hG⟩
    have hl : 0 < (hT ⟨0, hG⟩).1.1.eigenvalues i := by
      rcases ((hT ⟨0, hG⟩).1.eigenvalues_nonneg i).lt_or_eq with h | h
      · exact h
      · rw [← h, zero_mul] at hij
        exact absurd hij (lt_irrefl 0)
    have hMpos : 0 < M := hMi ▸ div_pos hl (hS.eigenvalues_pos j)
    exact hMpos.trans_le (hMeq ▸ hD ⟨0, hG⟩)
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · subst h0
      have := (hT ⟨0, hG⟩).2
      simp [Matrix.trace] at this
    · exact h0
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have key : ∀ h : ℝ, 0 < h → d * h < 1 → complementProjectiveRank G ≤ b / (1 - d * h) :=
    fun h hh hdh => by
      rw [complementProjectiveRank_eq]
      exact sInf_projectiveValues_le_of_layers hS hStr (fun v => (hT v).1) (fun v => (hT v).2)
        hTo hbpos hratio hh hdh
  have htend : Tendsto (fun h : ℝ => b / (1 - d * h)) (𝓝[>] 0) (𝓝 b) := by
    have hc : ContinuousAt (fun h : ℝ => b / (1 - d * h)) 0 :=
      continuousAt_const.div (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
        (by simp)
    have h2 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using h2
  refine ge_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / d by positivity)] with h hh
  refine key h hh.1 ?_
  have h3 := hh.2
  rw [lt_div_iff₀ hdR] at h3
  linarith

theorem petzRenyiLimitRadius_eq_complementProjectiveRank :
    petzRenyiLimitRadius = complementProjectiveRank := funext fun G => by
  refine le_antisymm (petzRenyiLimitRadius_le G) ?_
  rw [petzRenyiLimitRadius_eq]
  rcases Nat.eq_zero_or_pos G.n with hG | hG
  · have : IsEmpty (Fin G.n) := by
      rw [hG]
      infer_instance
    rw [complementProjectiveRank_eq, sInf_projectiveValues_of_isEmpty]
    exact le_csInf ⟨0, zero_mem_limitRadiusValues hG⟩ fun b hb => hb.1
  · exact le_csInf ((projectiveValues_nonempty G.refl).mono
      (projectiveValues_subset_limitRadiusValues hG))
      fun b hb => complementProjectiveRank_le_of_mem_limitRadiusValues hG hb

theorem petzRenyiLimitRadiusEq : PetzRenyiLimitRadiusEq :=
  ⟨fun _ _ _ hT htr hS => exists_tendsto_expPetzRenyiDivergence hT htr hS,
    petzRenyiLimitRadius_eq_complementProjectiveRank⟩


end B0189

end
