module

public import B0156.Reduction.ExpanderBlockSparsifier

@[expose] public section

namespace B0156

open Matrix Finset
open scoped MatrixOrder ComplexOrder

variable {n : ℕ}

section Partition

variable {H : Finset (Fin n × Fin n)} {B : Finset (Finset (Fin n × Fin n))}

lemma sum_eq_sum_blocks (hB1 : ∀ F ∈ B, F ⊆ H)
    (hB2 : ∀ F ∈ B, ∀ F' ∈ B, F ≠ F' → Disjoint F F') (hB3 : ∀ T ∈ H, ∃ F ∈ B, T ∈ F)
    (f : Fin n × Fin n → ℝ) : ∑ T ∈ H, f T = ∑ F ∈ B, ∑ T ∈ F, f T := by
  have hH : H = B.biUnion id := by
    ext T
    simp only [mem_biUnion, id_eq]
    constructor
    · intro hT
      obtain ⟨F, hF, hTF⟩ := hB3 T hT
      exact ⟨F, hF, hTF⟩
    · rintro ⟨F, hF, hTF⟩
      exact hB1 F hF hTF
  rw [hH]
  exact sum_biUnion fun F hF F' hF' hne => hB2 F hF F' hF' hne

lemma exchangeForm_sum_blocks (s : Fin n → ℝ) (hB1 : ∀ F ∈ B, F ⊆ H)
    (wb : Finset (Fin n × Fin n) → Fin n × Fin n → ℝ) (hwb : ∀ F ∈ B, ∀ T, T ∉ F → wb F T = 0)
    (ψ : Config n → ℂ) :
    exchangeForm s H (fun T => ∑ F ∈ B, wb F T) ψ = ∑ F ∈ B, exchangeForm s F (wb F) ψ := by
  unfold exchangeForm
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun F hF => ?_
  exact (sum_subset (hB1 F hF) fun T _ hT => by rw [hwb F hF T hT, zero_mul]).symm

end Partition

lemma block_bound_le {c₂ c₃ X lg ℓ1 L4 Lv P ε : ℝ} (hX : 1 ≤ X)
    (hℓ0 : 0 ≤ ℓ1) (hℓ : ℓ1 ≤ c₂ * lg) (hL40 : 0 ≤ L4) (hL4 : L4 ≤ c₃ * lg) (hLv0 : 0 ≤ Lv)
    (hLv : Lv ≤ lg) (hP0 : 0 ≤ P) (hP : P ≤ 4 * X) :
    288 * ℓ1 * (max 1 X * L4 + (6 * max 1 X + 4 * P) * Lv) / ε ^ 2 + 1 ≤
      288 * c₂ * (c₃ + 22) * X * lg ^ 2 / ε ^ 2 + 1 := by
  rw [max_eq_right hX]
  have hX0 : 0 ≤ X := by linarith
  have h1 : X * L4 + (6 * X + 4 * P) * Lv ≤ (c₃ + 22) * X * lg := by
    nlinarith [mul_le_mul_of_nonneg_left hL4 hX0, mul_le_mul_of_nonneg_left hLv hX0,
      mul_le_mul hP hLv hLv0 (by linarith : (0 : ℝ) ≤ 4 * X)]
  have hQ0 : 0 ≤ X * L4 + (6 * X + 4 * P) * Lv := by positivity
  have h2 : 288 * ℓ1 * (X * L4 + (6 * X + 4 * P) * Lv) ≤
      288 * c₂ * (c₃ + 22) * X * lg ^ 2 := by
    have := mul_le_mul hℓ h1 hQ0 (le_trans hℓ0 hℓ)
    nlinarith
  have h3 := div_le_div_of_nonneg_right h2 (sq_nonneg ε)
  linarith

theorem weightedBlockSparsification : ∀ K : ℝ, 1 ≤ K → ∀ k : ℕ, ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ (L : Finset (Fin n)) (α β : Fin k → ℝ),
    (∀ ν, 1 ≤ α ν ∧ α ν ≤ K ∧ 1 ≤ β ν ∧ β ν ≤ K) → ∀ H : Finset (Fin n × Fin n),
    (∀ T ∈ H, T.1 ∈ L ∧ T.2 ∉ L) → ∀ w₀ : Fin n × Fin n → ℝ, (∀ T ∈ H, 1 ≤ w₀ T ∧ w₀ T ≤ 2) →
    ∃ w, IsSimultaneousSparsifier (fun ν => twoValued L (α ν) (β ν)) H w₀ w ε ∧
      (supportCard H w : ℝ) ≤ C * (vertexSet H).card * Real.log (2 * n) ^ 6 / ε ^ 2 := by
  intro K hK k
  have hτ : (1 : ℝ) < Real.sqrt (8 / 7) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt K hτ
  obtain ⟨C₀, hC₀def⟩ : ∃ C₀ : ℝ, C₀ = 146 * (2 * (64 / 49)) ^ m := ⟨_, rfl⟩
  have hCB : ∀ v, ComparisonBound v K C₀ := fun v => by
    rw [hC₀def]
    exact comparisonBound_mono (comparisonBound_pow (n := v) m) hm.le
  have hC₀1 : 1 ≤ C₀ := by
    rw [hC₀def]
    have : (1 : ℝ) ≤ (2 * (64 / 49)) ^ m := one_le_pow₀ (by norm_num)
    linarith
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = 262144 * C₀ * K ^ 2 := ⟨_, rfl⟩
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have hc₁1 : 1 ≤ c₁ := by
    rw [hc₁]
    have := one_le_mul_of_one_le_of_one_le hC₀1 hK2
    linarith
  obtain ⟨c₂, hc₂⟩ : ∃ c₂ : ℝ, c₂ = (Real.log (4 * c₁) + 4) / Real.log 2 + 1 := ⟨_, rfl⟩
  obtain ⟨c₃, hc₃⟩ : ∃ c₃ : ℝ, c₃ = Real.log (4 * (k + 1)) + c₂ := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 288 * c₂ * (c₃ + 22) * c₁ := ⟨_, rfl⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4c : 0 ≤ Real.log (4 * c₁) := Real.log_nonneg (by linarith)
  have hlog4k : 0 ≤ Real.log (4 * (k + 1)) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  have hc₂0 : 0 ≤ c₂ := by
    rw [hc₂]
    positivity
  have hc₃0 : 0 ≤ c₃ := by
    rw [hc₃]
    positivity
  have hD0 : 0 ≤ D := by
    rw [hD]
    have : 0 ≤ c₁ := by linarith
    positivity
  refine ⟨3 * D + 3, fun n hn ε hε hε1 L α β hαβ H hH w₀ hw₀ => ?_⟩
  classical
  obtain ⟨lg, hlg⟩ : ∃ lg : ℝ, lg = Real.log (2 * n) := ⟨_, rfl⟩
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlg1 : 1 ≤ lg := by
    rw [hlg, Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    linarith
  have hΛ : (0 : ℝ) < 16 * lg := by linarith
  have hdist : DistinctPairs H := fun T hT h => (hH T hT).2 (h ▸ (hH T hT).1)
  obtain ⟨B, hB1, hB2, hB3, hB4⟩ := exists_expanderDecomposition hn hdist
  rw [← hlg] at hB1 hB4
  have hblock : ∀ F ∈ B, ∃ w, IsSimultaneousSparsifier (fun ν => twoValued L (α ν) (β ν)) F w₀ w ε ∧
      (supportCard F w : ℝ) ≤ D * (vertexSet F).card * lg ^ 5 / ε ^ 2 + 1 := by
    intro F hF
    obtain ⟨hFH, hFne, hFexp⟩ := hB1 F hF
    have hv2 := two_le_card_vertexSet (distinctPairs_mono hFH hdist) hFne
    have hvr : (2 : ℝ) ≤ (vertexSet F).card := by exact_mod_cast hv2
    have hvn : ((vertexSet F).card : ℝ) ≤ n := by
      have := card_le_univ (vertexSet F)
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = c₁ * (vertexSet F).card * lg ^ 3 := ⟨_, rfl⟩
    have hX1 : 1 ≤ X := by
      rw [hX]
      have h0 : (1 : ℝ) ≤ lg ^ 3 := one_le_pow₀ hlg1
      have h1 : (1 : ℝ) ≤ c₁ * (vertexSet F).card :=
        one_le_mul_of_one_le_of_one_le hc₁1 (by linarith)
      exact one_le_mul_of_one_le_of_one_le h1 h0
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℕ, ℓ = Nat.log 2 ⌈X⌉₊ + 1 := ⟨_, rfl⟩
    have hceil0 : ⌈X⌉₊ ≠ 0 := (Nat.ceil_pos.mpr (by linarith)).ne'
    have hXℓ : X < 2 ^ ℓ := by
      have h1 : ⌈X⌉₊ < 2 ^ ℓ := by
        rw [hℓ]
        exact Nat.lt_pow_succ_log_self (by norm_num) _
      have h2 : X ≤ ⌈X⌉₊ := Nat.le_ceil X
      have h3 : ((⌈X⌉₊ : ℕ) : ℝ) < ((2 ^ ℓ : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at h3
      linarith
    have hℓX : (2 : ℝ) ^ ℓ ≤ 4 * X := by
      have h1 : 2 ^ Nat.log 2 ⌈X⌉₊ ≤ ⌈X⌉₊ := Nat.pow_log_le_self 2 hceil0
      have h2 : ((2 ^ Nat.log 2 ⌈X⌉₊ : ℕ) : ℝ) ≤ ((⌈X⌉₊ : ℕ) : ℝ) := by exact_mod_cast h1
      have h3 : ((⌈X⌉₊ : ℕ) : ℝ) < X + 1 := Nat.ceil_lt_add_one (by linarith)
      push_cast at h2
      rw [hℓ, pow_succ]
      linarith
    have hΛX : 64 * C₀ * K ^ 2 * (16 * lg) ^ 3 * (vertexSet F).card = X := by
      rw [hX, hc₁]
      ring
    have hℓ' : 64 * C₀ * K ^ 2 * (16 * lg) ^ 3 * (vertexSet F).card < 2 ^ ℓ := by
      rw [hΛX]
      exact hXℓ
    obtain ⟨w, hw, hcnt⟩ := exists_expanderBlock_sparsifier hK (by linarith) hCB α β hαβ L hΛ F
      (fun T hT => hH T (hFH hT)) hFne hFexp w₀ (fun T hT => hw₀ T (hFH hT)) hε hε1.le hℓ'
    rw [hΛX] at hcnt
    refine ⟨w, hw, hcnt.trans ?_⟩
    have hlogv : Real.log (vertexSet F).card ≤ lg := by
      rw [hlg]
      exact Real.log_le_log (by linarith) (by linarith)
    have hloglg : Real.log lg ≤ lg := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < lg)
      linarith
    have hlog4X : Real.log (4 * X) =
        Real.log (4 * c₁) + Real.log (vertexSet F).card + 3 * Real.log lg := by
      rw [hX, show 4 * (c₁ * (vertexSet F).card * lg ^ 3) =
        4 * c₁ * (vertexSet F).card * lg ^ 3 by ring,
        Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow]
      push_cast
      ring
    have hℓlog : (ℓ : ℝ) * Real.log 2 ≤ Real.log (4 * X) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) hℓX
    have hℓ1 : (ℓ : ℝ) + 1 ≤ c₂ * lg := by
      have h1 : (ℓ : ℝ) ≤ (Real.log (4 * c₁) + 4 * lg) / Real.log 2 := by
        rw [le_div_iff₀ hlog2]
        linarith
      have h2 : (Real.log (4 * c₁) + 4 * lg) / Real.log 2 ≤
          (Real.log (4 * c₁) + 4) * lg / Real.log 2 :=
        div_le_div_of_nonneg_right (by linarith [le_mul_of_one_le_right hlog4c hlg1]) hlog2.le
      have e : c₂ * lg = (Real.log (4 * c₁) + 4) * lg / Real.log 2 + lg := by
        rw [hc₂]
        field_simp
      rw [e]
      linarith
    have hL4 : Real.log (4 * (k + 1) * (ℓ + 1)) ≤ c₃ * lg := by
      rw [Real.log_mul (by positivity) (by positivity)]
      have h1 : Real.log ((ℓ : ℝ) + 1) ≤ (ℓ : ℝ) + 1 := by
        have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ℓ + 1)
        linarith
      have h2 : Real.log (4 * (k + 1)) ≤ Real.log (4 * (k + 1)) * lg :=
        le_mul_of_one_le_right hlog4k hlg1
      rw [hc₃]
      linarith
    have hL40 : 0 ≤ Real.log (4 * (k + 1) * (ℓ + 1)) :=
      Real.log_nonneg (one_le_mul_of_one_le_of_one_le
        (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
        (by linarith [(Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ)]))
    have hLv0 : 0 ≤ Real.log ((vertexSet F).card + 1) := Real.log_nonneg (by linarith)
    have hLv : Real.log ((vertexSet F).card + 1) ≤ lg := by
      rw [hlg]
      exact Real.log_le_log (by linarith) (by linarith)
    refine (block_bound_le hX1 (by positivity) hℓ1 hL40 hL4 hLv0 hLv (by positivity)
      hℓX).trans (le_of_eq ?_)
    rw [hX, hD]
    ring
  choose! wb hwb using hblock
  have hwb0 : ∀ F ∈ B, ∀ T, T ∉ F → wb F T = 0 := fun F hF T hT => (hwb F hF).1.2.1 T hT
  have hBH : ∀ F ∈ B, F ⊆ H := fun F hF => (hB1 F hF).1
  refine ⟨fun T => ∑ F ∈ B, wb F T, ⟨fun T => sum_nonneg fun F hF => (hwb F hF).1.1 T,
    fun T hT => sum_eq_zero fun F hF => hwb0 F hF T fun h => hT (hBH F hF h),
    fun ν ψ => ?_⟩, ?_⟩
  · rw [exchangeForm_sum_blocks _ hBH wb hwb0]
    have h1 : exchangeForm (twoValued L (α ν) (β ν)) H w₀ ψ =
        ∑ F ∈ B, exchangeForm (twoValued L (α ν) (β ν)) F w₀ ψ := by
      unfold exchangeForm
      exact sum_eq_sum_blocks hBH hB2 hB3 _
    rw [h1, mul_sum, mul_sum]
    exact ⟨sum_le_sum fun F hF => ((hwb F hF).1.2.2 ν ψ).1,
      sum_le_sum fun F hF => ((hwb F hF).1.2.2 ν ψ).2⟩
  · have hsub : (H.filter fun T => (∑ F ∈ B, wb F T) ≠ 0) ⊆
        B.biUnion fun F => F.filter fun T => wb F T ≠ 0 := by
      intro T hT
      obtain ⟨-, hT0⟩ := mem_filter.mp hT
      obtain ⟨F, hF, hFT⟩ := exists_ne_zero_of_sum_ne_zero hT0
      have hTF : T ∈ F := by
        by_contra h
        exact hFT (hwb0 F hF T h)
      exact mem_biUnion.mpr ⟨F, hF, mem_filter.mpr ⟨hTF, hFT⟩⟩
    have hcard : (supportCard H fun T => ∑ F ∈ B, wb F T) ≤ ∑ F ∈ B, supportCard F (wb F) :=
      (card_le_card hsub).trans card_biUnion_le
    have hsumv : (∑ F ∈ B, ((vertexSet F).card : ℝ)) ≤ 3 * lg * (vertexSet H).card := hB4
    have hBcard : (B.card : ℝ) ≤ ∑ F ∈ B, ((vertexSet F).card : ℝ) := by
      rw [card_eq_sum_ones, Nat.cast_sum]
      refine sum_le_sum fun F hF => ?_
      have := two_le_card_vertexSet (distinctPairs_mono (hBH F hF) hdist) (hB1 F hF).2.1
      have h2 : (2 : ℝ) ≤ (vertexSet F).card := by exact_mod_cast this
      push_cast
      linarith
    have hε2 : 0 < ε ^ 2 := by positivity
    have hε21 : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1.le
    have hlg5 : 0 ≤ lg ^ 5 := by positivity
    have hsum : (∑ F ∈ B, (supportCard F (wb F) : ℝ)) ≤
        D * lg ^ 5 / ε ^ 2 * ∑ F ∈ B, ((vertexSet F).card : ℝ) + B.card := by
      calc (∑ F ∈ B, (supportCard F (wb F) : ℝ)) ≤
            ∑ F ∈ B, (D * (vertexSet F).card * lg ^ 5 / ε ^ 2 + 1) :=
            sum_le_sum fun F hF => (hwb F hF).2
        _ = _ := by
            rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, mul_sum]
            congr 1
            refine sum_congr rfl fun F _ => ?_
            ring
    have hcoef : 0 ≤ D * lg ^ 5 / ε ^ 2 := by positivity
    obtain ⟨V, hV⟩ : ∃ V : ℝ, V = (vertexSet H).card := ⟨_, rfl⟩
    rw [← hV] at hsumv
    have hV0 : 0 ≤ V := by
      rw [hV]
      exact Nat.cast_nonneg _
    have hfin : D * lg ^ 5 / ε ^ 2 * ∑ F ∈ B, ((vertexSet F).card : ℝ) + B.card ≤
        (3 * D + 3) * (vertexSet H).card * Real.log (2 * n) ^ 6 / ε ^ 2 := by
      rw [← hlg, ← hV]
      have h1 : D * lg ^ 5 / ε ^ 2 * ∑ F ∈ B, ((vertexSet F).card : ℝ) ≤
          D * lg ^ 5 / ε ^ 2 * (3 * lg * V) := mul_le_mul_of_nonneg_left hsumv hcoef
      have h2 : (B.card : ℝ) ≤ 3 * lg * V := hBcard.trans hsumv
      have h3 : 3 * lg * V ≤ 3 * V * lg ^ 6 / ε ^ 2 := by
        rw [le_div_iff₀ hε2]
        have h6 : lg ≤ lg ^ 6 := by
          calc lg = lg ^ 1 := (pow_one lg).symm
            _ ≤ lg ^ 6 := pow_le_pow_right₀ hlg1 (by norm_num)
        have hlgn : 0 ≤ 3 * lg * V := by positivity
        have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ 3 * V)
        calc 3 * lg * V * ε ^ 2 ≤ 3 * lg * V * 1 := mul_le_mul_of_nonneg_left hε21 hlgn
          _ ≤ 3 * V * lg ^ 6 := by linarith
      have e : D * lg ^ 5 / ε ^ 2 * (3 * lg * V) + 3 * V * lg ^ 6 / ε ^ 2 =
          (3 * D + 3) * V * lg ^ 6 / ε ^ 2 := by
        field_simp
      linarith
    calc (supportCard H (fun T => ∑ F ∈ B, wb F T) : ℝ) ≤
          ∑ F ∈ B, (supportCard F (wb F) : ℝ) := by exact_mod_cast hcard
      _ ≤ _ := hsum.trans hfin

theorem bipartiteUnitSparsification : BipartiteUnitSparsification := by
  intro K hK k
  obtain ⟨C, hC⟩ := weightedBlockSparsification K hK k
  refine ⟨max C 0, fun n hn ε hε hε1 L α β hαβ H hH => ?_⟩
  obtain ⟨w, hw, hcard⟩ := hC n hn ε hε hε1 L α β hαβ H hH 1 fun T _ => ⟨le_rfl, one_le_two⟩
  refine ⟨w, hw, hcard.trans ?_⟩
  have hV : ((vertexSet H).card : ℝ) ≤ n := by
    have := card_le_univ (vertexSet H)
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have hL : 0 ≤ Real.log (2 * n) ^ 6 / ε ^ 2 := by positivity
  have h1 : C * (vertexSet H).card ≤ max C 0 * n :=
    le_trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left hV (le_max_right C 0))
  have h2 := mul_le_mul_of_nonneg_right h1 hL
  calc C * (vertexSet H).card * Real.log (2 * n) ^ 6 / ε ^ 2 =
        C * (vertexSet H).card * (Real.log (2 * n) ^ 6 / ε ^ 2) := by ring
    _ ≤ max C 0 * n * (Real.log (2 * n) ^ 6 / ε ^ 2) := h2
    _ = max C 0 * n * Real.log (2 * n) ^ 6 / ε ^ 2 := by ring

end B0156
