module

public import B0061.RandomSubmatrix
public import B0061.Binomial

@[expose] public section

namespace B0061

open Finset Matrix Filter Topology B0034.Statements B0061.Statements Real

section Count

variable {K : Type*} [Field K] {n : ℕ}

theorem minorCountOfSize_eq [DecidableEq K] (B : Matrix (Fin n) (Fin n) K) (p : ℕ) :
    minorCountOfSize B p = ((univ : Finset (Finset (Fin n) × Finset (Fin n))).filter
      fun q => q.1.card = p ∧ minor B q.1 q.2 ≠ 0).card := by
  unfold minorCountOfSize
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem minorCountOfSize_le (B : Matrix (Fin n) (Fin n) K) (p : ℕ) :
    minorCountOfSize B p ≤ n.choose p ^ 2 := by
  classical
  rw [minorCountOfSize_eq]
  calc _ ≤ (powersetCard p (univ : Finset (Fin n)) ×ˢ powersetCard p univ).card := by
        refine Finset.card_le_card fun q hq => ?_
        rw [Finset.mem_filter] at hq
        have h2 := ((B0034.minor_ne_zero_iff B q.1 q.2).mp hq.2.2).1
        rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
        exact ⟨⟨Finset.subset_univ _, hq.2.1⟩, ⟨Finset.subset_univ _, h2.symm.trans hq.2.1⟩⟩
    _ = n.choose p ^ 2 := by
        rw [Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, sq]

theorem minorCountOfSize_le_minorCount (B : Matrix (Fin n) (Fin n) K) (p : ℕ) :
    minorCountOfSize B p ≤ minorCount B := by
  unfold minorCountOfSize minorCount
  refine Nat.card_le_card_of_injective (fun q => ⟨q.1, q.2.2⟩) fun a b h => ?_
  have h1 := congrArg Subtype.val h
  exact Subtype.ext h1

theorem minorCount_le_four_pow (B : Matrix (Fin n) (Fin n) K) : minorCount B ≤ 4 ^ n := by
  unfold minorCount
  calc Nat.card {q : Finset (Fin n) × Finset (Fin n) // minor B q.1 q.2 ≠ 0} ≤
        Nat.card (Finset (Fin n) × Finset (Fin n)) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    _ = 4 ^ n := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, mul_pow, Nat.card_eq_fintype_card, Fintype.card_prod,
        Fintype.card_finset, Fintype.card_fin]

theorem minor_ne_zero_iff_of_perm {N : ℕ} (τ : Equiv.Perm (Fin N)) (c : Fin N → K)
    (hc : ∀ x, c x ≠ 0) {B : Matrix (Fin N) (Fin N) K}
    (hB : ∀ x y, B x y = if y = τ x then c x else 0) (I J : Finset (Fin N)) :
    minor B I J ≠ 0 ↔ J = I.map τ.toEmbedding := by
  have h1 := subRank_add_card_compl B I J
  rw [cfgRank_of_perm τ c hc hB] at h1
  have hU : ∀ x, x ∈ J.map τ.symm.toEmbedding ↔ τ x ∈ J := fun x => by
    rw [Finset.mem_map_equiv, Equiv.symm_symm]
  have h2 := Finset.card_add_card_compl I
  rw [B0034.minor_ne_zero_iff]
  change I.card = J.card ∧ subRank B I J = I.card ↔ _
  constructor
  · rintro ⟨hIJ, hr⟩
    have hcard : (Iᶜ ∪ J.map τ.symm.toEmbedding).card = Fintype.card (Fin N) := by
      rw [← h1, hr, h2]
    have huniv := Finset.eq_univ_of_card _ hcard
    have hle : I.map τ.toEmbedding ⊆ J := fun y hy => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
      have hxu : x ∈ Iᶜ ∪ J.map τ.symm.toEmbedding := by
        rw [huniv]
        exact Finset.mem_univ x
      rcases Finset.mem_union.mp hxu with h | h
      · exact absurd hx (Finset.mem_compl.mp h)
      · exact (hU x).mp h
    exact (Finset.eq_of_subset_of_card_le hle ((Finset.card_map _).trans hIJ).symm.le).symm
  · rintro rfl
    refine ⟨(Finset.card_map _).symm, ?_⟩
    have hUI : (I.map τ.toEmbedding).map τ.symm.toEmbedding = I := by
      ext x
      rw [hU, Finset.mem_map_equiv, Equiv.symm_apply_apply]
    rw [hUI, Finset.union_comm, Finset.union_compl, Finset.card_univ] at h1
    omega

theorem monomial_minorCount {d : ℕ} {A : Matrix (Fin d) (Fin d) K} (hA : IsMonomial A)
    (k : ℕ) : minorCount (kronPow A k) = 2 ^ d ^ k := by
  obtain ⟨τ, c, hc, hB⟩ := kronPow_of_isMonomial hA k
  have e : {q : Finset (Fin (d ^ k)) × Finset (Fin (d ^ k)) // q.2 = q.1.map τ.toEmbedding} ≃
      Finset (Fin (d ^ k)) :=
    { toFun := fun q => q.1.1
      invFun := fun I => ⟨(I, I.map τ.toEmbedding), rfl⟩
      left_inv := fun q => by
        obtain ⟨⟨I, J⟩, h⟩ := q
        dsimp only at h
        subst h
        rfl
      right_inv := fun I => rfl }
  have e1 : {q : Finset (Fin (d ^ k)) × Finset (Fin (d ^ k)) // minor (kronPow A k) q.1 q.2 ≠ 0} ≃
      {q : Finset (Fin (d ^ k)) × Finset (Fin (d ^ k)) // q.2 = q.1.map τ.toEmbedding} :=
    Equiv.subtypeEquivRight fun q => minor_ne_zero_iff_of_perm τ c hc hB q.1 q.2
  unfold minorCount
  rw [Nat.card_congr e1, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_finset,
    Fintype.card_fin]

theorem exists_minor_near {B : Matrix (Fin n) (Fin n) K} (hB : IsUnit B) {I J : Finset (Fin n)}
    (hIJ : I.card = J.card) : ∃ I' : Finset (Fin n), I'.card = I.card ∧
      (symmDiff I I').card ≤ 2 * (I.card - subRank B I J) ∧ minor B I' J ≠ 0 := by
  classical
  obtain ⟨R, S, hRI, hSJ, hR, -, hm⟩ := B0034.exists_minor_ne_zero B I J
  change R.card = subRank B I J at hR
  have hRS := (B0034.minor_ne_zero_iff B R S).mp hm
  have hrankR : (B.submatrix ((↑) : R → Fin n) ((↑) : J → Fin n)).rank = R.card := by
    apply le_antisymm
    · exact (Matrix.rank_le_card_height _).trans_eq (Fintype.card_coe R)
    · rw [← hRS.2]
      exact Matrix.rank_submatrix_le (B.submatrix ((↑) : R → Fin n) ((↑) : J → Fin n)) id
        (fun j : S => (⟨j, hSJ j.2⟩ : J))
  have hliR : LinearIndepOn K (B.submatrix id ((↑) : J → Fin n)).row (↑R : Set (Fin n)) := by
    have h : LinearIndependent K (B.submatrix ((↑) : R → Fin n) ((↑) : J → Fin n)).row := by
      rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_coe, Set.finrank,
        ← Matrix.rank_eq_finrank_span_row, hrankR]
    exact h
  obtain ⟨b, -, hRb, hspan, hb⟩ := exists_linearIndepOn_extension hliR (Set.subset_univ _)
  obtain ⟨I', hI'⟩ : ∃ I' : Finset (Fin n), (I' : Set (Fin n)) = b :=
    ⟨(Set.toFinite b).toFinset, Set.Finite.coe_toFinset _⟩
  subst hI'
  have hRI' : R ⊆ I' := Finset.coe_subset.mp hRb
  have hli' : LinearIndependent K (B.submatrix ((↑) : I' → Fin n) ((↑) : J → Fin n)).row := hb
  have hrank' : (B.submatrix ((↑) : I' → Fin n) ((↑) : J → Fin n)).rank = I'.card := by
    rw [hli'.rank_matrix, Fintype.card_coe]
  have hJ : (B.submatrix id ((↑) : J → Fin n)).rank = J.card := by
    have hBt : IsUnit Bᵀ := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
      exact hB
    have h := B0034.rank_rows_of_isUnit Bᵀ hBt J
    rw [← Matrix.transpose_submatrix, Matrix.rank_transpose] at h
    exact h
  have e : Set.range (B.submatrix ((↑) : I' → Fin n) ((↑) : J → Fin n)).row =
      (B.submatrix id ((↑) : J → Fin n)).row '' ↑I' := by
    ext v
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, x.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  have hle1 : J.card ≤ I'.card := by
    rw [← hJ, ← hrank', Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row, e]
    refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
    rintro v ⟨x, rfl⟩
    exact hspan ⟨x, Set.mem_univ x, rfl⟩
  have hle2 : I'.card ≤ J.card := by
    have h := (Matrix.rank_le_card_width
      (B.submatrix ((↑) : I' → Fin n) ((↑) : J → Fin n))).trans_eq (Fintype.card_coe J)
    rw [hrank'] at h
    exact h
  have hI'J : I'.card = J.card := le_antisymm hle2 hle1
  refine ⟨I', hI'J.trans hIJ.symm, ?_, (B0034.minor_ne_zero_iff B I' J).mpr ⟨hI'J, hrank'⟩⟩
  have hRc : R.card ≤ I.card := Finset.card_le_card hRI
  calc (symmDiff I I').card ≤ (I \ I').card + (I' \ I).card := by
        rw [Finset.symmDiff_def]
        exact Finset.card_union_le _ _
    _ ≤ (I \ R).card + (I' \ R).card :=
        add_le_add (Finset.card_le_card (Finset.sdiff_subset_sdiff (subset_refl I) hRI'))
          (Finset.card_le_card (Finset.sdiff_subset_sdiff (subset_refl I') hRI))
    _ = 2 * (I.card - subRank B I J) := by
        rw [Finset.card_sdiff_of_subset hRI, Finset.card_sdiff_of_subset hRI']
        omega

theorem minorCountOfSize_ge [DecidableEq K] {B : Matrix (Fin n) (Fin n) K} (hB : IsUnit B)
    (hn : 0 < n) {L : ℕ} (hL : L ≤ n) {ε γ : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 4)
    (hγ : γ ≤ ε / 2) (hU : uniformAvg L L (fun I J => (L : ℝ) - subRank B I J) ≤ γ * n) :
    (n.choose L : ℝ) ^ 2 / (2 * exp (n * binEntropy (2 * ε))) ≤ minorCountOfSize B L := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨PP, hPP⟩ : ∃ PP : Finset (Finset (Fin n) × Finset (Fin n)),
      PP = powersetCard L univ ×ˢ powersetCard L univ := ⟨_, rfl⟩
  have hPPc : (PP.card : ℝ) = (n.choose L : ℝ) ^ 2 := by
    rw [hPP, Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      Nat.cast_mul, sq]
  have hr : ∀ q ∈ PP, (subRank B q.1 q.2 : ℝ) ≤ L := fun q hq => by
    rw [hPP, Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hq
    rw [← hq.1.2]
    exact_mod_cast subRank_le_card_left B q.1 q.2
  have hsum : ∑ q ∈ PP, ((L : ℝ) - subRank B q.1 q.2) ≤ (n.choose L : ℝ) ^ 2 * (γ * n) := by
    have h := uniformAvg_mul_choose hL hL (fun I J => (L : ℝ) - subRank B I J)
    rw [hPP]
    simp only [Finset.sum_product]
    rw [← h, ← sq]
    exact mul_le_mul_of_nonneg_left hU (by positivity)
  obtain ⟨G, hG⟩ : ∃ G, G = PP.filter fun q => (L : ℝ) - subRank B q.1 q.2 ≤ ε * n :=
    ⟨_, rfl⟩
  have hεn : 0 < ε * n := mul_pos hε0 hnR
  have hbad : ((PP.filter fun q => ¬ ((L : ℝ) - subRank B q.1 q.2 ≤ ε * n)).card : ℝ) *
      (ε * n) ≤ (n.choose L : ℝ) ^ 2 * (γ * n) := by
    refine le_trans ?_ hsum
    calc ((PP.filter fun q => ¬ ((L : ℝ) - subRank B q.1 q.2 ≤ ε * n)).card : ℝ) * (ε * n) =
          ∑ q ∈ PP.filter (fun q => ¬ ((L : ℝ) - subRank B q.1 q.2 ≤ ε * n)), ε * n := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ q ∈ PP.filter (fun q => ¬ ((L : ℝ) - subRank B q.1 q.2 ≤ ε * n)),
            ((L : ℝ) - subRank B q.1 q.2) :=
          Finset.sum_le_sum fun q hq => le_of_lt (not_le.mp (Finset.mem_filter.mp hq).2)
      _ ≤ ∑ q ∈ PP, ((L : ℝ) - subRank B q.1 q.2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q hq _ =>
            sub_nonneg.mpr (hr q hq)
  have hGc : (n.choose L : ℝ) ^ 2 / 2 ≤ G.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := PP)
      (fun q => (L : ℝ) - subRank B q.1 q.2 ≤ ε * n)
    have h1' : (G.card : ℝ) +
        ((PP.filter fun q => ¬ ((L : ℝ) - subRank B q.1 q.2 ≤ ε * n)).card : ℝ) =
          (n.choose L : ℝ) ^ 2 := by
      rw [hG, ← hPPc]
      exact_mod_cast h1
    have h3 : (n.choose L : ℝ) ^ 2 * (γ * n) ≤ (n.choose L : ℝ) ^ 2 * (ε / 2 * n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hγ hnR.le) (by positivity)
    have h4 : ((PP.filter fun q => ¬ ((L : ℝ) - subRank B q.1 q.2 ≤ ε * n)).card : ℝ) * 2 *
        (ε * n) ≤ (n.choose L : ℝ) ^ 2 * (ε * n) := by linarith
    have h5 := le_of_mul_le_mul_right h4 hεn
    linarith
  have hex : ∀ q : Finset (Fin n) × Finset (Fin n), ∃ I' : Finset (Fin n), q ∈ G →
      I'.card = L ∧ (symmDiff q.1 I').card ≤ ⌊2 * ε * n⌋₊ ∧ minor B I' q.2 ≠ 0 := by
    intro q
    by_cases hq : q ∈ G
    · rw [hG, Finset.mem_filter] at hq
      have hq1 := hq.1
      rw [hPP, Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hq1
      obtain ⟨I', h1, h2, h3⟩ := exists_minor_near hB (hq1.1.2.trans hq1.2.2.symm)
      refine ⟨I', fun _ => ⟨h1.trans hq1.1.2, h2.trans (Nat.le_floor ?_), h3⟩⟩
      rw [Nat.cast_mul, Nat.cast_sub (subRank_le_card_left B q.1 q.2), hq1.1.2, Nat.cast_ofNat]
      linarith [hq.2]
    · exact ⟨∅, fun h => absurd h hq⟩
  choose g hg using hex
  obtain ⟨T, hT⟩ : ∃ T, T = (univ : Finset (Finset (Fin n) × Finset (Fin n))).filter
      fun q => q.1.card = L ∧ minor B q.1 q.2 ≠ 0 := ⟨_, rfl⟩
  have hmaps : ∀ q ∈ G, (g q, q.2) ∈ T := fun q hq => by
    obtain ⟨h1, -, h3⟩ := hg q hq
    rw [hT, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, h1, h3⟩
  have hfib : ∀ t ∈ T, (G.filter fun q => (g q, q.2) = t).card ≤
      ∑ j ∈ range (⌊2 * ε * n⌋₊ + 1), n.choose j := by
    intro t _
    refine le_trans ?_ (card_ball_le t.1 ⌊2 * ε * n⌋₊)
    refine Finset.card_le_card_of_injOn (fun q => q.1) ?_ ?_
    · intro q hq
      rw [Finset.mem_coe, Finset.mem_filter] at hq
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have h := (hg q hq.1).2.1
      rw [← hq.2]
      exact h
    · intro q hq q' hq' h
      rw [Finset.mem_coe, Finset.mem_filter] at hq hq'
      have e1 := congrArg Prod.snd hq.2
      have e2 := congrArg Prod.snd hq'.2
      exact Prod.ext h (e1.trans e2.symm)
  have hGT := Finset.card_le_mul_card_image_of_maps_to hmaps _ hfib
  have hTm : T.card = minorCountOfSize B L := by rw [hT, minorCountOfSize_eq]
  have hM := sum_choose_le_exp n (c := 2 * ε) (by linarith) (by linarith)
  have hGT' : (G.card : ℝ) ≤ (∑ j ∈ range (⌊2 * ε * n⌋₊ + 1), (n.choose j : ℝ)) * T.card := by
    exact_mod_cast hGT
  have h4 : (∑ j ∈ range (⌊2 * ε * n⌋₊ + 1), (n.choose j : ℝ)) * (T.card : ℝ) ≤
      exp (n * binEntropy (2 * ε)) * T.card := mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg _)
  rw [← hTm, div_le_iff₀ (by positivity)]
  linarith

theorem logb_minorCountOfSize_le (B : Matrix (Fin n) (Fin n) K) (hn : 0 < n) {L : ℕ}
    (hL : L ≤ n) : logb 2 (minorCountOfSize B L) / n ≤ 2 * binEntropy ((L : ℝ) / n) / log 2 := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog2 : 0 < log 2 := log_pos one_lt_two
  have hH0 : 0 ≤ binEntropy ((L : ℝ) / n) :=
    binEntropy_nonneg (div_nonneg (Nat.cast_nonneg _) hnR.le)
      ((div_le_one hnR).mpr (by exact_mod_cast hL))
  rcases Nat.eq_zero_or_pos (minorCountOfSize B L) with h0 | hpos
  · rw [h0, Nat.cast_zero, logb_zero, zero_div]
    positivity
  · have hm : (minorCountOfSize B L : ℝ) ≤ exp (n * binEntropy ((L : ℝ) / n)) ^ 2 := by
      have h1 : (minorCountOfSize B L : ℝ) ≤ (n.choose L : ℝ) ^ 2 := by
        exact_mod_cast minorCountOfSize_le B L
      exact h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (choose_le_exp n L hL hn) 2)
    have hl := log_le_log (by exact_mod_cast hpos) hm
    rw [log_pow, log_exp] at hl
    have h2 : log (minorCountOfSize B L) / n ≤ 2 * binEntropy ((L : ℝ) / n) := by
      rw [div_le_iff₀ hnR]
      push_cast at hl
      linarith
    calc logb 2 (minorCountOfSize B L) / n = log (minorCountOfSize B L) / n / log 2 := by
          rw [← log_div_log]
          ring
      _ ≤ 2 * binEntropy ((L : ℝ) / n) / log 2 := div_le_div_of_nonneg_right h2 hlog2.le

theorem logb_minorCountOfSize_ge [DecidableEq K] {B : Matrix (Fin n) (Fin n) K} (hB : IsUnit B)
    (hn : 0 < n) {L : ℕ} (hL : L ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 4)
    (hU : uniformAvg L L (fun I J => (L : ℝ) - subRank B I J) ≤ ε / 2 * n) :
    2 * binEntropy ((L : ℝ) / n) / log 2 - binEntropy (2 * ε) / log 2 -
        (2 * (log ((n : ℝ) + 1) / n) + log 2 * (n : ℝ)⁻¹) / log 2 ≤
      logb 2 (minorCountOfSize B L) / n := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn0 : (n : ℝ) ≠ 0 := hnR.ne'
  have hlog2 : 0 < log 2 := log_pos one_lt_two
  have hC := exp_div_le_choose n L hL hn
  have hm := minorCountOfSize_ge hB hn hL hε0 hε le_rfl hU
  have hE := exp_pos (n * binEntropy (2 * ε))
  have hX : (exp (n * binEntropy ((L : ℝ) / n)) / ((n : ℝ) + 1)) ^ 2 /
      (2 * exp (n * binEntropy (2 * ε))) ≤ minorCountOfSize B L :=
    le_trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hC 2)
      (by positivity)) hm
  have hXpos : 0 < (exp (n * binEntropy ((L : ℝ) / n)) / ((n : ℝ) + 1)) ^ 2 /
      (2 * exp (n * binEntropy (2 * ε))) := by positivity
  have hlogX : log ((exp (n * binEntropy ((L : ℝ) / n)) / ((n : ℝ) + 1)) ^ 2 /
      (2 * exp (n * binEntropy (2 * ε)))) =
        2 * (n * binEntropy ((L : ℝ) / n)) - 2 * log ((n : ℝ) + 1) - log 2 -
          n * binEntropy (2 * ε) := by
    rw [log_div (by positivity) (by positivity), log_pow, log_div (by positivity) (by positivity),
      log_exp, log_mul (by norm_num) (by positivity), log_exp]
    push_cast
    ring
  have hl := log_le_log hXpos hX
  rw [hlogX] at hl
  have hf0 : (2 * (n * binEntropy ((L : ℝ) / n)) - 2 * log ((n : ℝ) + 1) - log 2 -
      n * binEntropy (2 * ε)) / n = 2 * (n * binEntropy ((L : ℝ) / n)) / n -
        2 * log ((n : ℝ) + 1) / n - log 2 / n - n * binEntropy (2 * ε) / n := by
    rw [sub_div, sub_div, sub_div]
  have hf1 : 2 * (n * binEntropy ((L : ℝ) / n)) / n = 2 * binEntropy ((L : ℝ) / n) := by
    rw [mul_left_comm, mul_div_cancel_left₀ _ hn0]
  have hf2 : (n : ℝ) * binEntropy (2 * ε) / n = binEntropy (2 * ε) := mul_div_cancel_left₀ _ hn0
  have hf3 : 2 * log ((n : ℝ) + 1) / n = 2 * (log ((n : ℝ) + 1) / n) := mul_div_assoc _ _ _
  have hf4 : log 2 / n = log 2 * (n : ℝ)⁻¹ := div_eq_mul_inv _ _
  have h5 : (2 * (n * binEntropy ((L : ℝ) / n)) - 2 * log ((n : ℝ) + 1) - log 2 -
      n * binEntropy (2 * ε)) / n ≤ log (minorCountOfSize B L) / n :=
    div_le_div_of_nonneg_right hl hnR.le
  have h6 : 2 * binEntropy ((L : ℝ) / n) - binEntropy (2 * ε) -
      (2 * (log ((n : ℝ) + 1) / n) + log 2 * (n : ℝ)⁻¹) ≤ log (minorCountOfSize B L) / n := by
    rw [hf0, hf1, hf2, hf3, hf4] at h5
    linarith
  calc 2 * binEntropy ((L : ℝ) / n) / log 2 - binEntropy (2 * ε) / log 2 -
        (2 * (log ((n : ℝ) + 1) / n) + log 2 * (n : ℝ)⁻¹) / log 2 =
        (2 * binEntropy ((L : ℝ) / n) - binEntropy (2 * ε) -
          (2 * (log ((n : ℝ) + 1) / n) + log 2 * (n : ℝ)⁻¹)) / log 2 := by ring
    _ ≤ log (minorCountOfSize B L) / n / log 2 := div_le_div_of_nonneg_right h6 hlog2.le
    _ = logb 2 (minorCountOfSize B L) / n := by
        rw [← log_div_log]
        ring

end Count

section MinorGrowth

universe u

theorem binEntropy_eq_logb (a : ℝ) :
    2 * (-(a * logb 2 a) - (1 - a) * logb 2 (1 - a)) = 2 * binEntropy a / log 2 := by
  simp only [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_def, ← log_div_log]
  ring

theorem uniformAvg_sub_le {K : Type*} [Field K] {d : ℕ} (A : Matrix (Fin d) (Fin d) K)
    (k : ℕ) (hN : 0 < (d : ℝ) ^ k) {a ε : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (h : uniformAvg ⌊a * (d : ℝ) ^ k⌋₊ ⌊a * (d : ℝ) ^ k⌋₊
      (fun I J => |(subRank (kronPow A k) I J : ℝ) / (d : ℝ) ^ k - min a a|) ≤ ε) :
    uniformAvg ⌊a * (d : ℝ) ^ k⌋₊ ⌊a * (d : ℝ) ^ k⌋₊
      (fun I J => (⌊a * (d : ℝ) ^ k⌋₊ : ℝ) - subRank (kronPow A k) I J) ≤
        ε * ((d ^ k : ℕ) : ℝ) := by
  have hL : ⌊a * (d : ℝ) ^ k⌋₊ ≤ d ^ k :=
    Nat.floor_le_of_le (by rw [Nat.cast_pow]; nlinarith)
  have hLa : ((⌊a * (d : ℝ) ^ k⌋₊ : ℕ) : ℝ) ≤ a * (d : ℝ) ^ k := Nat.floor_le (by positivity)
  calc uniformAvg ⌊a * (d : ℝ) ^ k⌋₊ ⌊a * (d : ℝ) ^ k⌋₊
        (fun I J => (⌊a * (d : ℝ) ^ k⌋₊ : ℝ) - subRank (kronPow A k) I J) ≤
      uniformAvg ⌊a * (d : ℝ) ^ k⌋₊ ⌊a * (d : ℝ) ^ k⌋₊ (fun I J => 0 + (d : ℝ) ^ k *
        |(subRank (kronPow A k) I J : ℝ) / (d : ℝ) ^ k - min a a|) :=
      uniformAvg_le_of_le fun I _ J _ => by
        rw [min_self, zero_add]
        have h1 : a - (subRank (kronPow A k) I J : ℝ) / (d : ℝ) ^ k ≤
            |(subRank (kronPow A k) I J : ℝ) / (d : ℝ) ^ k - a| := by
          rw [abs_sub_comm]
          exact le_abs_self _
        have h2 : (d : ℝ) ^ k * (a - (subRank (kronPow A k) I J : ℝ) / (d : ℝ) ^ k) =
            a * (d : ℝ) ^ k - subRank (kronPow A k) I J := by
          rw [mul_sub, mul_div_cancel₀ _ hN.ne', mul_comm]
        have h3 := mul_le_mul_of_nonneg_left h1 hN.le
        linarith
    _ = 0 + (d : ℝ) ^ k * uniformAvg ⌊a * (d : ℝ) ^ k⌋₊ ⌊a * (d : ℝ) ^ k⌋₊
        (fun I J => |(subRank (kronPow A k) I J : ℝ) / (d : ℝ) ^ k - min a a|) :=
      uniformAvg_affine hL hL 0 _ _
    _ ≤ ε * ((d ^ k : ℕ) : ℝ) := by
      rw [zero_add, Nat.cast_pow, mul_comm ε]
      exact mul_le_mul_of_nonneg_left h hN.le

theorem kronPow_isUnit {K : Type*} [Field K] {d : ℕ} {A : Matrix (Fin d) (Fin d) K}
    (hA : IsUnit A) (k : ℕ) : IsUnit (kronPow A k) := by
  rw [kronPow_eq, Matrix.isUnit_iff_isUnit_det, Matrix.det_submatrix_equiv_self,
    ← Matrix.isUnit_iff_isUnit_det]
  exact wordKron_isUnit hA k

theorem tendsto_minorCountOfSize {K : Type u} [Field K] {d : ℕ}
    {A : Matrix (Fin d) (Fin d) K} (hA : IsUnit A) (hA' : ¬ IsMonomial A) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) :
    Tendsto (fun k : ℕ => logb 2 (minorCountOfSize (kronPow A k) ⌊a * (d : ℝ) ^ k⌋₊) /
      (d : ℝ) ^ k) atTop (𝓝 (2 * binEntropy a / log 2)) := by
  classical
  have hd2 := two_le_of_not_isMonomial hA hA'
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hlog2 : 0 < log 2 := log_pos one_lt_two
  have hNpos : ∀ k : ℕ, (0 : ℝ) < (d : ℝ) ^ k := fun k => pow_pos (by linarith) k
  have hnpos : ∀ k : ℕ, 0 < d ^ k := fun k => pow_pos (by omega) k
  have hN : Tendsto (fun k : ℕ => (d : ℝ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hd1
  have hinv : Tendsto (fun k : ℕ => ((d : ℝ) ^ k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hN
  have hLk : ∀ k : ℕ, ⌊a * (d : ℝ) ^ k⌋₊ ≤ d ^ k := fun k =>
    Nat.floor_le_of_le (by rw [Nat.cast_pow]; nlinarith [hNpos k])
  have hLN : Tendsto (fun k : ℕ => (⌊a * (d : ℝ) ^ k⌋₊ : ℝ) / (d : ℝ) ^ k) atTop (𝓝 a) := by
    have hlow : Tendsto (fun k : ℕ => a - ((d : ℝ) ^ k)⁻¹) atTop (𝓝 a) := by
      have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => a) atTop (𝓝 a)).sub hinv
      rw [sub_zero] at h
      exact h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun k => ?_) (fun k => ?_)
    · have h1 := Nat.lt_floor_add_one (a * (d : ℝ) ^ k)
      show a - ((d : ℝ) ^ k)⁻¹ ≤ (⌊a * (d : ℝ) ^ k⌋₊ : ℝ) / (d : ℝ) ^ k
      rw [le_div_iff₀ (hNpos k), sub_mul, inv_mul_cancel₀ (hNpos k).ne']
      linarith
    · exact (div_le_iff₀ (hNpos k)).mpr (Nat.floor_le (by positivity))
  have hH : Tendsto (fun k : ℕ => 2 * binEntropy ((⌊a * (d : ℝ) ^ k⌋₊ : ℝ) / (d : ℝ) ^ k) /
      log 2) atTop (𝓝 (2 * binEntropy a / log 2)) :=
    (((binEntropy_continuous.tendsto a).comp hLN).const_mul 2).div_const _
  have hlog : Tendsto (fun k : ℕ => log ((d : ℝ) ^ k + 1) / (d : ℝ) ^ k) atTop (𝓝 0) := by
    have h := (tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      (tendsto_atTop_add_const_right atTop 1 hN)
    refine h.congr fun k => ?_
    simp only [Function.comp_apply, pow_one, one_mul]
    congr 1
    ring
  have herr : Tendsto (fun k : ℕ => (2 * (log ((d : ℝ) ^ k + 1) / (d : ℝ) ^ k) +
      log 2 * ((d : ℝ) ^ k)⁻¹) / log 2) atTop (𝓝 0) := by
    have h := ((hlog.const_mul 2).add (hinv.const_mul (log 2))).div_const (log 2)
    rw [mul_zero, mul_zero, add_zero, zero_div] at h
    exact h
  rw [tendsto_order]
  constructor
  · intro y hy
    obtain ⟨δ, hδ, hδy⟩ : ∃ δ, 0 < δ ∧ y = 2 * binEntropy a / log 2 - 3 * δ :=
      ⟨(2 * binEntropy a / log 2 - y) / 3, by linarith, by ring⟩
    have hc : Tendsto (fun e : ℝ => binEntropy (2 * e) / log 2) (𝓝 0) (𝓝 0) := by
      have h := ((binEntropy_continuous.comp (continuous_const_mul 2)).div_const
        (log 2)).tendsto 0
      simp only [Function.comp_apply, mul_zero, binEntropy_zero, zero_div] at h
      exact h
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp (hc.eventually (gt_mem_nhds hδ))
    obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = min (ρ / 2) (1 / 4) := ⟨_, rfl⟩
    have hε0 : 0 < ε := by
      rw [hε]
      exact lt_min (by linarith) (by norm_num)
    have hε4 : ε ≤ 1 / 4 := by
      rw [hε]
      exact min_le_right _ _
    have hερ : dist ε 0 < ρ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε0, hε]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hHε : binEntropy (2 * ε) / log 2 < δ := hball hερ
    obtain ⟨k₀, hk₀⟩ := (random_submatrix_rank.{u} K).1 d A hA hA' (ε / 2) (by positivity)
    filter_upwards [Filter.eventually_ge_atTop k₀, (tendsto_order.mp hH).1
      (2 * binEntropy a / log 2 - δ) (by linarith), (tendsto_order.mp herr).2 δ hδ]
      with k hk hk1 hk2
    have hU := uniformAvg_sub_le A k (hNpos k) ha0.le ha1.le
      (hk₀ k hk a a ha0.le ha1.le ha0.le ha1.le).2.2
    have h := logb_minorCountOfSize_ge (kronPow_isUnit hA k) (hnpos k) (hLk k) hε0 hε4 hU
    rw [Nat.cast_pow] at h
    rw [hδy]
    linarith
  · intro y hy
    filter_upwards [(tendsto_order.mp hH).2 y hy] with k hk
    refine lt_of_le_of_lt ?_ hk
    have h := logb_minorCountOfSize_le (kronPow A k) (hnpos k) (hLk k)
    rw [Nat.cast_pow] at h
    exact h

theorem kronecker_minor_count : Statements.KroneckerMinorCount.{u} := by
  intro K _ d A
  refine ⟨fun hA hA' => ⟨?_, fun a ha0 ha1 => ?_⟩, fun hA k => monomial_minorCount hA k⟩
  · have hd2 := two_le_of_not_isMonomial hA hA'
    have hNpos : ∀ k : ℕ, (0 : ℝ) < (d : ℝ) ^ k := fun k =>
      pow_pos (by exact_mod_cast (by omega : 0 < d)) k
    have hhalf := tendsto_minorCountOfSize hA hA' (a := 1 / 2) (by norm_num) (by norm_num)
    have h2 : 2 * binEntropy (1 / 2) / log 2 = 2 := by
      rw [one_div, binEntropy_two_inv, mul_div_assoc, div_self (log_pos one_lt_two).ne', mul_one]
    rw [h2] at hhalf
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hhalf tendsto_const_nhds
      (fun k => ?_) (fun k => ?_)
    · refine div_le_div_of_nonneg_right ?_ (hNpos k).le
      have hm1 : (1 : ℝ) ≤ minorCount (kronPow A k) := by
        exact_mod_cast B0034.one_le_minorCount _
      rcases Nat.eq_zero_or_pos (minorCountOfSize (kronPow A k) ⌊1 / 2 * (d : ℝ) ^ k⌋₊) with
        h0 | hpos
      · rw [h0, Nat.cast_zero, logb_zero]
        exact logb_nonneg one_lt_two hm1
      · exact logb_le_logb_of_le one_lt_two (by exact_mod_cast hpos)
          (by exact_mod_cast minorCountOfSize_le_minorCount _ _)
    · rw [div_le_iff₀ (hNpos k)]
      have h4 : (minorCount (kronPow A k) : ℝ) ≤ (4 : ℝ) ^ (d ^ k) := by
        exact_mod_cast minorCount_le_four_pow _
      have h5 := logb_le_logb_of_le one_lt_two (B0034.minorCount_pos (kronPow A k)) h4
      rw [logb_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, logb_pow, logb_self_eq_one one_lt_two]
        at h5
      push_cast at h5
      linarith
  · rw [binEntropy_eq_logb]
    exact tendsto_minorCountOfSize hA hA' ha0 ha1

end MinorGrowth

end B0061
