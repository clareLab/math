module

public import B0139.Polarization.Frozen
public import B0061.MinorCount
public import B0061.Bernoulli.Uniform

@[expose] public section

namespace B0139

open Finset Real Matrix B0061 Filter Topology

section Averages

variable {n : ℕ}

noncomputable def gradSumCompl (f : Finset (Fin n) → ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ x ∈ Sᶜ, grad f x S

theorem gradSumCompl_nonneg {f : Finset (Fin n) → ℝ} {H : ℝ} (hf : IsPolymatroid f H)
    (S : Finset (Fin n)) : 0 ≤ gradSumCompl f S :=
  sum_nonneg fun x _ => hf.grad_nonneg x S

theorem gradSumCompl_antitone {f : Finset (Fin n) → ℝ} {H : ℝ} (hf : IsPolymatroid f H) :
    Antitone (gradSumCompl f) := by
  intro S T hST
  unfold gradSumCompl
  calc ∑ x ∈ Tᶜ, grad f x T ≤ ∑ x ∈ Tᶜ, grad f x S :=
        sum_le_sum fun x _ => hf.submodular.grad_antitone x hST
    _ ≤ ∑ x ∈ Sᶜ, grad f x S :=
        sum_le_sum_of_subset_of_nonneg (compl_subset_compl.2 hST)
          fun x _ _ => hf.grad_nonneg x S

theorem avg_powersetCard_antitone {φ : Finset (Fin n) → ℝ} (hφ : Antitone φ) {r m : ℕ}
    (hrm : r ≤ m) (hm : m ≤ n) :
    (∑ S ∈ powersetCard m univ, φ S) / n.choose m ≤
      (∑ S ∈ powersetCard r univ, φ S) / n.choose r := by
  have h := uniformAvg_mono (n := n) (φ := fun I (_ : Finset (Fin n)) => -φ I)
    (fun I I' _ _ hI _ => neg_le_neg (hφ hI)) (q := 0) (q' := 0) hrm hm le_rfl (Nat.zero_le n)
  unfold B0061.Statements.uniformAvg at h
  simp only [powersetCard_zero, sum_singleton, Nat.choose_zero_right, Nat.cast_one, mul_one,
    sum_neg_distrib, neg_div] at h
  linarith

theorem bern_card_le_mul_le {φ : Finset (Fin n) → ℝ} (hφ : Antitone φ) (hφ0 : ∀ S, 0 ≤ φ S)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {m : ℕ} (hm : m ≤ n) :
    bern s univ (fun S : Finset (Fin n) => if S.card ≤ m then (1 : ℝ) else 0) *
        ((∑ S ∈ powersetCard m univ, φ S) / n.choose m) ≤ bern s univ φ := by
  rw [← bern_mul_const, bern_eq_sum_powersetCard, bern_eq_sum_powersetCard]
  refine sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (pow_nonneg hs0 _) (pow_nonneg (sub_nonneg.2 hs1) _))
  by_cases hrm : r ≤ m
  · have hc : (0 : ℝ) < n.choose r := Nat.cast_pos.2 (Nat.choose_pos (hrm.trans hm))
    have e : ∀ S ∈ powersetCard r (univ : Finset (Fin n)),
        (if S.card ≤ m then (1 : ℝ) else 0) * ((∑ S ∈ powersetCard m univ, φ S) / n.choose m) =
          (∑ S ∈ powersetCard m univ, φ S) / n.choose m := fun S hS => by
      rw [(mem_powersetCard.1 hS).2]
      simp only [hrm, ↓reduceIte, one_mul]
    rw [sum_congr rfl e, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have h := avg_powersetCard_antitone hφ hrm hm
    rw [le_div_iff₀ hc] at h
    linarith
  · have e : ∀ S ∈ powersetCard r (univ : Finset (Fin n)),
        (if S.card ≤ m then (1 : ℝ) else 0) * ((∑ S ∈ powersetCard m univ, φ S) / n.choose m) =
          0 := fun S hS => by
      rw [(mem_powersetCard.1 hS).2]
      simp only [hrm, ↓reduceIte, zero_mul]
    rw [sum_congr rfl e, sum_const_zero]
    exact sum_nonneg fun S _ => hφ0 S

theorem bern_card_le_ge {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hab : a < b) (hn : 0 < n)
    {m : ℕ} (hm : b * n ≤ m) :
    1 - 1 / (4 * (b - a) ^ 2 * n) ≤
      bern a univ (fun S : Finset (Fin n) => if S.card ≤ m then (1 : ℝ) else 0) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hba : 0 < b - a := sub_pos.2 hab
  have hc : 0 < (b - a) * n := mul_pos hba hn'
  have h := bern_abs_card_sub_ge_le ha0 ha1 (univ : Finset (Fin n)) hc
  rw [card_univ, Fintype.card_fin] at h
  have hle : bern a univ (fun S : Finset (Fin n) => 1 -
      if (b - a) * n ≤ |(S.card : ℝ) - a * n| then (1 : ℝ) else 0) ≤
      bern a univ (fun S : Finset (Fin n) => if S.card ≤ m then (1 : ℝ) else 0) := by
    refine bern_mono ha0 ha1 fun S _ => ?_
    by_cases hS : S.card ≤ m
    · simp only [hS, ↓reduceIte]
      split_ifs <;> norm_num
    · have h1 : (m : ℝ) < S.card := by exact_mod_cast not_le.1 hS
      have h2 : (b - a) * n ≤ |(S.card : ℝ) - a * n| := by
        rw [abs_of_nonneg (by linarith)]
        linarith
      simp only [hS, h2, ↓reduceIte, sub_self, le_refl]
  rw [bern_sub, bern_const] at hle
  have hq : a * (1 - a) * n / ((b - a) * n) ^ 2 ≤ 1 / (4 * (b - a) ^ 2 * n) := by
    rw [div_le_div_iff₀ (pow_pos hc 2)
      (mul_pos (mul_pos (by norm_num) (pow_pos hba 2)) hn')]
    have hpq : a * (1 - a) ≤ 1 / 4 := by nlinarith [sq_nonneg (a - 1 / 2)]
    have h3 := mul_le_mul_of_nonneg_right hpq
      (by positivity : (0 : ℝ) ≤ 4 * (b - a) ^ 2 * n * n)
    nlinarith [h3]
  linarith

end Averages

section Fraction

variable {N : ℕ}

theorem mul_card_le_of_forall {f : Finset (Fin N) → ℝ} {H : ℝ} (hf : IsPolymatroid f H)
    (e : Finset (Fin N) → Fin N → ℝ) (he : ∀ F i, i ∉ F → e F i ≤ grad f i F) {m : ℕ} {ε : ℝ}
    (hε : 0 < ε) {T : Finset (Finset (Fin N))}
    (hT : ∀ F ∈ T, F.card = m ∧ ε < (∑ i ∈ Fᶜ, e F i) / (Fᶜ.card : ℝ)) :
    ε * ((N - m : ℕ) : ℝ) * (T.card : ℝ) ≤ ∑ S ∈ powersetCard m univ, gradSumCompl f S := by
  have h1 : ∑ _F ∈ T, ε * ((N - m : ℕ) : ℝ) ≤ ∑ F ∈ T, gradSumCompl f F := by
    refine sum_le_sum fun F hF => ?_
    obtain ⟨hFm, hlt⟩ := hT F hF
    have hcard : Fᶜ.card = N - m := by rw [card_compl, Fintype.card_fin, hFm]
    rw [hcard] at hlt
    have hpos : (0 : ℝ) < ((N - m : ℕ) : ℝ) := by
      rcases (Nat.cast_nonneg (α := ℝ) (N - m)).eq_or_lt with h | h
      · rw [← h, div_zero] at hlt
        exact absurd hlt (not_lt.2 hε.le)
      · exact h
    rw [lt_div_iff₀ hpos] at hlt
    show _ ≤ ∑ x ∈ Fᶜ, grad f x F
    exact hlt.le.trans (sum_le_sum fun i hi => he F i (mem_compl.1 hi))
  have h2 : ∑ F ∈ T, gradSumCompl f F ≤ ∑ S ∈ powersetCard m univ, gradSumCompl f S := by
    refine sum_le_sum_of_subset_of_nonneg (fun F hF => ?_)
      fun S _ _ => gradSumCompl_nonneg hf S
    rw [mem_powersetCard]
    exact ⟨subset_univ F, (hT F hF).1⟩
  rw [sum_const, nsmul_eq_mul] at h1
  linarith

theorem frozen_fraction_le {f : Finset (Fin N) → ℝ} {H : ℝ} (hf : IsPolymatroid f H)
    (e : Finset (Fin N) → Fin N → ℝ) (he : ∀ F i, i ∉ F → e F i ≤ grad f i F) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {m : ℕ} (hm : m ≤ N) {ε : ℝ} (hε : 0 < ε) :
    ε * ((N - m : ℕ) : ℝ) *
        bern s univ (fun S : Finset (Fin N) => if S.card ≤ m then (1 : ℝ) else 0) *
        (((univ.filter (fun F : Finset (Fin N) => F.card = m ∧
          ε < (∑ i ∈ Fᶜ, e F i) / (Fᶜ.card : ℝ))).card : ℝ) / (N.choose m : ℝ)) ≤
      bern s univ (fun S => ∑ x, grad f x S) := by
  have hc : (0 : ℝ) < N.choose m := Nat.cast_pos.2 (Nat.choose_pos hm)
  have h1 := mul_card_le_of_forall hf e he hε (T := univ.filter (fun F : Finset (Fin N) =>
    F.card = m ∧ ε < (∑ i ∈ Fᶜ, e F i) / (Fᶜ.card : ℝ))) (fun F hF => (mem_filter.1 hF).2)
  have h2 := bern_card_le_mul_le (gradSumCompl_antitone hf) (gradSumCompl_nonneg hf) hs0 hs1 hm
  have h3 : bern s univ (gradSumCompl f) ≤ bern s univ (fun S => ∑ x, grad f x S) :=
    bern_mono hs0 hs1 fun S _ =>
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => hf.grad_nonneg x S
  have hP0 : 0 ≤ bern s univ (fun S : Finset (Fin N) => if S.card ≤ m then (1 : ℝ) else 0) :=
    bern_nonneg hs0 hs1 fun S _ => by split_ifs <;> norm_num
  have h4 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 hc.le) hP0
  rw [mul_div_assoc] at h4
  linarith

theorem le_of_mul_le_of_ge {ε a P x M q s : ℝ} (hε : 0 < ε) (hs : s < 1) (hM : 0 < M)
    (hx : 0 ≤ x) (ha : (1 - s) * M / 2 ≤ a) (hP : 1 / 2 ≤ P) (h : ε * a * P * x ≤ M * q) :
    x ≤ 4 / (ε * (1 - s)) * q := by
  have hs' : 0 < 1 - s := sub_pos.2 hs
  have h0 : (0 : ℝ) ≤ (1 - s) * M / 2 := div_nonneg (mul_nonneg hs'.le hM.le) (by norm_num)
  have haP : (1 - s) * M / 2 * (1 / 2) ≤ a * P := mul_le_mul ha hP (by norm_num) (h0.trans ha)
  have h1 : ε * ((1 - s) * M / 2 * (1 / 2)) * x ≤ ε * (a * P) * x :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left haP hε.le) hx
  rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hε hs')]
  nlinarith

end Fraction

section Main

universe u

theorem randomFrozenSetsBitError : Statements.RandomFrozenSetsBitError.{u} := by
  intro 𝒴 _ _ C s ε hs hs1 hε
  obtain ⟨μ, hμdef⟩ : ∃ μ : ZMod 2 × 𝒴 → ℝ, μ = fun ω => 1 / 2 * C.W ω.1 ω.2 := ⟨_, rfl⟩
  have hμ : IsLaw μ := by
    rw [hμdef]
    exact isLaw_uniformSource C
  have hU : IsUnit !![(1 : ZMod 2), 0; 1, 1] := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of]
    simp
  have hM : ¬ B0034.Statements.IsMonomial !![(1 : ZMod 2), 0; 1, 1] := by
    rintro ⟨h, -⟩
    obtain ⟨j, -, hj⟩ := h 1
    have h0 := hj 0 (by decide)
    have h1 := hj 1 (by decide)
    exact absurd (h0.trans h1.symm) (by decide)
  have hT : ∃ σ τ : Equiv.Perm (Fin 2),
      (!![(1 : ZMod 2), 0; 1, 1].submatrix σ τ).BlockTriangular id :=
    ⟨Equiv.swap 0 1, Equiv.swap 0 1, by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | exact absurd hij (by decide) | decide⟩
  have hf : ∀ k, IsPolymatroid (outputEntropy (p := 2) μ
      (B0061.Statements.kronPow !![(1 : ZMod 2), 0; 1, 1] k)) (sourceEntropy (p := 2) μ) :=
    fun k => isPolymatroid_outputEntropy hμ (kronPow_isUnit hU k)
  have hH : Statements.condEntropy ((2 : ℕ) : ℝ) μ Prod.fst Prod.snd =
      sourceEntropy (p := 2) μ := by
    have h : entropyNats μ (fun ω : ZMod 2 × 𝒴 => (ω.1, ω.2)) = entropyNats μ id :=
      entropyNats_congr μ fun ω ω' => Iff.rfl
    rw [Statements.condEntropy, entropy_eq_entropyNats, entropy_eq_entropyNats, h, sourceEntropy,
      sub_div]
  have hHle : sourceEntropy (p := 2) μ ≤ 1 - Statements.capacity C := by
    have h : sourceEntropy (p := 2) μ = 1 - Statements.mutualInformation C (fun _ => 1 / 2) := by
      rw [hμdef]
      exact sourceEntropy_uniform C
    linarith [capacity_le_uniform C]
  have hH0 : 0 ≤ sourceEntropy (p := 2) μ := by
    have : Nonempty (Fin (2 ^ 0)) := ⟨⟨0, by norm_num⟩⟩
    exact (H_mem_Icc (hf 0)).1
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (sourceEntropy (p := 2) μ + s) / 2 := ⟨_, rfl⟩
  have hHs : sourceEntropy (p := 2) μ < s := by linarith
  have ht0 : 0 ≤ t := by rw [ht]; linarith
  have ht1 : t ≤ 1 := by rw [ht]; linarith
  have hts : t < s := by rw [ht]; linarith
  have hlim := (triangularKroneckerOutputs 2 2 !![(1 : ZMod 2), 0; 1, 1] 𝒴 μ hU hM hT
    hμ).2.2 t (by rw [hH, ht]; linarith) ht1
  have hmc : ∀ k, bern t univ (fun S => ∑ x, grad (outputEntropy (p := 2) μ
      (B0061.Statements.kronPow !![(1 : ZMod 2), 0; 1, 1] k)) x S) =
      (2 : ℝ) ^ k *
        Statements.meanConditionalOutputEntropy 2 !![(1 : ZMod 2), 0; 1, 1] μ k t := by
    intro k
    have h2 : ((2 : ℕ) : ℝ) ^ k = (2 : ℝ) ^ k := by norm_num
    unfold Statements.meanConditionalOutputEntropy Statements.bernoulliWeight bern
    rw [h2, ← mul_div_assoc, mul_div_cancel_left₀ _ (by positivity : (2 : ℝ) ^ k ≠ 0),
      powerset_univ]
    refine sum_congr rfl fun S _ => ?_
    rw [card_univ, Fintype.card_fin]
    congr 1
    exact sum_congr rfl fun x _ => (condEntropy_eq_grad (p := 2) μ _ S x).symm
  have he : ∀ k (F : Finset (Fin (2 ^ k))) i, i ∉ F → Statements.bitMAPError C k F i ≤
      grad (outputEntropy (p := 2) μ
        (B0061.Statements.kronPow !![(1 : ZMod 2), 0; 1, 1] k)) i F := by
    intro k F i hi
    rw [hμdef]
    exact bitError_le_grad C (kronPow_isUnit hU k) hi
  have hup : Tendsto (fun k => 4 / (ε * (1 - s)) *
      Statements.meanConditionalOutputEntropy 2 !![(1 : ZMod 2), 0; 1, 1] μ k t) atTop
      (𝓝 0) := by
    have h := hlim.const_mul (4 / (ε * (1 - s)))
    rwa [mul_zero] at h
  have hpow : Tendsto (fun k : ℕ => (2 : ℝ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have hev := hpow.eventually_ge_atTop (max (1 / (2 * (s - t) ^ 2)) (2 / (1 - s)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun k => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_
  filter_upwards [hev] with k hk
  have c1 : 1 / (2 * (s - t) ^ 2) ≤ (2 : ℝ) ^ k := le_of_max_le_left hk
  have c2 : 2 / (1 - s) ≤ (2 : ℝ) ^ k := le_of_max_le_right hk
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have hst : 0 < s - t := sub_pos.2 hts
  have hN : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by norm_num
  have hm : ⌈s * 2 ^ k⌉₊ ≤ 2 ^ k := by
    rw [Nat.ceil_le, hN]
    exact mul_le_of_le_one_left h2k.le hs1.le
  have hmge : s * ((2 ^ k : ℕ) : ℝ) ≤ ⌈s * 2 ^ k⌉₊ := by
    rw [hN]
    exact Nat.le_ceil _
  have hmlt : (⌈s * 2 ^ k⌉₊ : ℝ) < s * 2 ^ k + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg (by linarith) h2k.le)
  have key := frozen_fraction_le (hf k) (Statements.bitMAPError C k) (he k) ht0 ht1 hm hε
  rw [hmc k] at key
  have hP := bern_card_le_ge ht0 ht1 hts (by positivity) hmge
  rw [hN] at hP
  have hP' : 1 / 2 ≤ bern t univ
      (fun S : Finset (Fin (2 ^ k)) => if S.card ≤ ⌈s * 2 ^ k⌉₊ then (1 : ℝ) else 0) := by
    have h4 : 1 / (4 * (s - t) ^ 2 * 2 ^ k) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (mul_pos (mul_pos (by norm_num) (pow_pos hst 2)) h2k) (by norm_num)]
      have := (div_le_iff₀ (mul_pos two_pos (pow_pos hst 2))).1 c1
      nlinarith
    linarith
  have hD : (1 - s) * 2 ^ k / 2 ≤ ((2 ^ k - ⌈s * 2 ^ k⌉₊ : ℕ) : ℝ) := by
    rw [Nat.cast_sub hm, hN]
    have := (div_le_iff₀ (by linarith : (0 : ℝ) < 1 - s)).1 c2
    linarith
  exact le_of_mul_le_of_ge hε hs1 h2k (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hD
    hP' key

end Main

end B0139
