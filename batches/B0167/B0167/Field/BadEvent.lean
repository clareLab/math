module

public import B0167.Field.SiteRestriction
public import B0167.Field.Retention
public import B0167.Exclusion.Reveal
public import B0167.Exclusion.LowerBound
public import B0167.Exclusion.StepBound

@[expose] public section

namespace B0167

open Finset

noncomputable section

variable {n s : ℕ}

def badEventIndicator (k : Fin s → ℕ) (B : Finset (Fin n)) (τ : Fin n → Fin s) : ℝ :=
  if ∃ a, 2 * restrictedCounts k B τ a < k a then 1 else 0

theorem badEventIndicator_nonneg (k : Fin s → ℕ) (B : Finset (Fin n)) (τ : Fin n → Fin s) :
    0 ≤ badEventIndicator k B τ := by
  unfold badEventIndicator
  split_ifs <;> norm_num

theorem choose_mul_pow_le (k : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 256) :
    (k.choose (k / 2 + 1) : ℝ) * δ ^ (k / 2 + 1) ≤ (1 / 8) ^ k := by
  have h1 : (k.choose (k / 2 + 1) : ℝ) ≤ 2 ^ k := by exact_mod_cast Nat.choose_le_two_pow k _
  have h2 : δ ^ (k / 2 + 1) ≤ (1 / 256) ^ (k / 2 + 1) := pow_le_pow_left₀ hδ0 hδ _
  have h3 : ((1 : ℝ) / 256) ^ (k / 2 + 1) = (1 / 16) ^ (2 * (k / 2 + 1)) := by
    rw [pow_mul]
    norm_num
  have h4 : ((1 : ℝ) / 16) ^ (2 * (k / 2 + 1)) ≤ (1 / 16) ^ k :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h5 : (2 : ℝ) ^ k * (1 / 16) ^ k = (1 / 8) ^ k := by
    rw [← mul_pow]
    norm_num
  calc (k.choose (k / 2 + 1) : ℝ) * δ ^ (k / 2 + 1) ≤ 2 ^ k * (1 / 16) ^ k :=
        mul_le_mul h1 (h2.trans ((le_of_eq h3).trans h4)) (pow_nonneg hδ0 _) (by positivity)
    _ = (1 / 8) ^ k := h5

theorem succ_le_eight_pow (k : ℕ) : k + 1 ≤ 8 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    omega

theorem nat_mul_eighth_pow_le {k : ℕ} (hk : 1 ≤ k) : (k : ℝ) * (1 / 8) ^ k ≤ 1 / 8 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hc : ((j : ℝ) + 1) ≤ 8 ^ j := by exact_mod_cast succ_le_eight_pow j
  rw [one_div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num), pow_succ]
  push_cast
  nlinarith

theorem sum_retentionWeight_badEventIndicator_le (hs : 2 ≤ s) {k : Fin s → ℕ} (hk1 : ∀ a, 1 ≤ k a)
    (hk : ∑ a, k a = n) (hkn : n < minCount k ^ 2) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 256)
    {r : Fin n → ℝ} (hr : ∀ x, 1 - δ ≤ r x ∧ r x ≤ 1) {σ : Fin n → Fin s}
    (hσ : σ ∈ colourings k) (c : Fin s) :
    ∑ B, retentionWeight r B * badEventIndicator k B (restrictCompl B c σ) ≤ 1 / 8 := by
  have hr' : ∀ x, 0 ≤ r x ∧ r x ≤ 1 := fun x => ⟨by linarith [(hr x).1], (hr x).2⟩
  set X : Fin s → Finset (Fin n) := fun a => univ.filter fun x => σ x = a with hXdef
  have hX : ∀ a, (X a).card = k a := fun a => card_filter_eq_of_mem_colourings hσ a
  have hbad : ∀ B : Finset (Fin n), badEventIndicator k B (restrictCompl B c σ) ≤
      ∑ a, ∑ T ∈ powersetCard (k a / 2 + 1) (X a), (if Disjoint B T then (1 : ℝ) else 0) := by
    intro B
    have hnn : 0 ≤ ∑ a, ∑ T ∈ powersetCard (k a / 2 + 1) (X a),
        (if Disjoint B T then (1 : ℝ) else 0) :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun T _ => by split_ifs <;> norm_num
    unfold badEventIndicator
    split_ifs with h
    · obtain ⟨a, ha⟩ := h
      have hf : (Bᶜ.filter fun x => restrictCompl B c σ x = a) =
          Bᶜ.filter fun x => σ x = a := Finset.filter_congr fun x hx => by
        unfold restrictCompl
        rw [ite_eq_right (Finset.mem_compl.1 hx)]
      have hle : (Bᶜ.filter fun x => σ x = a).card ≤ k a := by
        rw [← hX a]
        exact Finset.card_le_card (Finset.filter_subset_filter _ (subset_univ _))
      unfold restrictedCounts at ha
      rw [hf] at ha
      have ht : k a / 2 + 1 ≤ (Bᶜ.filter fun x => σ x = a).card := by omega
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq ht
      have hTX : T ⊆ X a := hTsub.trans (Finset.filter_subset_filter _ (subset_univ _))
      have hTB : Disjoint B T := Finset.disjoint_left.2 fun x hxB hxT =>
        (Finset.mem_compl.1 (mem_filter.1 (hTsub hxT)).1) hxB
      have hmem : T ∈ powersetCard (k a / 2 + 1) (X a) := mem_powersetCard.2 ⟨hTX, hTcard⟩
      calc (1 : ℝ) = (if Disjoint B T then (1 : ℝ) else 0) := by rw [ite_eq_left hTB]
        _ ≤ ∑ T' ∈ powersetCard (k a / 2 + 1) (X a), (if Disjoint B T' then (1 : ℝ) else 0) :=
          Finset.single_le_sum (f := fun T' => if Disjoint B T' then (1 : ℝ) else 0)
            (fun T' _ => by split_ifs <;> norm_num) hmem
        _ ≤ ∑ a', ∑ T' ∈ powersetCard (k a' / 2 + 1) (X a'),
            (if Disjoint B T' then (1 : ℝ) else 0) :=
          Finset.single_le_sum (f := fun a' => ∑ T' ∈ powersetCard (k a' / 2 + 1) (X a'),
            (if Disjoint B T' then (1 : ℝ) else 0))
            (fun a' _ => Finset.sum_nonneg fun T _ => by split_ifs <;> norm_num) (mem_univ a)
    · exact hnn
  have h1 : ∑ B, retentionWeight r B * badEventIndicator k B (restrictCompl B c σ) ≤
      ∑ a, ∑ T ∈ powersetCard (k a / 2 + 1) (X a), ∏ x ∈ T, (1 - r x) := by
    refine (Finset.sum_le_sum fun B _ =>
      mul_le_mul_of_nonneg_left (hbad B) (retentionWeight_nonneg hr' B)).trans (le_of_eq ?_)
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [← sum_retentionWeight_disjoint r T]
    exact Finset.sum_congr rfl fun B _ => by split_ifs <;> simp
  have h2 : ∀ a, ∑ T ∈ powersetCard (k a / 2 + 1) (X a), ∏ x ∈ T, (1 - r x) ≤ (1 / 8) ^ k a := by
    intro a
    have hT : ∀ T ∈ powersetCard (k a / 2 + 1) (X a), ∏ x ∈ T, (1 - r x) ≤ δ ^ (k a / 2 + 1) :=
      fun T hT => by
        rw [← (mem_powersetCard.1 hT).2, ← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun x _ => sub_nonneg.2 (hr x).2)
          fun x _ => by linarith [(hr x).1]
    refine (Finset.sum_le_sum hT).trans ?_
    rw [Finset.sum_const, Finset.card_powersetCard, hX, nsmul_eq_mul]
    exact choose_mul_pow_le (k a) hδ0 hδ
  set k₀ := minCount k with hk₀
  have h3 : ∀ a, ((1 : ℝ) / 8) ^ k a ≤ (1 / 8) ^ k₀ := fun a =>
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (minCount_le k a)
  have hk₀1 : 1 ≤ k₀ := by
    obtain ⟨a, ha, -⟩ := exists_minCount hs k
    rw [hk₀, ← ha]
    exact hk1 a
  have hsk : s < k₀ := by
    have hsum : s * k₀ ≤ n := by
      rw [← hk]
      have := Finset.sum_le_sum fun a (_ : a ∈ univ) => minCount_le k a
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
      exact this
    by_contra hge
    push Not at hge
    have : k₀ * k₀ ≤ s * k₀ := Nat.mul_le_mul_right _ hge
    rw [sq] at hkn
    omega
  calc ∑ B, retentionWeight r B * badEventIndicator k B (restrictCompl B c σ) ≤
        ∑ a, ∑ T ∈ powersetCard (k a / 2 + 1) (X a), ∏ x ∈ T, (1 - r x) := h1
    _ ≤ ∑ _a : Fin s, ((1 : ℝ) / 8) ^ k₀ :=
        Finset.sum_le_sum fun a _ => (h2 a).trans (h3 a)
    _ = (s : ℝ) * (1 / 8) ^ k₀ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (k₀ : ℝ) * (1 / 8) ^ k₀ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast hsk.le
    _ ≤ 1 / 8 := nat_mul_eighth_pow_le hk₀1

end

end B0167
