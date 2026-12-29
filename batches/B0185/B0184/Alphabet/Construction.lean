module

public import B0184.Alphabet.Sum

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

namespace Alphabet

variable {k : ℕ} {a ε : ℝ}

theorem loss_odds (ha : 1 ≤ a) (he : 0 < ε) :
    loss ε (ε * a) ≤ ε * (log a + 2) := by
  have ha0 : 0 < a := by linarith
  refine (loss_le he (by positivity)).trans (mul_le_mul_of_nonneg_left ?_ he.le)
  have h := Real.log_le_log (show 0 < ε + ε * a by positivity)
    (show ε + ε * a ≤ 2 * (ε * a) by nlinarith)
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul he.ne' ha0.ne'] at h
  linarith [Real.log_two_lt_d9]

def geometricWeight (ε a : ℝ) : Space (Letter k × Letter k) → ℝ :=
  weights (diagonal ε) (forward ε a) (backward ε a)

theorem deficit_geometric (hk : 2 ≤ k) (ha : 256 ^ k ≤ a) (he : 0 < ε) :
    ε * (log k - 11) ≤
      mutualInfo (geometricWeight (k := k) ε a) X Y -
      costTOf (geometricWeight (k := k) ε a) X Y (fun z => z.2.2.1) (fun z => z.2.2.2) := by
  have ha1 : 1 ≤ a := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 256)).trans ha
  have ha0 : 0 < a := by linarith
  have hk' : 0 < k := by omega
  have hp := product_laws (ε * a) (isLaw_increasing ha true) (isLaw_decreasing hk true)
  have hm := product_laws (ε * a) (isLaw_decreasing hk false) (isLaw_increasing ha false)
  have h := deficit_three (diagonal (k := k) ε) (forward ε a) (backward ε a) Prod.fst Prod.snd
  simp only [law_pair_self, sum_diagonal hk', forward, backward,
    sum_product _ (isLaw_increasing ha true) (isLaw_decreasing hk true),
    sum_product _ (isLaw_decreasing hk false) (isLaw_increasing ha false),
    (diagonal_laws ε k).1, (diagonal_laws ε k).2, hp.1, hp.2, hm.1, hm.2, H_diagonal,
    H_uniform hk' he] at h
  have hf : H (product (ε * a) (fill (increasing a (k := k)) true) (fill decreasing true)) =
      H (fun i => ε * a * fill (increasing a (k := k)) true i) +
      H (fun i => ε * a * fill (decreasing (k := k)) true i) - negMulLog (ε * a) :=
    H_product (isLaw_increasing ha true) (isLaw_decreasing hk true) (by positivity)
  have hb : H (product (ε * a) (fill (decreasing (k := k)) false) (fill (increasing a) false)) =
      H (fun i => ε * a * fill (decreasing (k := k)) false i) +
      H (fun i => ε * a * fill (increasing a (k := k)) false i) - negMulLog (ε * a) :=
    H_product (isLaw_decreasing hk false) (isLaw_increasing ha false) (by positivity)
  have ht := tripleOverlap_le hk' ha0 he
  unfold forward backward at ht
  unfold geometricWeight forward backward
  linarith only [h, hf, hb, ht, loss_odds ha1 he, overlap_ge hk' ha0 he true false,
    overlap_ge hk' ha0 he false true]

theorem geometric_marginal (hk : 2 ≤ k) (ha : 256 ^ k ≤ odds ε) (he : 0 < ε) :
    law (geometricWeight (k := k) ε (odds ε)) (fun z => (X z, Y z)) = erasure ε := by
  rw [geometricWeight, law_xy, forward, backward, sum_diagonal (by omega : 0 < k),
    sum_product _ (isLaw_increasing ha true) (isLaw_decreasing hk true),
    sum_product _ (isLaw_decreasing hk false) (isLaw_increasing ha false)]
  funext z
  have e : ε * odds ε = (1 - ε) / 2 := by unfold odds; field_simp
  rcases z with ⟨_ | _, _ | _⟩ <;> simp [e, erasure]

theorem geometric_isLaw (hk : 2 ≤ k) (ha : 256 ^ k ≤ odds ε) (he : 0 < ε) (h1 : ε < 1) :
    IsLaw (geometricWeight (k := k) ε (odds ε)) := by
  have hd : 0 < ε * odds ε := mul_pos he (lt_of_lt_of_le (by positivity) ha)
  constructor
  · intro z
    unfold geometricWeight weights forward backward product diagonal
    split_ifs
    · exact le_rfl
    · exact mul_nonneg hd.le (mul_nonneg ((isLaw_decreasing hk false).1 _)
        ((isLaw_increasing ha false).1 _))
    · exact mul_nonneg hd.le (mul_nonneg ((isLaw_increasing ha true).1 _)
        ((isLaw_decreasing hk true).1 _))
    · exact mul_nonneg he.le ((isLaw_uniform (by omega : 0 < k)).1 _)
    · exact le_rfl
  · rw [← law_sum _ (fun z => (X z, Y z)), geometric_marginal hk ha he,
      (isLaw_erasure he.le h1.le).2]

end Alphabet

end B0184
