module

public import B0188.ProP.Homology
public import B0183.ProP.RankMonotonicity

@[expose] public section

open B0176 B0183

namespace B0188

open Filter Topology

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {R : Type u} [CommRing R] [IsDomain R] {a b c : ℕ}
  (A : Mat (LocalizedGroupAlgebra G R) a b) (B : Mat (LocalizedGroupAlgebra G R) b c)
  (hab : A * B = 0)

include hab in
theorem normalizedHomology_eq (U : OpenNormalSubgroup G) :
    normalizedHomology A B U = b - normalizedRank A U - normalizedRank B U := by
  classical
  let _ := Fintype.ofFinite (GroupQuotient U)
  have he : quotientMatrix A U * quotientMatrix B U = 0 := by
    rw [← quotientMatrix_mul, hab]
    ext
    simp [quotientMatrix]
  have hc : U.toSubgroup.index = Fintype.card (GroupQuotient U) := by
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  have hp : (0 : ℝ) < U.toSubgroup.index := by rw [hc]; exact_mod_cast Fintype.card_pos
  have hd := homologyDimension_add_ranks _ _ he
  rw [Fintype.card_prod, Fintype.card_fin, ← hc] at hd
  rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq]
  unfold normalizedHomology normalizedRank quotientRank
  rw [← add_div, ← add_div, div_eq_iff hp.ne']
  exact_mod_cast hd

include hab in
theorem homologyLimit_of_rankLimit {r t : ℝ} (ha : RankLimit A r) (hb : RankLimit B t)
    (ch : SeparatingChain G) :
    Tendsto (fun n => normalizedHomology A B (ch.subgroup n)) atTop (𝓝 (b - r - t)) := by
  simp only [normalizedHomology_eq A B hab]
  exact (tendsto_const_nhds.sub (ha ch)).sub (hb ch)

include hab in
theorem homologyLimit_denominator {q : ℕ} (hq : 0 < q)
    (hr : ∀ {i j : ℕ} (M : Mat (LocalizedGroupAlgebra G R) i j),
      ∃ d : ℕ, RankLimit M ((d : ℝ) / q)) :
    ∃ d : ℕ, ∀ ch : SeparatingChain G,
      Tendsto (fun n => normalizedHomology A B (ch.subgroup n)) atTop (𝓝 ((d : ℝ) / q)) := by
  obtain ⟨r, ha⟩ := hr A
  obtain ⟨t, hb⟩ := hr B
  refine ⟨b * q - (r + t), fun ch => ?_⟩
  have ht := homologyLimit_of_rankLimit A B hab ha hb ch
  have hp : (0 : ℝ) < q := by exact_mod_cast hq
  have h : (0 : ℝ) ≤ b - r / (q : ℝ) - t / (q : ℝ) :=
    ge_of_tendsto ht (Eventually.of_forall fun i => by unfold normalizedHomology; positivity)
  rw [sub_sub, ← add_div, sub_nonneg, div_le_iff₀ hp] at h
  have he : r + t ≤ b * q := by exact_mod_cast h
  rw [Nat.cast_sub he, Nat.cast_mul, Nat.cast_add, sub_div, mul_div_cancel_right₀ _ hp.ne',
    add_div, ← sub_sub]
  exact ht

omit [IsDomain R] in
theorem blockRankLimit_denominator {q d : ℕ}
    (hr : ∀ {i j : ℕ} (M : Mat (LocalizedGroupAlgebra G R) i j),
      ∃ r : ℕ, RankLimit M ((r : ℝ) / q))
    {T : Type w} [Ring T] (f : T →+* Mat (LocalizedGroupAlgebra G R) d d) (P : Mat T a b) :
    ∃ r : ℕ, ∀ ch : SeparatingChain G,
      Tendsto (fun n => normalizedRank (blockMatrix f P) (ch.subgroup n) / d)
        atTop (𝓝 ((r : ℝ) / (d * (q : ℝ)))) := by
  obtain ⟨r, h⟩ := hr (blockMatrix f P)
  refine ⟨r, fun ch => ?_⟩
  rw [div_mul_eq_div_div_swap]
  exact (h ch).div_const _

include hab in
theorem positiveCharacteristicHomologyLimit [T2Space G] {p : ℕ} [Fact p.Prime] [CharP R p]
    (hG : IsProPGroup p G) :
    Monotone (normalizedHomology A B) ∧
      ∀ ch : SeparatingChain G, Tendsto (fun n => normalizedHomology A B (ch.subgroup n))
        atTop (𝓝 (b - (⨆ U, normalizedRank A U) - (⨆ U, normalizedRank B U))) := by
  obtain ⟨ha, ha'⟩ := positiveCharacteristicApproximation p R G hG A
  obtain ⟨hb, hb'⟩ := positiveCharacteristicApproximation p R G hG B
  refine ⟨?_, homologyLimit_of_rankLimit A B hab ha' hb'⟩
  intro U V huv
  simp only [normalizedHomology_eq A B hab]
  exact sub_le_sub (sub_le_sub_left (ha huv) _) (hb huv)

end B0188
