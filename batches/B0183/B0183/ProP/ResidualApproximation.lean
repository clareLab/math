module

public import B0183.ProP.IntegralRank

@[expose] public section

open B0176

noncomputable section

namespace B0183

open MonoidAlgebra IsLocalRing MatrixRepresentation Submodule.IsPrincipal

universe u v

variable {R : Type u} [CommRing R] [IsDomain R]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {a c : ℕ}

open Filter

def HasIntegralApproximation (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (R : Type u) [CommRing R] [IsDomain R] : Prop :=
  ∀ {m n : ℕ} (A : Mat (completedGroupAlgebra G R) m n),
    RankLimit (A.map (toLocalization G R)) (innerRank A)

theorem exists_rankLimit_of_threshold (A : Mat (LocalizedGroupAlgebra G R) a c)
    (h : ∀ (k : ℕ) (U : OpenNormalSubgroup G), (k : ℝ) < normalizedRank A U →
      ∀ ch : SeparatingChain G, ∀ s : ℝ, s < (k : ℝ) + 1 →
        ∀ᶠ i in atTop, s < normalizedRank A (ch.subgroup i)) :
    ∃ d : ℕ, RankLimit A d ∧ QuotientRankBound A d := by
  classical
  have hex : ∃ d : ℕ, QuotientRankBound A d := ⟨innerRank A, normalizedRank_le_innerRank A⟩
  let d := Nat.find hex
  have hd : QuotientRankBound A d := Nat.find_spec hex
  refine ⟨d, fun ch => tendsto_order.mpr ⟨fun s hs => ?_, fun s hs =>
    Eventually.of_forall fun i => (hd _).trans_lt hs⟩, hd⟩
  by_cases hz : d = 0
  · rw [hz, Nat.cast_zero] at hs
    exact Eventually.of_forall fun i => hs.trans_le (by unfold normalizedRank; positivity)
  have hn : ¬ QuotientRankBound A ((d - 1 : ℕ) : ℝ) := Nat.find_min hex (Nat.sub_one_lt hz)
  unfold QuotientRankBound at hn
  push Not at hn
  obtain ⟨U, hU⟩ := hn
  refine h _ U hU ch s ?_
  rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega)]
  exact hs

variable [IsLocalRing R] [IsPrincipalIdealRing R]

theorem rankLimit_of_residue (hr : HasIntegralApproximation G (ResidueField R))
    (hne : maximalIdeal R ≠ ⊥) (A : Mat (completedGroupAlgebra G R) a c) :
    ∃ d : ℕ, RankLimit (A.map (toLocalization G R)) d ∧
      QuotientRankBound (A.map (toLocalization G R)) d := by
  let s := generator (maximalIdeal R)
  have hs : ∀ a ∈ maximalIdeal R, s ∣ a := fun _ h => (mem_iff_generator_dvd _).mp h
  have hs0 : s ≠ 0 := by
    intro hz
    refine hne (bot_unique fun a ha => ?_)
    have h := hs _ ha
    rw [hz, zero_dvd_iff] at h
    exact Ideal.mem_bot.mpr h
  apply exists_rankLimit_of_threshold
  intro k U hk ch z hz
  obtain ⟨d, B, hB, hcomp⟩ := exists_integral_rank_lift ch s hs (generator_mem _) hs0 A U k hk
  let C := B.map (mapCoefficients G (residue R))
  have hlt : z + d < (innerRank C : ℝ) := by
    have h : (k : ℝ) + d + 1 ≤ innerRank C := by exact_mod_cast hB
    linarith
  filter_upwards [(tendsto_order.mp (hr C ch)).1 _ hlt] with i hi
  have h1 : z + d < integralRank B (ch.subgroup i) :=
    hi.trans_le (integralRank_map_le (residue R) B _)
  exact lt_of_add_lt_add_right (h1.trans_le (hcomp _))

end B0183
