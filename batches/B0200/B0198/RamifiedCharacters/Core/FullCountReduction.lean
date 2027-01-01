module

public import B0198.RamifiedCharacters.Core.MatchingBound
public import B0198.RamifiedCharacters.Core.FirstMomentAssembly
public import B0198.RamifiedCharacters.Matching.OffMatching

public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField Filter Topology

theorem average_le_const (hfin : B0198.Arithmetic.Statements.FiniteDiscriminantSublevels.{0})
    {F : Type} [Field F] [NumberField F] {f : SquareClass F → ℝ} {c : ℝ} (hc : 0 ≤ c) (X : ℕ)
    (h : ∀ a, f a ≤ c) : average Set.univ f X ≤ c := by
  have := (sample_finite (F := F) hfin X).fintype
  rw [average_eq_fintype_sum]
  rcases Nat.eq_zero_or_pos (Nat.card (sample (Set.univ : Set (SquareClass F)) X)) with h0 | hpos
  · rw [h0, Nat.cast_zero, div_zero]
    exact hc
  · rw [div_le_iff₀ (by exact_mod_cast hpos)]
    calc ∑ a : sample (Set.univ : Set (SquareClass F)) X, f a
        ≤ ∑ _a : sample (Set.univ : Set (SquareClass F)) X, c :=
          Finset.sum_le_sum fun a _ => h a
      _ = c * Nat.card (sample (Set.univ : Set (SquareClass F)) X) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card, mul_comm]

theorem indicator_le_one (P : Prop) : B0198.Sums.indicator P ≤ 1 := by
  by_cases h : P
  · rw [indicator_of_true h]
  · rw [indicator_of_false h]
    exact zero_le_one

theorem fullCount_eq_zero {D : Datum} {d : LowDatum D} (hd : ¬ HasReferencePair d) (X : ℕ)
    (a : SquareClass D.F) : fullCount d X a = 0 := by
  unfold fullCount
  convert Set.ncard_empty (Gal(D.L/D.F) → Residue D d.lattice 2) using 2
  ext θ
  exact ⟨fun hθ => absurd ⟨(a, θ), hθ.1, hθ.2.1⟩ hd, fun h => h.elim⟩

open scoped Classical in
theorem fullCountMeans_of_offMatching
    (hfin : B0198.Arithmetic.Statements.FiniteDiscriminantSublevels.{0})
    (hbig : ∀ D : Datum, IsEnlargedSet D (enlargedSet D)) (hsup : Arith.SupportMoments)
    (hsec : Local.SectionFamilies) (hoff : OffMatchingMeans) : FullCountMeans := by
  intro D d
  by_cases hd : HasReferencePair d
  · have hS : D.S ⊆ enlargedSet D := (hbig D).1
    have hreg := regConst'_spec hsup hS
    obtain ⟨Dstar, C₀, hC₀⟩ := hoff D (hbig D) d hd
    obtain ⟨C, hC⟩ := card_labelSet_le_offMatching hsec hd (c₁ := (regConst' D).1) hreg.2.1 Dstar
    refine ⟨|C| * ((finite_unramifiedCocycles (hbig D) d).toFinset.card : ℝ) + C₀, ?_⟩
    filter_upwards [hC, hC₀] with X hX hX₀
    have hpt : ∀ a ∈ sample (Set.univ : Set (SquareClass D.F)) X,
        (fullCount d X a : ℝ) * B0198.Sums.indicator (a ∈ LowGood' D X) ≤
          |C| * ((finite_unramifiedCocycles (hbig D) d).toFinset.card : ℝ) *
            B0198.Sums.indicator (Arith.Regular (enlargedSet D) (referenceFields' D) lowIntervals
              (regConst' D).1 (regConst' D).2 X a ∧ SmallRank' D X a) +
          B0198.Sums.indicator (Arith.Regular (enlargedSet D) (referenceFields' D) lowIntervals
              (regConst' D).1 (regConst' D).2 X a ∧ SmallRank' D X a) *
            ∑ zS ∈ (finite_unramifiedCocycles (hbig D) d).toFinset,
              offMatching d X a Dstar zS /
                ∏ i : LargePosition D X a, (annihilatorCard d i.1.1 : ℝ) := by
      intro a _
      by_cases hR : Arith.Regular (enlargedSet D) (referenceFields' D) lowIntervals
          (regConst' D).1 (regConst' D).2 X a ∧ SmallRank' D X a
      · rw [indicator_of_true hR, mul_one, one_mul]
        have h1 := fullCount_le_sum_labelSet (hbig D) hsec hd X a
        have h2 : ∑ zS ∈ (finite_unramifiedCocycles (hbig D) d).toFinset,
            ((labelSet d X a zS).ncard : ℝ) ≤
            ∑ zS ∈ (finite_unramifiedCocycles (hbig D) d).toFinset,
              (C + offMatching d X a Dstar zS /
                ∏ i : LargePosition D X a, (annihilatorCard d i.1.1 : ℝ)) :=
          Finset.sum_le_sum fun zS _ => hX a (localize (enlargedSet D) a) hR.1 hR.2 zS
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h2
        have h3 : ((finite_unramifiedCocycles (hbig D) d).toFinset.card : ℝ) * C ≤
            |C| * ((finite_unramifiedCocycles (hbig D) d).toFinset.card : ℝ) := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (le_abs_self C) (Nat.cast_nonneg _)
        have h4 : (fullCount d X a : ℝ) ≤ ∑ zS ∈ (finite_unramifiedCocycles (hbig D) d).toFinset,
            ((labelSet d X a zS).ncard : ℝ) := by
          exact_mod_cast h1
        by_cases hL : a ∈ LowGood' D X
        · rw [indicator_of_true hL, mul_one]
          linarith
        · rw [indicator_of_false hL, mul_zero]
          have : (0 : ℝ) ≤ fullCount d X a := Nat.cast_nonneg _
          linarith
      · have hL : a ∉ LowGood' D X := fun h => hR ⟨h.1, h.2.2⟩
        rw [indicator_of_false hR, indicator_of_false hL]
        simp
    have hm : average Set.univ (fun a => B0198.Sums.indicator (Arith.Regular (enlargedSet D)
        (referenceFields' D) lowIntervals (regConst' D).1 (regConst' D).2 X a ∧
          SmallRank' D X a)) X ≤ 1 :=
      average_le_const hfin zero_le_one X fun a => indicator_le_one _
    have hc0 : 0 ≤ |C| * ((finite_unramifiedCocycles (hbig D) d).toFinset.card : ℝ) := by
      positivity
    refine (average_le_average hfin X hpt).trans ?_
    rw [average_add' hfin, average_const_mul' hfin]
    have := mul_le_mul_of_nonneg_left hm hc0
    linarith
  · refine ⟨0, Filter.Eventually.of_forall fun X => ?_⟩
    have e : (fun a => (fullCount d X a : ℝ) * B0198.Sums.indicator (a ∈ LowGood' D X)) =
        fun _ => 0 := by
      funext a
      rw [fullCount_eq_zero hd, Nat.cast_zero, zero_mul]
    rw [e]
    exact average_le_const hfin le_rfl X fun _ => le_rfl

end B0198.Moment
