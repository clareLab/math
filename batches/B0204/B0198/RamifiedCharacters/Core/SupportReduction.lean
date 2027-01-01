module

public import B0198.RamifiedCharacters.Core.FullCountReduction
public import B0198.RamifiedCharacters.Core.SupportTransport
public import B0198.RamifiedCharacters.Core.SupportFibres
public import B0198.RamifiedCharacters.Matching.SupportOffMatching

public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField Filter Topology

variable {D : Datum}

theorem coe_oddSupportFinset (a : SquareClass D.F) :
    (↑(oddSupportFinset D a) : Set (PrimeIdeal D.F)) = oddSupport (enlargedSet D) a :=
  Set.Finite.coe_toFinset _

theorem oddSupport_supportTwist_oddSupportFinset (a : SquareClass D.F) :
    oddSupport (enlargedSet D) (supportTwist D (oddSupportFinset D a)) =
      oddSupport (enlargedSet D) a := by
  rw [oddSupport_supportTwist ⟨a, (coe_oddSupportFinset a).symm⟩, coe_oddSupportFinset]

theorem sum_le_card_fibre_mul {α β : Type} [DecidableEq β] (s : Finset α) (g : α → β)
    (G : β → ℝ) (hG : ∀ b, 0 ≤ G b) (K : ℕ) (hK : ∀ b, (s.filter fun a => g a = b).card ≤ K) :
    ∑ a ∈ s, G (g a) ≤ ∑ b ∈ s.image g, (K : ℝ) * G b := by
  rw [Finset.sum_comp]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hK b) (hG b)

open scoped Classical in
theorem fullCountMeans_of_supportOffMatching
    (hfin : B0198.Arithmetic.Statements.FiniteDiscriminantSublevels.{0})
    (hbig : ∀ D : Datum, IsEnlargedSet D (enlargedSet D)) (hsup : Arith.SupportMoments)
    (hsec : Local.SectionFamilies) (hden : Arith.SampleDensity)
    (hoff : SupportOffMatchingSums) : FullCountMeans := by
  intro D d
  by_cases hd : HasReferencePair d
  swap
  · refine ⟨0, Filter.Eventually.of_forall fun X => ?_⟩
    have e : (fun a => (fullCount d X a : ℝ) * B0198.Sums.indicator (a ∈ LowGood' D X)) =
        fun _ => 0 := by
      funext a
      rw [fullCount_eq_zero hd, Nat.cast_zero, zero_mul]
    rw [e]
    exact average_le_const hfin le_rfl X fun _ => le_rfl
  have hS : D.S ⊆ enlargedSet D := (hbig D).1
  have hreg := regConst'_spec hsup hS
  obtain ⟨Dstar, C₀, hC₀⟩ := hoff D (hbig D) d hd
  obtain ⟨C, hC⟩ := card_labelSet_le_offMatching hsec hd (c₁ := (regConst' D).1) hreg.2.1 Dstar
  obtain ⟨Cf, hCf⟩ := exists_card_oddSupport_fibre_le (enlargedSet D)
  obtain ⟨Cs, hCs⟩ := exists_card_supports_le (F := D.F)
  obtain ⟨c, hc, hden'⟩ := hden D.F
  obtain ⟨Zs, hZs⟩ : ∃ Zs : Finset (Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2),
      Zs = (finite_unramifiedCocycles (hbig D) d).toFinset := ⟨_, rfl⟩
  rw [← hZs] at hC₀
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (Cf : ℝ) * (|C| * Zs.card * |Cs| + |C₀|) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK]
    exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _)
      (Nat.cast_nonneg _)) (abs_nonneg _)) (abs_nonneg _))
  have hZC : 0 ≤ |C| * (Zs.card : ℝ) := mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
  refine ⟨K / c, ?_⟩
  filter_upwards [hC, hC₀, hCs, hden', eventually_ge_atTop 1] with X hX hX₀ hXs hXd hX1
  have hXpos : (0 : ℝ) < X := by exact_mod_cast hX1
  obtain ⟨N, hN⟩ : ∃ N : SquareClass D.F → ℝ,
      N = fun a => ∑ zS ∈ Zs, ((labelSet d X a zS).ncard : ℝ) := ⟨_, rfl⟩
  have hN0 : ∀ a, 0 ≤ N a := fun a => by
    rw [hN]
    exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  obtain ⟨G, hG⟩ : ∃ G : Finset (PrimeIdeal D.F) → ℝ, G = fun U =>
      B0198.Sums.indicator (U ∈ regularSupports D X) *
        (B0198.Sums.indicator (SmallRank' D X (supportTwist D U)) * N (supportTwist D U)) :=
    ⟨_, rfl⟩
  have hG0 : ∀ U, 0 ≤ G U := fun U => by
    rw [hG]
    exact mul_nonneg (indicator_nonneg _) (mul_nonneg (indicator_nonneg _) (hN0 _))
  obtain ⟨Off, hOff⟩ : ∃ Off : Finset (PrimeIdeal D.F) → ℝ, Off = fun U =>
      B0198.Sums.indicator (SmallRank' D X (supportTwist D U)) *
        ∑ zS ∈ Zs, offMatching d X (supportTwist D U) Dstar zS /
          ∏ i : LargePosition D X (supportTwist D U), (annihilatorCard d i.1.1 : ℝ) :=
    ⟨_, rfl⟩
  have hstep1 : ∀ a, (fullCount d X a : ℝ) * B0198.Sums.indicator (a ∈ LowGood' D X) ≤
      G (oddSupportFinset D a) := by
    intro a
    by_cases hL : a ∈ LowGood' D X
    · rw [indicator_of_true hL, mul_one]
      have htw := oddSupport_supportTwist_oddSupportFinset a
      have hmem : oddSupportFinset D a ∈ regularSupports D X := by
        refine ⟨⟨a, (coe_oddSupportFinset a).symm⟩, localize (enlargedSet D) a, ?_⟩
        rw [coe_oddSupportFinset]
        exact (regular_iff_regularSupport _ _ _ _ _ _ a).1 hL.1
      have hsr : SmallRank' D X (supportTwist D (oddSupportFinset D a)) :=
        (smallRank'_congr htw X).2 hL.2.2
      rw [hG]
      beta_reduce
      rw [indicator_of_true hmem, indicator_of_true hsr, one_mul, one_mul, hN]
      beta_reduce
      have e : ∑ zS ∈ Zs,
          ((labelSet d X (supportTwist D (oddSupportFinset D a)) zS).ncard : ℝ) =
          ∑ zS ∈ Zs, ((labelSet d X a zS).ncard : ℝ) :=
        Finset.sum_congr rfl fun zS _ => by rw [ncard_labelSet_congr d X htw zS]
      rw [e]
      have h := fullCount_le_sum_labelSet (hbig D) hsec hd X a
      rw [← hZs] at h
      exact_mod_cast h
    · rw [indicator_of_false hL, mul_zero]
      exact hG0 _
  have hstep2 : ∀ U ∈ regularSupports D X, G U ≤ |C| * Zs.card + Off U := by
    intro U hU
    rw [hG, hOff]
    beta_reduce
    rw [indicator_of_true hU, one_mul]
    by_cases hsr : SmallRank' D X (supportTwist D U)
    · rw [indicator_of_true hsr, one_mul, one_mul, hN]
      beta_reduce
      obtain ⟨hreal, ξ, hξ⟩ := hU
      have htw := oddSupport_supportTwist hreal
      have hξ' : RegularSupport (enlargedSet D) (referenceFields' D) lowIntervals
          (regConst' D).1 (regConst' D).2 X ξ
            (oddSupport (enlargedSet D) (supportTwist D U)) := by
        rw [htw]
        exact hξ
      have h1 : ∑ zS ∈ Zs, ((labelSet d X (supportTwist D U) zS).ncard : ℝ) ≤
          ∑ zS ∈ Zs, (C + offMatching d X (supportTwist D U) Dstar zS /
            ∏ i : LargePosition D X (supportTwist D U), (annihilatorCard d i.1.1 : ℝ)) :=
        Finset.sum_le_sum fun zS _ => hX (supportTwist D U) ξ hξ' hsr zS
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h1
      have h2 : (Zs.card : ℝ) * C ≤ |C| * Zs.card := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (le_abs_self C) (Nat.cast_nonneg _)
      linarith
    · rw [indicator_of_false hsr, zero_mul, zero_mul, add_zero]
      exact hZC
  have hfinU := regularSupports_finite (D := D) X
  have hsfin := sample_finite (F := D.F) hfin X
  obtain ⟨s, hs⟩ : ∃ s : Finset (SquareClass D.F), s = hsfin.toFinset := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : Finset (Finset (PrimeIdeal D.F)), u = hfinU.toFinset := ⟨_, rfl⟩
  have hsum1 : ∑ a ∈ s, (fullCount d X a : ℝ) * B0198.Sums.indicator (a ∈ LowGood' D X) ≤
      ∑ U ∈ s.image (oddSupportFinset D), (Cf : ℝ) * G U := by
    refine (Finset.sum_le_sum fun a _ => hstep1 a).trans ?_
    refine sum_le_card_fibre_mul s (oddSupportFinset D) G hG0 Cf fun U => ?_
    have hsub : (↑(s.filter fun a => oddSupportFinset D a = U) : Set (SquareClass D.F)) ⊆
        {a | oddSupport (enlargedSet D) a = ↑U} := by
      intro a ha
      have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
      show oddSupport (enlargedSet D) a = ↑U
      rw [← ha', coe_oddSupportFinset]
    rw [← Set.ncard_coe_finset]
    exact (Set.ncard_le_ncard hsub (hCf ↑U).1).trans (hCf ↑U).2
  have hsum2 : ∑ U ∈ s.image (oddSupportFinset D), (Cf : ℝ) * G U ≤
      (Cf : ℝ) * ∑ U ∈ u, G U := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have e : ∑ U ∈ s.image (oddSupportFinset D), G U =
        ∑ U ∈ (s.image (oddSupportFinset D)).filter (· ∈ regularSupports D X), G U := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun U _ => ?_
      by_cases hU : U ∈ regularSupports D X
      · rw [ite_eq_left hU]
      · rw [ite_eq_right hU, hG]
        beta_reduce
        rw [indicator_of_false hU, zero_mul]
    rw [e]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun U hU => ?_) fun U _ _ => hG0 U
    rw [hu, Set.Finite.mem_toFinset]
    exact (Finset.mem_filter.mp hU).2
  have hsum3 : ∑ U ∈ u, G U ≤ |C| * Zs.card * u.card + ∑ U ∈ u, Off U := by
    calc ∑ U ∈ u, G U ≤ ∑ U ∈ u, (|C| * Zs.card + Off U) :=
          Finset.sum_le_sum fun U hU => hstep2 U (by
            rw [hu] at hU
            exact (Set.Finite.mem_toFinset _).mp hU)
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          ring
  have hOffsum : ∑ U ∈ u, Off U ≤ C₀ * X := by
    have e : ∑ᶠ U ∈ regularSupports D X, Off U = ∑ U ∈ u, Off U := by
      rw [hu]
      exact finsum_mem_eq_finite_toFinset_sum _ hfinU
    rw [← e, hOff]
    exact hX₀
  have hucard : (u.card : ℝ) ≤ |Cs| * X := by
    have h1 : u.card ≤
        ({U : Finset (PrimeIdeal D.F) | ∏ q ∈ U, primeNorm q ≤ X} : Set _).ncard := by
      rw [hu, ← Set.ncard_eq_toFinset_card _ hfinU]
      exact Set.ncard_le_ncard (regularSupports_subset X) (finite_supports (X : ℝ))
    calc (u.card : ℝ) ≤ _ := by exact_mod_cast h1
      _ ≤ Cs * X := hXs
      _ ≤ |Cs| * X := mul_le_mul_of_nonneg_right (le_abs_self Cs) hXpos.le
  have htotal : ∑ a ∈ s, (fullCount d X a : ℝ) * B0198.Sums.indicator (a ∈ LowGood' D X) ≤
      K * X := by
    have hC1 : |C| * Zs.card * u.card ≤ |C| * Zs.card * (|Cs| * X) :=
      mul_le_mul_of_nonneg_left hucard hZC
    have hC2 : C₀ * (X : ℝ) ≤ |C₀| * X := mul_le_mul_of_nonneg_right (le_abs_self C₀) hXpos.le
    have hCf0 : (0 : ℝ) ≤ Cf := Nat.cast_nonneg _
    calc _ ≤ _ := hsum1
      _ ≤ _ := hsum2
      _ ≤ (Cf : ℝ) * (|C| * Zs.card * u.card + ∑ U ∈ u, Off U) :=
          mul_le_mul_of_nonneg_left hsum3 hCf0
      _ ≤ (Cf : ℝ) * (|C| * Zs.card * (|Cs| * X) + |C₀| * X) :=
          mul_le_mul_of_nonneg_left (by linarith) hCf0
      _ = K * X := by
          rw [hK]
          ring
  have hcardpos : (0 : ℝ) < c * X := mul_pos hc hXpos
  have hcard : c * X ≤ (Nat.card (sample (Set.univ : Set (SquareClass D.F)) X) : ℝ) := hXd
  have hKX : 0 ≤ K * X := mul_nonneg hK0 hXpos.le
  unfold average
  rw [finsum_mem_eq_finite_toFinset_sum _ hsfin, ← hs]
  calc _ ≤ K * X / (Nat.card (sample (Set.univ : Set (SquareClass D.F)) X) : ℝ) :=
        div_le_div_of_nonneg_right htotal (Nat.cast_nonneg _)
    _ ≤ K * X / (c * X) := div_le_div_of_nonneg_left hKX hcardpos hcard
    _ = K / c := by
        rw [mul_div_mul_right _ _ hXpos.ne']

theorem firstMomentBoundsPaired_of_supports
    (hfin : B0198.Arithmetic.Statements.FiniteDiscriminantSublevels.{0})
    (hbig : ∀ D : Datum, IsEnlargedSet D (enlargedSet D)) (hsup : Arith.SupportMoments)
    (hdet : Arith.FrobeniusDetection) (hden : Arith.SampleDensity)
    (hrec : Local.BinaryCupReciprocity) (hsec : Local.SectionFamilies)
    (hoff : SupportOffMatchingSums) (hreq : RequiredChoicesMass) :
    Main.FirstMomentBoundsPaired :=
  firstMomentBoundsPaired_of_sections hfin hbig hsup hdet hden hrec hsec
    (fullCountMeans_of_supportOffMatching hfin hbig hsup hsec hden hoff) hreq

end B0198.Moment
