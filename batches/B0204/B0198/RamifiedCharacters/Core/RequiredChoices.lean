module

public import B0198.RamifiedCharacters.Core.MissingCounts
public import B0198.RamifiedCharacters.Core.SupportReduction
public import B0198.RamifiedCharacters.Core.DetectionMass
public import B0198.RamifiedCharacters.Matching.MissingOffMatching
public import B0198.RamifiedCharacters.Core.FirstMomentRectangles

@[expose] public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField Filter Topology

variable {D : Datum}

def missingSetOn (d : LowDatum D) (k X : ℕ) (P : Finset (PrimeIdeal D.F))
    (Q : Set (PrimeIdeal D.F)) (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2)
    (I : ℝ → ℝ × ℝ) (v : Residue D d.lattice 1) : Set (P → Residue D d.lattice 1 × ZMod 2) :=
  {m | m ∈ labelSetOn d P Q zS ∧ ∀ p : P, p.1 ∈ Q → (I (bOf X)).1 ≤ cellLogLog X p.1 →
    cellLogLog X p.1 ≤ (I (bOf X)).2 → IsSplitIn (levelField d (k + 1)) p.1 → (m p).1 ≠ v}

theorem ncard_missing_congr (d : LowDatum D) (k X : ℕ) {a a' : SquareClass D.F}
    (h : oddSupport (enlargedSet D) a = oddSupport (enlargedSet D) a')
    (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2) (I : ℝ → ℝ × ℝ)
    (v : Residue D d.lattice 1) :
    {m | m ∈ labelSet d X a zS ∧ MissesLabel d k X a I v m}.ncard =
      {m | m ∈ labelSet d X a' zS ∧ MissesLabel d k X a' I v m}.ncard := by
  change (missingSetOn d k X (oddSupportFinset D a) (largePrimes D X a) zS I v).ncard =
    (missingSetOn d k X (oddSupportFinset D a') (largePrimes D X a') zS I v).ncard
  rw [oddSupportFinset_congr h, largePrimes_congr h]

open scoped Classical in
theorem exists_sum_missing_le
    (hfin : B0198.Arithmetic.Statements.FiniteDiscriminantSublevels.{0})
    (hbig : ∀ D : Datum, IsEnlargedSet D (enlargedSet D)) (hsup : Arith.SupportMoments)
    (hoff : MissingOffMatchingSums) (D : Datum)
    {d : LowDatum D} (hd : HasReferencePair d) {k : ℕ} (hk : 7 ≤ k)
    {I : ℝ → ℝ × ℝ} (hI : I ∈ intervalList k) (v : Residue D d.lattice 1) (M : ℕ) :
    ∃ C : ℝ, ∀ᶠ X : ℕ in atTop,
      ∑ a ∈ (sample_finite (F := D.F) hfin X).toFinset,
        B0198.Sums.indicator (a ∈ LowGood' D X ∧ Arith.Regular (enlargedSet D)
          (levelFields' D (k + 1)) (intervalList k) (regConstK' D k).1 (regConstK' D k).2 X a) *
        ∑ zS ∈ (finite_unramifiedCocycles (hbig D) d).toFinset,
          (({m | m ∈ labelSet d X a zS ∧ MissesLabel d k X a I v m}.ncard : ℕ) : ℝ) ≤
        C * X / bOf X ^ M := by
  have hS : D.S ⊆ enlargedSet D := (hbig D).1
  have hk1 : 1 ≤ k := by omega
  have hreg := regConst'_spec hsup hS
  obtain ⟨Dstar, C₀, hC₀⟩ := hoff D (hbig D) d hd k hk I hI v M
  have hmatch := card_missing_le_offMissing hd (c₁ := (regConst' D).1)
    (e₁ := (regConstK' D k).1) (e₂ := (regConstK' D k).2) hreg.2.1 Dstar hk1 hI v M
  obtain ⟨Cf, hCf⟩ := exists_card_oddSupport_fibre_le (enlargedSet D)
  obtain ⟨Cs, hCs⟩ := exists_card_supports_le (F := D.F)
  obtain ⟨Zs, hZs⟩ : ∃ Zs : Finset (Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2),
      Zs = (finite_unramifiedCocycles (hbig D) d).toFinset := ⟨_, rfl⟩
  rw [← hZs] at hC₀
  rw [← hZs]
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (Cf : ℝ) * (Zs.card * |Cs| + |C₀|) := ⟨_, rfl⟩
  refine ⟨K, ?_⟩
  filter_upwards [hmatch, hC₀, hCs, eventually_ge_atTop 1,
    tendsto_bOf.eventually (eventually_ge_atTop 1)] with X hX hX₀ hXs hX1 hb1
  have hXpos : (0 : ℝ) < X := by exact_mod_cast hX1
  have hb0 : 0 < bOf X := by linarith
  have hbM : 0 < bOf X ^ M := pow_pos hb0 M
  obtain ⟨N, hN⟩ : ∃ N : SquareClass D.F → ℝ, N = fun a => ∑ zS ∈ Zs,
      (({m | m ∈ labelSet d X a zS ∧ MissesLabel d k X a I v m}.ncard : ℕ) : ℝ) := ⟨_, rfl⟩
  have hN0 : ∀ a, 0 ≤ N a := fun a => by
    rw [hN]
    exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  obtain ⟨G, hG⟩ : ∃ G : Finset (PrimeIdeal D.F) → ℝ, G = fun U =>
      B0198.Sums.indicator (U ∈ levelRegularSupports D k X) *
        (B0198.Sums.indicator (SmallRank' D X (supportTwist D U)) * N (supportTwist D U)) :=
    ⟨_, rfl⟩
  have hG0 : ∀ U, 0 ≤ G U := fun U => by
    rw [hG]
    exact mul_nonneg (indicator_nonneg _) (mul_nonneg (indicator_nonneg _) (hN0 _))
  obtain ⟨Off, hOff⟩ : ∃ Off : Finset (PrimeIdeal D.F) → ℝ, Off = fun U =>
      B0198.Sums.indicator (SmallRank' D X (supportTwist D U)) *
        ∑ zS ∈ Zs, offMissing d k X (supportTwist D U) Dstar zS I v /
          ∏ i : LargePosition D X (supportTwist D U), (annihilatorCard d i.1.1 : ℝ) :=
    ⟨_, rfl⟩
  have hstep1 : ∀ a, B0198.Sums.indicator (a ∈ LowGood' D X ∧ Arith.Regular (enlargedSet D)
      (levelFields' D (k + 1)) (intervalList k) (regConstK' D k).1 (regConstK' D k).2 X a) *
        N a ≤ G (oddSupportFinset D a) := by
    intro a
    by_cases hL : a ∈ LowGood' D X ∧ Arith.Regular (enlargedSet D) (levelFields' D (k + 1))
        (intervalList k) (regConstK' D k).1 (regConstK' D k).2 X a
    · rw [indicator_of_true hL, one_mul]
      have htw := oddSupport_supportTwist_oddSupportFinset a
      have hmem : oddSupportFinset D a ∈ levelRegularSupports D k X := by
        refine ⟨⟨⟨a, (coe_oddSupportFinset a).symm⟩, localize (enlargedSet D) a, ?_⟩,
          localize (enlargedSet D) a, ?_⟩
        · rw [coe_oddSupportFinset]
          exact (regular_iff_regularSupport _ _ _ _ _ _ a).1 hL.1.1
        · rw [coe_oddSupportFinset]
          exact (regular_iff_regularSupport _ _ _ _ _ _ a).1 hL.2
      have hsr : SmallRank' D X (supportTwist D (oddSupportFinset D a)) :=
        (smallRank'_congr htw X).2 hL.1.2.2
      rw [hG]
      beta_reduce
      rw [indicator_of_true hmem, indicator_of_true hsr, one_mul, one_mul, hN]
      beta_reduce
      exact le_of_eq (Finset.sum_congr rfl fun zS _ => by
        rw [ncard_missing_congr d k X htw zS I v])
    · rw [indicator_of_false hL, zero_mul]
      exact hG0 _
  have hstep2 : ∀ U ∈ levelRegularSupports D k X,
      G U ≤ Zs.card * (1 / bOf X ^ M) + Off U := by
    intro U hU
    rw [hG, hOff]
    beta_reduce
    rw [indicator_of_true hU, one_mul]
    have hZ0 : (0 : ℝ) ≤ Zs.card * (1 / bOf X ^ M) := by positivity
    by_cases hsr : SmallRank' D X (supportTwist D U)
    · rw [indicator_of_true hsr, one_mul, one_mul, hN]
      beta_reduce
      obtain ⟨⟨hreal, ξ, hξ⟩, ξ', hξ'⟩ := hU
      have htw := oddSupport_supportTwist hreal
      have h₁ : RegularSupport (enlargedSet D) (referenceFields' D) lowIntervals
          (regConst' D).1 (regConst' D).2 X ξ
            (oddSupport (enlargedSet D) (supportTwist D U)) := by
        rw [htw]
        exact hξ
      have h₂ : RegularSupport (enlargedSet D) (levelFields' D (k + 1)) (intervalList k)
          (regConstK' D k).1 (regConstK' D k).2 X ξ'
            (oddSupport (enlargedSet D) (supportTwist D U)) := by
        rw [htw]
        exact hξ'
      have h1 := Finset.sum_le_sum fun zS (_ : zS ∈ Zs) =>
        hX (supportTwist D U) ξ ξ' h₁ h₂ hsr zS
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h1
      exact h1
    · rw [indicator_of_false hsr, zero_mul, zero_mul, add_zero]
      exact hZ0
  have hfinU : (levelRegularSupports D k X).Finite :=
    (regularSupports_finite (D := D) X).subset fun U hU => hU.1
  have hsfin := sample_finite (F := D.F) hfin X
  obtain ⟨s, hs⟩ : ∃ s : Finset (SquareClass D.F), s = hsfin.toFinset := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : Finset (Finset (PrimeIdeal D.F)), u = hfinU.toFinset := ⟨_, rfl⟩
  rw [← hs]
  have hsum1 : ∑ a ∈ s, B0198.Sums.indicator (a ∈ LowGood' D X ∧ Arith.Regular (enlargedSet D)
      (levelFields' D (k + 1)) (intervalList k) (regConstK' D k).1 (regConstK' D k).2 X a) *
        N a ≤ ∑ U ∈ s.image (oddSupportFinset D), (Cf : ℝ) * G U := by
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
        ∑ U ∈ (s.image (oddSupportFinset D)).filter (· ∈ levelRegularSupports D k X), G U := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun U _ => ?_
      by_cases hU : U ∈ levelRegularSupports D k X
      · rw [ite_eq_left hU]
      · rw [ite_eq_right hU, hG]
        beta_reduce
        rw [indicator_of_false hU, zero_mul]
    rw [e]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun U hU => ?_) fun U _ _ => hG0 U
    rw [hu, Set.Finite.mem_toFinset]
    exact (Finset.mem_filter.mp hU).2
  have hsum3 : ∑ U ∈ u, G U ≤ Zs.card * (1 / bOf X ^ M) * u.card + ∑ U ∈ u, Off U := by
    calc ∑ U ∈ u, G U ≤ ∑ U ∈ u, (Zs.card * (1 / bOf X ^ M) + Off U) :=
          Finset.sum_le_sum fun U hU => hstep2 U (by
            rw [hu] at hU
            exact (Set.Finite.mem_toFinset _).mp hU)
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          ring
  have hOffsum : ∑ U ∈ u, Off U ≤ C₀ * X / bOf X ^ M := by
    have e : ∑ᶠ U ∈ levelRegularSupports D k X, Off U = ∑ U ∈ u, Off U := by
      rw [hu]
      exact finsum_mem_eq_finite_toFinset_sum _ hfinU
    rw [← e, hOff]
    exact hX₀
  have hucard : (u.card : ℝ) ≤ |Cs| * X := by
    have h1 : u.card ≤
        ({U : Finset (PrimeIdeal D.F) | ∏ q ∈ U, primeNorm q ≤ X} : Set _).ncard := by
      rw [hu, ← Set.ncard_eq_toFinset_card _ hfinU]
      exact Set.ncard_le_ncard (fun U hU => regularSupports_subset X hU.1)
        (finite_supports (X : ℝ))
    calc (u.card : ℝ) ≤ _ := by exact_mod_cast h1
      _ ≤ Cs * X := hXs
      _ ≤ |Cs| * X := mul_le_mul_of_nonneg_right (le_abs_self Cs) hXpos.le
  have hC2 : C₀ * (X : ℝ) / bOf X ^ M ≤ |C₀| * X / bOf X ^ M :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C₀) hXpos.le) hbM.le
  have hZu : Zs.card * (1 / bOf X ^ M) * u.card ≤ Zs.card * (1 / bOf X ^ M) * (|Cs| * X) :=
    mul_le_mul_of_nonneg_left hucard (by positivity)
  have hCf0 : (0 : ℝ) ≤ Cf := Nat.cast_nonneg _
  have hN' : ∀ a, B0198.Sums.indicator (a ∈ LowGood' D X ∧ Arith.Regular (enlargedSet D)
      (levelFields' D (k + 1)) (intervalList k) (regConstK' D k).1 (regConstK' D k).2 X a) *
        ∑ zS ∈ Zs, (({m | m ∈ labelSet d X a zS ∧ MissesLabel d k X a I v m}.ncard : ℕ) : ℝ) =
      B0198.Sums.indicator (a ∈ LowGood' D X ∧ Arith.Regular (enlargedSet D)
        (levelFields' D (k + 1)) (intervalList k) (regConstK' D k).1 (regConstK' D k).2 X a) *
        N a := fun a => by rw [hN]
  rw [Finset.sum_congr rfl fun a _ => hN' a]
  calc _ ≤ _ := hsum1
    _ ≤ _ := hsum2
    _ ≤ (Cf : ℝ) * (Zs.card * (1 / bOf X ^ M) * u.card + ∑ U ∈ u, Off U) :=
        mul_le_mul_of_nonneg_left hsum3 hCf0
    _ ≤ (Cf : ℝ) * (Zs.card * (1 / bOf X ^ M) * (|Cs| * X) + |C₀| * X / bOf X ^ M) :=
        mul_le_mul_of_nonneg_left (by linarith) hCf0
    _ = K * X / bOf X ^ M := by
        rw [hK]
        simp only [div_eq_mul_inv]
        ring

theorem exists_finset_sum_le {ι : Type} (s : Finset ι) (f : ι → ℕ → ℝ) (g : ℕ → ℝ)
    (h : ∀ i ∈ s, ∃ C : ℝ, ∀ᶠ X : ℕ in atTop, f i X ≤ C * g X) :
    ∃ C : ℝ, ∀ᶠ X : ℕ in atTop, ∑ i ∈ s, f i X ≤ C * g X := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, Filter.Eventually.of_forall fun X => by simp⟩
  | insert i s hi ih =>
    obtain ⟨C₁, h₁⟩ := h i (Finset.mem_insert_self i s)
    obtain ⟨C₂, h₂⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    refine ⟨C₁ + C₂, ?_⟩
    filter_upwards [h₁, h₂] with X hX₁ hX₂
    rw [Finset.sum_insert hi, add_mul]
    linarith

open scoped Classical in
theorem requiredChoicesMass_of_missing
    (hfin : B0198.Arithmetic.Statements.FiniteDiscriminantSublevels.{0})
    (hbig : ∀ D : Datum, IsEnlargedSet D (enlargedSet D)) (hsup : Arith.SupportMoments)
    (hsec : Local.SectionFamilies) (hden : Arith.SampleDensity)
    (hoff : MissingOffMatchingSums) : RequiredChoicesMass := by
  intro D k hk M
  set Ds := (Finset.univ : Finset (LowDatum D)).filter HasReferencePair
  set Is := (intervalList k).toFinset
  let T : LowDatum D → (ℝ → ℝ × ℝ) → ℕ → SquareClass D.F → ℝ := fun d I X a =>
    ∑ v : Residue D d.lattice 1,
      B0198.Sums.indicator (a ∈ LowGood' D X ∧ Arith.Regular (enlargedSet D)
        (levelFields' D (k + 1)) (intervalList k) (regConstK' D k).1 (regConstK' D k).2 X a) *
      ∑ zS ∈ (finite_unramifiedCocycles (hbig D) d).toFinset,
        (({m | m ∈ labelSet d X a zS ∧ MissesLabel d k X a I v m}.ncard : ℕ) : ℝ)
  have hT0 : ∀ d I X a, 0 ≤ T d I X a := fun d I X a =>
    Finset.sum_nonneg fun _ _ => mul_nonneg (indicator_nonneg _)
      (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
  have hall : ∃ C : ℝ, ∀ᶠ X : ℕ in atTop,
      ∑ d ∈ Ds, ∑ I ∈ Is, ∑ a ∈ (sample_finite (F := D.F) hfin X).toFinset, T d I X a ≤
        C * (X / bOf X ^ M) := by
    refine exists_finset_sum_le Ds _ _ fun d hd => ?_
    refine exists_finset_sum_le Is _ _ fun I hI => ?_
    have h : ∀ v ∈ (Finset.univ : Finset (Residue D d.lattice 1)), ∃ C : ℝ,
        ∀ᶠ X : ℕ in atTop, (∑ a ∈ (sample_finite (F := D.F) hfin X).toFinset,
          B0198.Sums.indicator (a ∈ LowGood' D X ∧ Arith.Regular (enlargedSet D)
            (levelFields' D (k + 1)) (intervalList k) (regConstK' D k).1 (regConstK' D k).2
              X a) *
          ∑ zS ∈ (finite_unramifiedCocycles (hbig D) d).toFinset,
            (({m | m ∈ labelSet d X a zS ∧ MissesLabel d k X a I v m}.ncard : ℕ) : ℝ)) ≤
          C * (X / bOf X ^ M) := by
      intro v _
      obtain ⟨C, hC⟩ := exists_sum_missing_le hfin hbig hsup hoff D
        (Finset.mem_filter.1 hd).2 hk (List.mem_toFinset.1 hI) v M
      exact ⟨C, hC.mono fun X hX => by rw [← mul_div_assoc]; exact hX⟩
    obtain ⟨C, hC⟩ := exists_finset_sum_le _ _ _ h
    refine ⟨C, hC.mono fun X hX => ?_⟩
    rw [Finset.sum_comm]
    exact hX
  obtain ⟨C, hC⟩ := hall
  obtain ⟨c, hc, hden'⟩ := hden D.F
  refine ⟨|C| / c, ?_⟩
  filter_upwards [hC, hden', eventually_ge_atTop 1,
    tendsto_bOf.eventually (eventually_ge_atTop 1)] with X hX hXd hX1 hb1
  have hXpos : (0 : ℝ) < X := by exact_mod_cast hX1
  have hb0 : 0 < bOf X := by linarith
  have hbM : 0 < bOf X ^ M := pow_pos hb0 M
  have hsfin := sample_finite (F := D.F) hfin X
  set s := hsfin.toFinset
  have hpoint : ∀ a, (a ∈ LowGood' D X ∧ Arith.Regular (enlargedSet D)
      (levelFields' D (k + 1)) (intervalList k) (regConstK' D k).1 (regConstK' D k).2 X a ∧
        ¬ Req D k X a) → 1 ≤ ∑ d ∈ Ds, ∑ I ∈ Is, T d I X a := by
    rintro a ⟨hL, hR, hbad⟩
    obtain ⟨d, hd, zS, hzS, m, hm, I, hI, v, hv⟩ := exists_missesLabel (hbig D) hsec hbad
    have hdD : d ∈ Ds := Finset.mem_filter.2 ⟨Finset.mem_univ _, hd⟩
    have hIs : I ∈ Is := List.mem_toFinset.2 hI
    have hpos : 1 ≤ (({m | m ∈ labelSet d X a zS ∧ MissesLabel d k X a I v m}.ncard : ℕ) : ℝ) := by
      have : 0 < {m | m ∈ labelSet d X a zS ∧ MissesLabel d k X a I v m}.ncard :=
        (Set.ncard_pos (Set.toFinite _)).2 ⟨m, hm, hv⟩
      exact_mod_cast this
    calc (1 : ℝ) ≤ (({m | m ∈ labelSet d X a zS ∧ MissesLabel d k X a I v m}.ncard : ℕ) : ℝ) :=
          hpos
      _ ≤ ∑ zS' ∈ (finite_unramifiedCocycles (hbig D) d).toFinset,
            (({m | m ∈ labelSet d X a zS' ∧ MissesLabel d k X a I v m}.ncard : ℕ) : ℝ) :=
          Finset.single_le_sum (f := fun zS' => (({m | m ∈ labelSet d X a zS' ∧
            MissesLabel d k X a I v m}.ncard : ℕ) : ℝ)) (fun _ _ => Nat.cast_nonneg _) hzS
      _ = B0198.Sums.indicator (a ∈ LowGood' D X ∧ Arith.Regular (enlargedSet D)
            (levelFields' D (k + 1)) (intervalList k) (regConstK' D k).1 (regConstK' D k).2
              X a) *
          ∑ zS' ∈ (finite_unramifiedCocycles (hbig D) d).toFinset,
            (({m | m ∈ labelSet d X a zS' ∧ MissesLabel d k X a I v m}.ncard : ℕ) : ℝ) := by
          rw [indicator_of_true ⟨hL, hR⟩, one_mul]
      _ ≤ T d I X a := Finset.single_le_sum (f := fun v' : Residue D d.lattice 1 =>
            B0198.Sums.indicator (a ∈ LowGood' D X ∧ Arith.Regular (enlargedSet D)
              (levelFields' D (k + 1)) (intervalList k) (regConstK' D k).1 (regConstK' D k).2
                X a) *
            ∑ zS' ∈ (finite_unramifiedCocycles (hbig D) d).toFinset,
              (({m | m ∈ labelSet d X a zS' ∧ MissesLabel d k X a I v' m}.ncard : ℕ) : ℝ))
            (fun _ _ => mul_nonneg (indicator_nonneg _)
              (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)) (Finset.mem_univ v)
      _ ≤ ∑ I' ∈ Is, T d I' X a :=
          Finset.single_le_sum (f := fun I' => T d I' X a) (fun I' _ => hT0 d I' X a) hIs
      _ ≤ ∑ d' ∈ Ds, ∑ I' ∈ Is, T d' I' X a :=
          Finset.single_le_sum (f := fun d' => ∑ I' ∈ Is, T d' I' X a)
            (fun d' _ => Finset.sum_nonneg fun I' _ => hT0 d' I' X a) hdD
  have hcount : ({a | a ∈ sample (Set.univ : Set (SquareClass D.F)) X ∧
      (a ∈ LowGood' D X ∧ Arith.Regular (enlargedSet D) (levelFields' D (k + 1))
        (intervalList k) (regConstK' D k).1 (regConstK' D k).2 X a ∧ ¬ Req D k X a)}.ncard : ℝ) ≤
      C * (X / bOf X ^ M) := by
    have hsub : {a | a ∈ sample (Set.univ : Set (SquareClass D.F)) X ∧
        (a ∈ LowGood' D X ∧ Arith.Regular (enlargedSet D) (levelFields' D (k + 1))
          (intervalList k) (regConstK' D k).1 (regConstK' D k).2 X a ∧ ¬ Req D k X a)} =
        ↑(s.filter fun a => a ∈ LowGood' D X ∧ Arith.Regular (enlargedSet D)
          (levelFields' D (k + 1)) (intervalList k) (regConstK' D k).1 (regConstK' D k).2 X a ∧
            ¬ Req D k X a) := by
      ext a
      simp [s]
    rw [hsub, Set.ncard_coe_finset, Finset.card_filter]
    push_cast
    calc ∑ a ∈ s, (if a ∈ LowGood' D X ∧ Arith.Regular (enlargedSet D) (levelFields' D (k + 1))
          (intervalList k) (regConstK' D k).1 (regConstK' D k).2 X a ∧ ¬ Req D k X a
            then (1 : ℝ) else 0)
        ≤ ∑ a ∈ s, ∑ d ∈ Ds, ∑ I ∈ Is, T d I X a := by
          refine Finset.sum_le_sum fun a _ => ?_
          split_ifs with h
          · exact hpoint a h
          · exact Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun I _ => hT0 d I X a
      _ = ∑ d ∈ Ds, ∑ I ∈ Is, ∑ a ∈ s, T d I X a := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun d _ => Finset.sum_comm
      _ ≤ C * (X / bOf X ^ M) := hX
  have hcardpos : (0 : ℝ) < c * X := mul_pos hc hXpos
  rw [mass_eq_ncard hfin]
  calc ({a | a ∈ sample (Set.univ : Set (SquareClass D.F)) X ∧
        (a ∈ LowGood' D X ∧ Arith.Regular (enlargedSet D) (levelFields' D (k + 1))
          (intervalList k) (regConstK' D k).1 (regConstK' D k).2 X a ∧ ¬ Req D k X a)}.ncard :
          ℝ) / Nat.card (sample (Set.univ : Set (SquareClass D.F)) X) * bOf X ^ M
      ≤ (|C| * (X / bOf X ^ M)) / (c * X) * bOf X ^ M := by
        refine mul_le_mul_of_nonneg_right ?_ hbM.le
        refine div_le_div₀ (by positivity) (hcount.trans (mul_le_mul_of_nonneg_right
          (le_abs_self C) (by positivity))) hcardpos hXd
    _ = |C| / c := by
        have h1 := hXpos.ne'
        have h2 := hbM.ne'
        have h3 := hc.ne'
        field_simp

theorem firstMomentBoundsPaired_of_missing
    (hfin : B0198.Arithmetic.Statements.FiniteDiscriminantSublevels.{0})
    (hbig : ∀ D : Datum, IsEnlargedSet D (enlargedSet D)) (hsup : Arith.SupportMoments)
    (hdet : Arith.FrobeniusDetection) (hden : Arith.SampleDensity)
    (hrec : Local.BinaryCupReciprocity) (hsec : Local.SectionFamilies)
    (hrect : B0198.Moment.Arith.GaloisRectangleDyadic) (hrow : Means.RowCharacters)
    (hspec : B0198.Moment.Arith.IsEnlargedAll) (hmiss : MissingOffMatchingSums) :
    Main.FirstMomentBoundsPaired :=
  firstMomentBoundsPaired_of_rectangles hfin hbig hsup hdet hden hrec hsec hrect hrow hspec
    (requiredChoicesMass_of_missing hfin hbig hsup hsec hden hmiss)

end B0198.Moment
