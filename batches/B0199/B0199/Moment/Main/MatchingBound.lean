module

public import B0199.Moment.Main.MatchingCases
public import B0199.Moment.Main.FirstMomentReduction
public import B0199.Moment.Main.FirstMomentSplit
public import B0198.RamifiedCharacters.Core.CaseCounts
public import B0198.RamifiedCharacters.Core.WindowCounts
public import B0198.RamifiedCharacters.Core.MatchingBound

@[expose] public section

noncomputable section

namespace B0199.Moment.Main

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Filter Topology

variable {D : Datum}

theorem tendsto_logLog : Tendsto (fun H : ℝ => Real.log (Real.log H)) atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

theorem closure_eq_top_of_all_labels (d : LowDatum D) {ι : Type}
    (m : ι → Residue D d.lattice 1) (J : Set ι)
    (hall : ∀ v : Residue D d.lattice 1, ∃ i ∈ J, m i = v) :
    AddSubgroup.closure {x | ∃ i ∈ J, ∃ σ : Gal(D.L/D.F), x = extendedAction d σ (m i, 1)} =
      ⊤ := by
  set A := AddSubgroup.closure
    {x | ∃ i ∈ J, ∃ σ : Gal(D.L/D.F), x = extendedAction d σ (m i, 1)}
  have hmem : ∀ v, ((v, 1) : Residue D d.lattice 1 × ZMod D.p) ∈ A := by
    intro v
    obtain ⟨i, hi, hv⟩ := hall v
    exact AddSubgroup.subset_closure ⟨i, hi, 1, by rw [extendedAction_one, hv]⟩
  rw [eq_top_iff]
  rintro ⟨v, c⟩ -
  have e : ((v, c) : Residue D d.lattice 1 × ZMod D.p) =
      ((v, 1) - (0, 1)) + c.val • ((0, 1) : Residue D d.lattice 1 × ZMod D.p) := by
    refine Prod.ext ?_ ?_
    · simp
    · simp
  rw [e]
  exact A.add_mem (A.sub_mem (hmem v) (hmem 0)) (A.nsmul_mem (hmem 0) _)

theorem kernelCard_le (d : LowDatum D) (q : PrimeIdeal D.F) :
    kernelCard d q ≤ Fintype.card (Residue D d.lattice 1) := by
  rw [kernelCard, ← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective _ Subtype.coe_injective

open scoped Classical in
theorem card_missing_smallLabels_le (d : LowDatum D) (H : ℝ) (P : Finset (PrimeIdeal D.F))
    (γ : PrimeIdeal D.F → ZMod D.p)
    (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p) (J : Finset P)
    (hJ : ∀ q ∈ J, IsSplitIn (K1 d) q.1) :
    ({s | s ∈ smallLabels d H P γ zS ∧ ∃ v, ∀ q ∈ J, s q ≠ v}.ncard : ℝ) ≤
      Fintype.card (Residue D d.lattice 1) *
        (∏ q : P, (kernelCard d q.1 : ℝ)) *
        (1 - 1 / (Fintype.card (Residue D d.lattice 1) : ℝ)) ^ J.card := by
  set N := Fintype.card (Residue D d.lattice 1)
  let Sol : P → Finset (Residue D d.lattice 1) := fun q =>
    Finset.univ.filter fun s =>
      d.column (selPhi D q.1) = residueAct D d.lattice 1 (selPhi D q.1) s - s
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (Fintype.card_pos : 0 < N)
  have hN : (0 : ℝ) < N := by linarith
  have h1 : ({s | s ∈ smallLabels d H P γ zS ∧ ∃ v, ∀ q ∈ J, s q ≠ v}.ncard : ℝ) ≤
      (({s : P → Residue D d.lattice 1 | (∀ q, s q ∈ Sol q) ∧
        ∃ v, ∀ q ∈ J, s q ≠ v}.ncard : ℕ) : ℝ) := by
    refine Nat.cast_le.2 (Set.ncard_le_ncard ?_ (Set.toFinite _))
    rintro s ⟨hs, v, hv⟩
    exact ⟨fun q => Finset.mem_filter.2 ⟨Finset.mem_univ _, hs.1 q⟩, v, hv⟩
  have h2 := B0198.Moment.card_missing_labels_le Sol J
  have hSol : ∀ q, ((Sol q).card : ℝ) ≤ kernelCard d q.1 := by
    intro q
    have h := card_first_solutions_le d q.1 (d.column (selPhi D q.1))
    have e : (Sol q).card = {s | d.column (selPhi D q.1) =
        residueAct D d.lattice 1 (selPhi D q.1) s - s}.ncard := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext s
      simp [Sol]
    rw [e]
    exact_mod_cast h
  have h3 : ∏ q ∈ Finset.univ.filter (· ∉ J), ((Sol q).card : ℝ) ≤
      ∏ q ∈ Finset.univ.filter (· ∉ J), (kernelCard d q.1 : ℝ) :=
    Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun q _ => hSol q
  have e1 : ∏ q : P, (kernelCard d q.1 : ℝ) =
      (N : ℝ) ^ J.card * ∏ q ∈ Finset.univ.filter (· ∉ J), (kernelCard d q.1 : ℝ) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ J)]
    congr 1
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.prod_congr rfl fun q hq => by
        rw [kernelCard_of_split d (hJ q hq), Nat.card_eq_fintype_card],
      Finset.prod_const]
  have e2 : ((N : ℝ) - 1) ^ J.card = (N : ℝ) ^ J.card * (1 - 1 / N) ^ J.card := by
    rw [← mul_pow, mul_sub, mul_one, mul_one_div_cancel hN.ne']
  have hpow : 0 ≤ ((N : ℝ) - 1) ^ J.card := pow_nonneg (by linarith) _
  calc _ ≤ _ := h1
    _ ≤ _ := h2
    _ ≤ (N : ℝ) * ((∏ q ∈ Finset.univ.filter (· ∉ J), (kernelCard d q.1 : ℝ)) *
          ((N : ℝ) - 1) ^ J.card) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hpow) hN.le
    _ = _ := by
        rw [e1, e2]
        ring

open scoped Classical in
theorem matchingBound (hmo : Algebra.MatchingOdd) (hbig : Arith.EnlargedSetSpec)
    (hsec : Local.SectionFamiliesP)
    (hsm : Arith.SupportMomentsP) : MatchingBoundP := by
  intro D d Dstar
  obtain ⟨-, hc₂, -⟩ := regConst_spec hbig hsm D
  set c₂ := (regConst D).2
  set q := Fintype.card (Residue D d.lattice 1)
  set μ := Fintype.card (Residue D d.lattice 1 →+ ZMod D.p)
  set σ := Nat.card (Set (Residue D d.lattice 1 × ZMod D.p))
  set k := ⌈2 * Dstar / c₂⌉₊ + 1
  have : FiniteDimensional D.F (K1 d) := (K1_spec d).2.1
  obtain ⟨deg, hdegdef⟩ : ∃ r : ℝ, r = (Module.finrank D.F (K1 d) : ℝ) := ⟨_, rfl⟩
  have hdeg : 0 < deg := by
    rw [hdegdef]
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank D.F (K1 d))
  have hq : 1 ≤ q := Fintype.card_pos
  have hμ : 1 ≤ μ := Fintype.card_pos
  have hmemK : K1 d ∈ lowFields D :=
    List.mem_map.2 ⟨d, Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩
  refine ⟨((μ ^ (2 * σ) : ℕ) : ℝ) + 1, ?_⟩
  filter_upwards [tendsto_logLog.eventually
      (B0198.Moment.eventually_caseB_le q μ σ k hq hμ (0.1 / (8 * deg))
        (div_pos (by norm_num) (by linarith))),
    tendsto_logLog.eventually (eventually_ge_atTop (max 1 (2 * Dstar / 0.35)))]
    with H hB hb P γ hγ hlow zS
  obtain ⟨hreg, hsr⟩ := hlow
  set b := Real.log (Real.log H) with hbdef
  have hb1 : 1 ≤ b := le_of_max_le_left hb
  have hb0 : 0 ≤ b := by linarith
  have hbD : 2 * Dstar ≤ 0.35 * b := by
    have h := le_of_max_le_right hb
    rw [div_le_iff₀ (by norm_num)] at h
    linarith
  set Pl := ∏ i : LargePosition H P, (kernelCard d i.1.1 : ℝ)
  have hPl : 0 < Pl := Finset.prod_pos fun i _ => by exact_mod_cast kernelCard_pos d i.1.1
  have hPl_eq : ∏ p ∈ Finset.univ.filter
      (fun p : P => IsLargePrime H p.1), (kernelCard d p.1 : ℝ) = Pl :=
    Finset.prod_subtype (p := fun p : P => IsLargePrime H p.1)
      _ (fun p => by simp) (fun p => (kernelCard d p.1 : ℝ))
  set ns := ((Finset.univ : Finset P).filter
    fun p => ¬ IsLargePrime H p.1).card
  have hns : (ns : ℝ) ≤ b ^ (1/10 : ℝ) := by
    have h : (({q | q ∈ (↑P : Set (PrimeIdeal D.F)) ∧
        primeNorm q ≤ Real.exp (b ^ 8)} : Set (PrimeIdeal D.F)).ncard : ℝ) ≤
        b ^ (1/10 : ℝ) := hreg.2.1
    refine le_trans (le_of_eq ?_) h
    rw [show ns = ((Finset.univ : Finset P).filter
      fun p => ¬ IsLargePrime H p.1).card from rfl,
      B0198.Moment.card_filter_subtype_eq_ncard P
        (fun x => ¬ IsLargePrime H x)]
    congr 2
    ext x
    constructor
    · rintro ⟨hx, hl⟩
      exact ⟨hx, le_of_not_gt hl⟩
    · rintro ⟨hx, hn⟩
      exact ⟨hx, fun hl => absurd hl (not_lt.2 hn)⟩
  have hprodall : ∏ p : P, (kernelCard d p.1 : ℝ) ≤ Pl * (q : ℝ) ^ ns := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun p : P => IsLargePrime H p.1), hPl_eq]
    refine mul_le_mul_of_nonneg_left ?_ hPl.le
    calc _ ≤ ∏ p ∈ (Finset.univ : Finset P).filter
          (fun p => ¬ IsLargePrime H p.1), (q : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
            fun p _ => by exact_mod_cast kernelCard_le d p.1
      _ = (q : ℝ) ^ ns := Finset.prod_const _
  have hsplitcount : ∀ I ∈ lowIntervals, ((I b).2 - (I b).1) / (8 * deg) ≤
      (((Finset.univ : Finset P).filter fun p =>
        IsLargePrime H p.1 ∧ (I b).1 ≤ logLevel H p.1 ∧
          logLevel H p.1 < (I b).2 ∧ IsSplitIn (K1 d) p.1).card : ℝ) := by
    intro I hI
    have hr := hreg.2.2.2.2.2 (K1 d) hmemK I hI
    rw [B0198.Moment.card_filter_subtype_eq_ncard P (fun x =>
      IsLargePrime H x ∧ (I b).1 ≤ logLevel H x ∧ logLevel H x < (I b).2 ∧
        IsSplitIn (K1 d) x)]
    have e : {x | x ∈ P ∧ (IsLargePrime H x ∧ (I b).1 ≤ logLevel H x ∧
        logLevel H x < (I b).2 ∧ IsSplitIn (K1 d) x)} =
        {x | (x ∈ (↑P : Set (PrimeIdeal D.F)) ∧ IsLargePrime H x) ∧ (I b).1 ≤ logLevel H x ∧
          logLevel H x < (I b).2 ∧ IsSplitIn (K1 d) x} := by
      ext x
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
    rw [e, hdegdef]
    exact hr
  have hwin : ∀ t : ℝ, (({p ∈ (↑P : Set (PrimeIdeal D.F)) | t ≤ logLevel H p ∧
      logLevel H p ≤ t + c₂}).ncard : ℝ) ≤ b ^ (1/5 : ℝ) := hreg.2.2.1
  set W := ⌊(k : ℝ) * b ^ (1/5 : ℝ)⌋₊
  have hWle : (W : ℝ) ≤ k * b ^ (1/5 : ℝ) :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hb0 _))
  have hW : ∀ i : LargePosition H P,
      {j : LargePosition H P | ¬ IsFarP H Dstar i.1.1 j.1.1}.ncard ≤ W := by
    intro i
    apply Nat.le_floor
    have h1 := B0198.Moment.ncard_near_le (↑P : Set (PrimeIdeal D.F))
      P.finite_toSet (logLevel H) c₂ Dstar (b ^ (1/5 : ℝ)) hc₂ hwin
      (logLevel H i.1.1)
    refine le_trans ?_ h1
    have h2 : {j : LargePosition H P | ¬ IsFarP H Dstar i.1.1 j.1.1}.ncard ≤
        {p ∈ (↑P : Set (PrimeIdeal D.F)) |
          |logLevel H i.1.1 - logLevel H p| < Dstar}.ncard :=
      Set.ncard_le_ncard_of_injOn (fun j => j.1.1)
        (fun j hj => ⟨j.1.2, not_le.1 hj⟩)
        (fun j _ j' _ e => Subtype.ext (Subtype.ext e))
        (P.finite_toSet.subset fun p hp => hp.1)
    exact_mod_cast h2
  let span : Set (LargePosition H P) → (P → Residue D d.lattice 1) → Prop :=
    fun J s => AddSubgroup.closure {x | ∃ i ∈ J, ∃ σ : Gal(D.L/D.F),
      x = extendedAction d σ (s i.1, 1)} = ⊤
  have hfullspan : ∀ s ∈ fullLabels d H P γ zS, span Set.univ s := by
    rintro s ⟨-, hs⟩
    show _ = ⊤
    rw [← hs]
    congr 1
    ext x
    constructor
    · rintro ⟨i, -, g, rfl⟩
      exact ⟨i.1, i.2, g, rfl⟩
    · rintro ⟨p, hp, g, rfl⟩
      exact ⟨⟨p, hp⟩, Set.mem_univ _, g, rfl⟩
  let J₁ : Set (LargePosition H P) :=
    {i | 0.15 * b ≤ logLevel H i.1.1 ∧ logLevel H i.1.1 < 0.25 * b}
  let J₂ : Set (LargePosition H P) :=
    {i | 0.6 * b ≤ logLevel H i.1.1 ∧ logLevel H i.1.1 < 0.7 * b}
  have hfar : ∀ j : LargePosition H P, (∀ i ∈ J₁, IsFarP H Dstar i.1.1 j.1.1) ∨
      ∀ i ∈ J₂, IsFarP H Dstar i.1.1 j.1.1 := by
    intro j
    by_cases h : ∀ i ∈ J₁, IsFarP H Dstar i.1.1 j.1.1
    · exact Or.inl h
    · right
      intro i₂ hi₂
      obtain ⟨i₁, hi₁, hn₁⟩ : ∃ i ∈ J₁, ¬ IsFarP H Dstar i.1.1 j.1.1 :=
        Classical.byContradiction fun h' =>
          h fun i hi => Classical.byContradiction fun h'' => h' ⟨i, hi, h''⟩
      by_contra hn₂
      have a1 := abs_lt.1 (not_le.1 hn₁)
      have a2 := abs_lt.1 (not_le.1 hn₂)
      have b1 := hi₁.2
      have b2 := hi₂.1
      linarith
  let _ := extendedMulAction d
  have hcaseA : ∀ s : P → Residue D d.lattice 1, span J₁ s → span J₂ s →
      ((dualTuples d H P).filter fun l => l ∈ matchingSet d H P γ Dstar s).card ≤
        μ ^ (2 * σ) := by
    intro s h₁ h₂
    obtain ⟨S, hSJ, hScard, hS⟩ := B0198.Moment.exists_small_spanning_subset
      (fun i : LargePosition H P => ((s i.1, 1) : Residue D d.lattice 1 × ZMod D.p)) J₁ h₁
    obtain ⟨T, hTJ, hTcard, hT⟩ := B0198.Moment.exists_small_spanning_subset
      (fun i : LargePosition H P => ((s i.1, 1) : Residue D d.lattice 1 × ZMod D.p)) J₂ h₂
    have h := (matchingOdd_applied hmo d (Dstar := Dstar) hγ s S hS).1 T hT
      fun j => (hfar j).imp (fun h i hi => h i (hSJ hi)) (fun h i hi => h i (hTJ hi))
    exact h.trans (Nat.pow_le_pow_right hμ (by omega))
  have hcaseB1 : ∀ s : P → Residue D d.lattice 1, span Set.univ s →
      ((dualTuples d H P).filter fun l => l ∈ matchingSet d H P γ Dstar s).card ≤
        μ ^ (σ * (W + 1)) := by
    intro s hs
    obtain ⟨S, -, hScard, hS⟩ := B0198.Moment.exists_small_spanning_subset
      (fun i : LargePosition H P => ((s i.1, 1) : Residue D d.lattice 1 × ZMod D.p))
      Set.univ hs
    let N := (Finset.univ : Finset (LargePosition H P)).filter
      fun j => ∃ i ∈ S, ¬ IsFarP H Dstar i.1.1 j.1.1
    have hN : ∀ j : LargePosition H P, j ∉ N → ∀ i ∈ S, IsFarP H Dstar i.1.1 j.1.1 := by
      intro j hj i hi
      by_contra hn
      exact hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, i, hi, hn⟩)
    have hNcard : N.card ≤ S.card * W := by
      have hsub : N ⊆ S.biUnion fun i => (Finset.univ : Finset (LargePosition H P)).filter
          fun j => ¬ IsFarP H Dstar i.1.1 j.1.1 := by
        intro j hj
        obtain ⟨i, hi, hn⟩ := (Finset.mem_filter.1 hj).2
        exact Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_filter.2 ⟨Finset.mem_univ _, hn⟩⟩
      refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
      refine (Finset.sum_le_card_nsmul _ _ _ (fun i _ => ?_)).trans (by rw [smul_eq_mul])
      have h := hW i
      rw [← Set.ncard_coe_finset, Finset.coe_filter]
      simpa only [Finset.mem_univ, true_and] using h
    have h := (matchingOdd_applied hmo d (Dstar := Dstar) hγ s S hS).2 N hN
    refine h.trans (Nat.pow_le_pow_right hμ ?_)
    have : S.card * W ≤ σ * W := Nat.mul_le_mul_right _ hScard
    calc S.card + N.card ≤ σ + σ * W := Nat.add_le_add hScard (hNcard.trans this)
      _ = σ * (W + 1) := by ring
  obtain ⟨K, hK⟩ : ∃ r : ℝ, r = ((μ ^ (2 * σ) : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨K₁, hK₁def⟩ : ∃ r : ℝ, r = ((μ ^ (σ * (W + 1)) : ℕ) : ℝ) := ⟨_, rfl⟩
  set F := (Set.toFinite (fullLabels d H P γ zS)).toFinset
  have hK0 : 0 ≤ K := by rw [hK]; exact Nat.cast_nonneg _
  have hK10 : 0 ≤ K₁ := by rw [hK₁def]; exact Nat.cast_nonneg _
  have hper : ∀ s ∈ F, (((dualTuples d H P).filter fun l =>
      l ∈ matchingSet d H P γ Dstar s).card : ℝ) ≤
        K + (if span J₁ s then 0 else K₁) + (if span J₂ s then 0 else K₁) := by
    intro s hsF
    have hs := (Set.Finite.mem_toFinset _).1 hsF
    have hK1 : (((dualTuples d H P).filter fun l =>
        l ∈ matchingSet d H P γ Dstar s).card : ℝ) ≤ K₁ := by
      rw [hK₁def]
      exact_mod_cast hcaseB1 s (hfullspan s hs)
    by_cases h1 : span J₁ s
    · by_cases h2 : span J₂ s
      · rw [ite_eq_left h1, ite_eq_left h2, add_zero, add_zero, hK]
        exact_mod_cast hcaseA s h1 h2
      · rw [ite_eq_left h1, ite_eq_right h2, add_zero]
        linarith
    · rw [ite_eq_right h1]
      split_ifs <;> linarith
  have hite : ∀ J : Set (LargePosition H P), ∑ s ∈ F, (if span J s then (0 : ℝ) else K₁) =
      ((F.filter fun s => ¬ span J s).card : ℝ) * K₁ := by
    intro J
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
  have hFcard : (F.card : ℝ) ≤ Pl := by
    have h1 : (fullLabels d H P γ zS).ncard ≤ (smallLabels d H P γ zS).ncard :=
      Set.ncard_le_ncard (fun s hs => hs.1) (Set.toFinite _)
    rw [Set.ncard_eq_toFinset_card (fullLabels d H P γ zS) (Set.toFinite _)] at h1
    calc (F.card : ℝ) ≤ (smallLabels d H P γ zS).ncard := by exact_mod_cast h1
      _ ≤ _ := card_smallLabels_le hsec hγ hsr zS
      _ = Pl := hPl_eq
  have hcaseB : ∀ (lo hi : ℝ), (fun b : ℝ => (lo * b, hi * b)) ∈ lowIntervals →
      0.1 / (8 * deg) * b ≤ (hi * b - lo * b) / (8 * deg) →
      ((F.filter fun s => ¬ span {i | lo * b ≤ logLevel H i.1.1 ∧
        logLevel H i.1.1 < hi * b} s).card : ℝ) * K₁ ≤ Pl / 2 := by
    intro lo hi hI hδ
    let S := (Finset.univ : Finset P).filter fun p =>
      IsLargePrime H p.1 ∧ lo * b ≤ logLevel H p.1 ∧
        logLevel H p.1 < hi * b ∧ IsSplitIn (K1 d) p.1
    have hS : ∀ p ∈ S, IsSplitIn (K1 d) p.1 := fun p hp =>
      (Finset.mem_filter.1 hp).2.2.2.2
    have hScard : 0.1 / (8 * deg) * b ≤ (S.card : ℝ) :=
      hδ.trans (hsplitcount _ hI)
    have hsub : (↑(F.filter fun s => ¬ span {i | lo * b ≤ logLevel H i.1.1 ∧
        logLevel H i.1.1 < hi * b} s) : Set _) ⊆
        {s | s ∈ smallLabels d H P γ zS ∧ ∃ v, ∀ p ∈ S, s p ≠ v} := by
      intro s hs
      rw [Finset.coe_filter] at hs
      obtain ⟨hsF, hns'⟩ := hs
      have hs' := (Set.Finite.mem_toFinset _).1 hsF
      refine ⟨hs'.1, Classical.byContradiction fun hall => hns' ?_⟩
      refine closure_eq_top_of_all_labels d (fun i : LargePosition H P => s i.1) _
        fun v => ?_
      obtain ⟨p, hp, hpv⟩ : ∃ p ∈ S, s p = v := Classical.byContradiction fun h =>
        hall ⟨v, fun p hp e => h ⟨p, hp, e⟩⟩
      have hp' := (Finset.mem_filter.1 hp).2
      exact ⟨⟨p, hp'.1⟩, ⟨hp'.2.1, hp'.2.2.1⟩, hpv⟩
    have hcount : ((F.filter fun s => ¬ span {i | lo * b ≤ logLevel H i.1.1 ∧
        logLevel H i.1.1 < hi * b} s).card : ℝ) ≤
        ({s | s ∈ smallLabels d H P γ zS ∧ ∃ v, ∀ p ∈ S, s p ≠ v}.ncard : ℝ) := by
      have h := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_coe_finset] at h
      exact_mod_cast h
    have hc2 := card_missing_smallLabels_le d H P γ zS S hS
    have hBX := hB ns W S.card hns hWle hScard
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
    have hpow0 : (0 : ℝ) ≤ (1 - 1 / (q : ℝ)) ^ S.card := by
      apply pow_nonneg
      rw [sub_nonneg, div_le_one (by exact_mod_cast hq)]
      exact_mod_cast hq
    have hK₁ : K₁ = (μ : ℝ) ^ (σ * (W + 1)) := by rw [hK₁def, Nat.cast_pow]
    calc ((F.filter fun s => ¬ span {i | lo * b ≤ logLevel H i.1.1 ∧
          logLevel H i.1.1 < hi * b} s).card : ℝ) * K₁
        ≤ ((q : ℝ) * (∏ p : P, (kernelCard d p.1 : ℝ)) *
            (1 - 1 / (q : ℝ)) ^ S.card) * K₁ :=
          mul_le_mul_of_nonneg_right (hcount.trans hc2) hK10
      _ ≤ ((q : ℝ) * (Pl * (q : ℝ) ^ ns) * (1 - 1 / (q : ℝ)) ^ S.card) * K₁ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hprodall hq0) hpow0) hK10
      _ = Pl * ((μ : ℝ) ^ (σ * (W + 1)) * ((q : ℝ) ^ (ns + 1) * (1 - 1 / q) ^ S.card)) := by
          rw [hK₁]
          ring
      _ ≤ Pl * (1 / 2) := by
          apply mul_le_mul_of_nonneg_left _ hPl.le
          linarith
      _ = Pl / 2 := by ring
  have hI₁ : (fun b : ℝ => (0.15 * b, 0.25 * b)) ∈ lowIntervals := by simp [lowIntervals]
  have hI₂ : (fun b : ℝ => (0.6 * b, 0.7 * b)) ∈ lowIntervals := by simp [lowIntervals]
  have hd₁ : 0.1 / (8 * deg) * b ≤ (0.25 * b - 0.15 * b) / (8 * deg) := by
    rw [show (0.25 : ℝ) * b - 0.15 * b = 0.1 * b by ring, div_mul_eq_mul_div]
  have hd₂ : 0.1 / (8 * deg) * b ≤ (0.7 * b - 0.6 * b) / (8 * deg) := by
    rw [show (0.7 : ℝ) * b - 0.6 * b = 0.1 * b by ring, div_mul_eq_mul_div]
  have hB₁ : ((F.filter fun s => ¬ span J₁ s).card : ℝ) * K₁ ≤ Pl / 2 :=
    hcaseB 0.15 0.25 hI₁ hd₁
  have hB₂ : ((F.filter fun s => ¬ span J₂ s).card : ℝ) * K₁ ≤ Pl / 2 :=
    hcaseB 0.6 0.7 hI₂ hd₂
  have hsum : ∑ s ∈ F, (((dualTuples d H P).filter fun l =>
      l ∈ matchingSet d H P γ Dstar s).card : ℝ) ≤ (K + 1) * Pl := by
    calc _ ≤ ∑ s ∈ F, (K + (if span J₁ s then 0 else K₁) + (if span J₂ s then 0 else K₁)) :=
          Finset.sum_le_sum hper
      _ = (F.card : ℝ) * K + ((F.filter fun s => ¬ span J₁ s).card : ℝ) * K₁ +
          ((F.filter fun s => ¬ span J₂ s).card : ℝ) * K₁ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            hite, hite]
      _ ≤ Pl * K + Pl / 2 + Pl / 2 := by
          have := mul_le_mul_of_nonneg_right hFcard hK0
          linarith
      _ = (K + 1) * Pl := by ring
  rw [← hK]
  exact hsum

end B0199.Moment.Main
