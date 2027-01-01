module

public import B0198.RamifiedCharacters.Core.CaseCounts
public import B0198.RamifiedCharacters.Core.WindowCounts
public import B0198.RamifiedCharacters.Core.ReferenceFields
public import B0198.RamifiedCharacters.Core.SupportRegularity

public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField B0198.RamifiedCharacters Filter

variable {D : Datum}

theorem card_filter_subtype_eq_ncard {α : Type} (s : Finset α) (Q : α → Prop)
    [DecidablePred Q] :
    ((Finset.univ : Finset s).filter fun p => Q p.1).card = {x | x ∈ s ∧ Q x}.ncard := by
  rw [← Finset.card_map (Function.Embedding.subtype _), ← Set.ncard_coe_finset]
  congr 1
  ext x
  simp [and_comm]

theorem annihilatorCard_le (d : LowDatum D) (p : PrimeIdeal D.F) :
    annihilatorCard d p ≤ Fintype.card (Residue D d.lattice 1) := by
  rw [annihilatorCard_eq_ker, ← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective _ Subtype.coe_injective

open scoped Classical in
theorem card_missing_smallLabels_le {d : LowDatum D} (hd : HasReferencePair d) (X : ℕ)
    (a : SquareClass D.F) (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2)
    (J : Finset (oddSupportFinset D a)) (hJ : ∀ p ∈ J, IsSplitIn (referenceField d) p.1) :
    ({m | m ∈ smallLabels d X a zS ∧ ∃ v, ∀ p ∈ J, (m p).1 ≠ v}.ncard : ℝ) ≤
      Fintype.card (Residue D d.lattice 1) *
        (∏ p : oddSupportFinset D a, (annihilatorCard d p.1 : ℝ)) *
        (1 - 1 / (Fintype.card (Residue D d.lattice 1) : ℝ)) ^ J.card := by
  set q := Fintype.card (Residue D d.lattice 1)
  let Sol : oddSupportFinset D a → Finset (Residue D d.lattice 1) := fun p =>
    Finset.univ.filter fun s =>
      d.column (selPhi D.L p.1) = residueAction D d.lattice 1 (selPhi D.L p.1) s - s
  let T : Set (oddSupportFinset D a → Residue D d.lattice 1) :=
    {s | (∀ p, s p ∈ Sol p) ∧ ∃ v, ∀ p ∈ J, s p ≠ v}
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (Fintype.card_pos : 0 < q)
  have hq : (0 : ℝ) < q := by linarith
  have h1 : ({m | m ∈ smallLabels d X a zS ∧ ∃ v, ∀ p ∈ J, (m p).1 ≠ v}.ncard : ℝ) ≤
      (T.ncard : ℝ) := by
    have h : {m | m ∈ smallLabels d X a zS ∧ ∃ v, ∀ p ∈ J, (m p).1 ≠ v}.ncard ≤ T.ncard := by
      refine Set.ncard_le_ncard_of_injOn (fun m p => (m p).1) ?_ ?_ (Set.toFinite T)
      · rintro m ⟨hm, v, hv⟩
        exact ⟨fun p => Finset.mem_filter.2 ⟨Finset.mem_univ _, hm.2.1 p⟩, v, hv⟩
      · rintro m ⟨hm, -⟩ m' ⟨hm', -⟩ e
        funext p
        exact Prod.ext (congrFun e p) ((hm.1 p).trans (hm'.1 p).symm)
    exact_mod_cast h
  have h2 := card_missing_labels_le Sol J
  have h3 : ∏ p ∈ Finset.univ.filter (· ∉ J), ((Sol p).card : ℝ) ≤
      ∏ p ∈ Finset.univ.filter (· ∉ J), (annihilatorCard d p.1 : ℝ) :=
    Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
      fun p _ => by exact_mod_cast card_first_solutions_le d p.1 _
  have e1 : ∏ p : oddSupportFinset D a, (annihilatorCard d p.1 : ℝ) =
      (q : ℝ) ^ J.card * ∏ p ∈ Finset.univ.filter (· ∉ J), (annihilatorCard d p.1 : ℝ) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ J)]
    congr 1
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.prod_congr rfl fun p hp => by rw [annihilatorCard_of_split hd (hJ p hp)],
      Finset.prod_const]
  have e2 : ((q : ℝ) - 1) ^ J.card = (q : ℝ) ^ J.card * (1 - 1 / q) ^ J.card := by
    rw [← mul_pow, mul_sub, mul_one, mul_one_div_cancel hq.ne']
  have hqpow : 0 ≤ ((q : ℝ) - 1) ^ J.card := pow_nonneg (by linarith) _
  calc _ ≤ (T.ncard : ℝ) := h1
    _ ≤ _ := h2
    _ ≤ (q : ℝ) * ((∏ p ∈ Finset.univ.filter (· ∉ J), (annihilatorCard d p.1 : ℝ)) *
          ((q : ℝ) - 1) ^ J.card) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hqpow) hq.le
    _ = _ := by
        rw [e1, e2]
        ring

open scoped Classical in
theorem card_labelSet_le_offMatching (hsec : Local.SectionFamilies) {d : LowDatum D}
    (hd : HasReferencePair d) {c₁ c₂ : ℝ} (hc₂ : 0 < c₂) (Dstar : ℝ) :
    ∃ C : ℝ, ∀ᶠ X : ℕ in atTop, ∀ a : SquareClass D.F, ∀ ξ : LocalClasses (enlargedSet D),
      RegularSupport (enlargedSet D) (referenceFields' D) lowIntervals c₁ c₂ X ξ
        (oddSupport (enlargedSet D) a) →
      SmallRank' D X a → ∀ zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2,
        ((labelSet d X a zS).ncard : ℝ) ≤
          C + offMatching d X a Dstar zS /
            ∏ i : LargePosition D X a, (annihilatorCard d i.1.1 : ℝ) := by
  set q := Fintype.card (Residue D d.lattice 1)
  set μ := Nat.card (Residue D d.lattice 1 × ZMod 2 →+ ZMod 2)
  set σ := Nat.card (Set (Residue D d.lattice 1 × ZMod 2))
  set k := ⌈2 * Dstar / c₂⌉₊ + 1
  have : FiniteDimensional D.F (referenceField d) := finiteDimensional_referenceField d hd
  obtain ⟨deg, hdegdef⟩ : ∃ r : ℝ, r = (Module.finrank D.F (referenceField d) : ℝ) := ⟨_, rfl⟩
  have hdeg : 0 < deg := by
    rw [hdegdef]
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank D.F (referenceField d))
  have hq : 1 ≤ q := Fintype.card_pos
  have hμ : 1 ≤ μ := card_addMonoidHom_pos
  have hmemK : referenceField d ∈ referenceFields' D := by
    simp only [referenceFields', List.mem_map]
    exact ⟨d, Finset.mem_toList.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hd⟩), rfl⟩
  refine ⟨((μ ^ (2 * σ) : ℕ) : ℝ) + 1, ?_⟩
  filter_upwards [tendsto_bOf.eventually
      (eventually_caseB_le q μ σ k hq hμ (0.1 / (8 * deg)) (div_pos (by norm_num) (by linarith))),
    tendsto_bOf.eventually (eventually_ge_atTop (max 1 (2 * Dstar / 0.35)))]
    with X hB hb a _ ha hsr zS
  have hb1 : 1 ≤ bOf X := le_of_max_le_left hb
  have hbD : 2 * Dstar ≤ 0.35 * bOf X := by
    have h := le_of_max_le_right hb
    rw [div_le_iff₀ (by norm_num)] at h
    linarith
  set Pl := ∏ i : LargePosition D X a, (annihilatorCard d i.1.1 : ℝ)
  have hPl : 0 < Pl := Finset.prod_pos fun i _ => by exact_mod_cast annihilatorCard_pos d i.1.1
  have hPl_eq : ∏ p ∈ Finset.univ.filter
      (fun p : oddSupportFinset D a => p.1 ∈ largePrimes D X a), (annihilatorCard d p.1 : ℝ) =
      Pl := Finset.prod_subtype (p := fun p : oddSupportFinset D a => p.1 ∈ largePrimes D X a)
        _ (fun p => by simp) (fun p => (annihilatorCard d p.1 : ℝ))
  set ns := ((Finset.univ : Finset (oddSupportFinset D a)).filter
    fun p => p.1 ∉ largePrimes D X a).card
  have hns : (ns : ℝ) ≤ bOf X ^ (1/10 : ℝ) := by
    have h : (({p | (p ∉ enlargedSet D ∧ ¬ Even (ord p (Quotient.out a))) ∧
        primeNorm p ≤ Real.exp (bOf X ^ 8)} : Set (PrimeIdeal D.F)).ncard : ℝ) ≤
        bOf X ^ (1/10 : ℝ) := ha.2.1
    refine le_trans (le_of_eq ?_) h
    rw [show ns = ((Finset.univ : Finset (oddSupportFinset D a)).filter
      fun p => p.1 ∉ largePrimes D X a).card from rfl,
      card_filter_subtype_eq_ncard (oddSupportFinset D a) (fun x => x ∉ largePrimes D X a)]
    congr 2
    ext p
    constructor
    · rintro ⟨hp, hl⟩
      have hp' := mem_oddSupportFinset.1 hp
      exact ⟨hp', le_of_not_gt fun h => hl ⟨hp', h⟩⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨mem_oddSupportFinset.2 ⟨h1, h2⟩, fun hl => absurd hl.2 (not_lt.2 h3)⟩
  have hprodall : ∏ p : oddSupportFinset D a, (annihilatorCard d p.1 : ℝ) ≤
      Pl * (q : ℝ) ^ ns := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun p : oddSupportFinset D a => p.1 ∈ largePrimes D X a), hPl_eq]
    refine mul_le_mul_of_nonneg_left ?_ hPl.le
    calc _ ≤ ∏ p ∈ (Finset.univ : Finset (oddSupportFinset D a)).filter
          (fun p => p.1 ∉ largePrimes D X a), (q : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
            fun p _ => by exact_mod_cast annihilatorCard_le d p.1
      _ = (q : ℝ) ^ ns := Finset.prod_const _
  have hsplitcount : ∀ I ∈ lowIntervals, ((I (bOf X)).2 - (I (bOf X)).1) / (8 * deg) ≤
      (((Finset.univ : Finset (oddSupportFinset D a)).filter fun p =>
        p.1 ∈ largePrimes D X a ∧ (I (bOf X)).1 ≤ cellLogLog X p.1 ∧
          cellLogLog X p.1 ≤ (I (bOf X)).2 ∧ IsSplitIn (referenceField d) p.1).card : ℝ) := by
    intro I hI
    have hreg := ha.2.2.2.2.2 (referenceField d) hmemK I hI
    rw [card_filter_subtype_eq_ncard (oddSupportFinset D a) (fun x => x ∈ largePrimes D X a ∧
      (I (bOf X)).1 ≤ cellLogLog X x ∧ cellLogLog X x ≤ (I (bOf X)).2 ∧
        IsSplitIn (referenceField d) x)]
    have e : {x | x ∈ oddSupportFinset D a ∧ (x ∈ largePrimes D X a ∧
        (I (bOf X)).1 ≤ cellLogLog X x ∧ cellLogLog X x ≤ (I (bOf X)).2 ∧
          IsSplitIn (referenceField d) x)} =
        {p ∈ largePrimes D X a | (I (bOf X)).1 ≤ cellLogLog X p ∧
          cellLogLog X p ≤ (I (bOf X)).2 ∧ IsSplitIn (referenceField d) p} := by
      ext x
      exact ⟨fun h => h.2, fun h => ⟨mem_oddSupportFinset.2 h.1.1, h⟩⟩
    rw [e]
    rw [hdegdef]
    exact hreg
  have hwin : ∀ t : ℝ, (({p ∈ oddSupport (enlargedSet D) a | t ≤ cellLogLog X p ∧
      cellLogLog X p ≤ t + c₂}).ncard : ℝ) ≤ bOf X ^ (1/5 : ℝ) := ha.2.2.1
  set W := ⌊(k : ℝ) * bOf X ^ (1/5 : ℝ)⌋₊
  have hWle : (W : ℝ) ≤ k * bOf X ^ (1/5 : ℝ) := Nat.floor_le (by positivity)
  have hW : ∀ i ∈ (Set.univ : Set (LargePosition D X a)),
      {j : LargePosition D X a | ¬ IsFar X Dstar i.1.1 j.1.1}.ncard ≤ W := by
    intro i _
    apply Nat.le_floor
    have h1 := ncard_near_le (oddSupport (enlargedSet D) a) (oddSupport_finite _ a)
      (cellLogLog X) c₂ Dstar (bOf X ^ (1/5 : ℝ)) hc₂ hwin (cellLogLog X i.1.1)
    refine le_trans ?_ h1
    have h2 : {j : LargePosition D X a | ¬ IsFar X Dstar i.1.1 j.1.1}.ncard ≤
        {p ∈ oddSupport (enlargedSet D) a | |cellLogLog X i.1.1 - cellLogLog X p| < Dstar}.ncard :=
      Set.ncard_le_ncard_of_injOn (fun j => j.1.1)
        (fun j hj => ⟨mem_oddSupportFinset.1 j.1.2, not_le.1 hj⟩)
        (fun j _ j' _ e => Subtype.ext (Subtype.ext e))
        ((oddSupport_finite _ a).subset fun p hp => hp.1)
    exact_mod_cast h2
  have hfullspan : ∀ m ∈ fullLabels d X a zS,
      AddSubgroup.closure {x | ∃ i ∈ (Set.univ : Set (LargePosition D X a)),
        ∃ σ : Gal(D.L/D.F), x = extendedAction d σ (m i.1)} = ⊤ := by
    rintro m ⟨-, hm⟩
    rw [← hm]
    congr 1
    ext x
    constructor
    · rintro ⟨i, -, g, rfl⟩
      exact ⟨i.1, i.2, g, rfl⟩
    · rintro ⟨p, hp, g, rfl⟩
      exact ⟨⟨p, hp⟩, Set.mem_univ _, g, rfl⟩
  let J₁ : Set (LargePosition D X a) :=
    {i | 0.15 * bOf X ≤ cellLogLog X i.1.1 ∧ cellLogLog X i.1.1 ≤ 0.25 * bOf X}
  let J₂ : Set (LargePosition D X a) :=
    {i | 0.6 * bOf X ≤ cellLogLog X i.1.1 ∧ cellLogLog X i.1.1 ≤ 0.7 * bOf X}
  have hfar : ∀ j : LargePosition D X a, (∀ i ∈ J₁, IsFar X Dstar i.1.1 j.1.1) ∨
      ∀ i ∈ J₂, IsFar X Dstar i.1.1 j.1.1 := by
    intro j
    by_cases h : ∀ i ∈ J₁, IsFar X Dstar i.1.1 j.1.1
    · exact Or.inl h
    · right
      intro i₂ hi₂
      obtain ⟨i₁, hi₁, hn₁⟩ : ∃ i ∈ J₁, ¬ IsFar X Dstar i.1.1 j.1.1 :=
        Classical.byContradiction fun h' =>
          h fun i hi => Classical.byContradiction fun h'' => h' ⟨i, hi, h''⟩
      by_contra hn₂
      have a1 := abs_lt.1 (not_le.1 hn₁)
      have a2 := abs_lt.1 (not_le.1 hn₂)
      have b1 := hi₁.2
      have b2 := hi₂.1
      linarith
  let span : Set (LargePosition D X a) →
      (oddSupportFinset D a → Residue D d.lattice 1 × ZMod 2) → Prop := fun J m =>
    AddSubgroup.closure {x | ∃ i ∈ J, ∃ σ : Gal(D.L/D.F), x = extendedAction d σ (m i.1)} = ⊤
  obtain ⟨K, hK⟩ : ∃ r : ℝ, r = ((μ ^ (2 * σ) : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨K₁, hK₁def⟩ : ∃ r : ℝ, r = ((μ ^ (σ * (W + 1)) : ℕ) : ℝ) := ⟨_, rfl⟩
  set F := (Set.toFinite (fullLabels d X a zS)).toFinset
  have hK0 : 0 ≤ K := by rw [hK]; exact Nat.cast_nonneg _
  have hK10 : 0 ≤ K₁ := by rw [hK₁def]; exact Nat.cast_nonneg _
  have hper : ∀ m ∈ F, (((dualTuples d X a).filter fun l =>
      l ∈ matchingSet d X a Dstar m).card : ℝ) ≤
        K + (if span J₁ m then 0 else K₁) + (if span J₂ m then 0 else K₁) := by
    intro m hmF
    have hm := (Set.Finite.mem_toFinset _).1 hmF
    have hK1 : (((dualTuples d X a).filter fun l =>
        l ∈ matchingSet d X a Dstar m).card : ℝ) ≤ K₁ := by
      rw [hK₁def]
      exact_mod_cast card_matching_le_one_interval d X a Dstar m Set.univ (hfullspan m hm) W hW
    by_cases h1 : span J₁ m
    · by_cases h2 : span J₂ m
      · rw [ite_eq_left h1, ite_eq_left h2, add_zero, add_zero]
        rw [hK]
        exact_mod_cast card_matching_le_two_intervals d X a Dstar m J₁ J₂ h1 h2 hfar
      · rw [ite_eq_left h1, ite_eq_right h2, add_zero]
        linarith
    · rw [ite_eq_right h1]
      split_ifs <;> linarith
  have hite : ∀ J : Set (LargePosition D X a), ∑ m ∈ F, (if span J m then (0 : ℝ) else K₁) =
      ((F.filter fun m => ¬ span J m).card : ℝ) * K₁ := by
    intro J
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
  have hFcard : (F.card : ℝ) ≤ Pl := by
    have h1 : (fullLabels d X a zS).ncard ≤ (smallLabels d X a zS).ncard :=
      Set.ncard_le_ncard (fun m hm => hm.1) (Set.toFinite _)
    rw [Set.ncard_eq_toFinset_card (fullLabels d X a zS) (Set.toFinite _)] at h1
    calc (F.card : ℝ) ≤ (smallLabels d X a zS).ncard := by exact_mod_cast h1
      _ ≤ _ := card_smallLabels_le hsec hd hsr zS
      _ = Pl := hPl_eq
  have hcaseB : ∀ (lo hi : ℝ), (fun b : ℝ => (lo * b, hi * b)) ∈ lowIntervals →
      0.1 / (8 * deg) * bOf X ≤ (hi * bOf X - lo * bOf X) / (8 * deg) →
      ((F.filter fun m => ¬ span {i | lo * bOf X ≤ cellLogLog X i.1.1 ∧
        cellLogLog X i.1.1 ≤ hi * bOf X} m).card : ℝ) * K₁ ≤ Pl / 2 := by
    intro lo hi hI hδ
    let S := (Finset.univ : Finset (oddSupportFinset D a)).filter fun p =>
      p.1 ∈ largePrimes D X a ∧ lo * bOf X ≤ cellLogLog X p.1 ∧
        cellLogLog X p.1 ≤ hi * bOf X ∧ IsSplitIn (referenceField d) p.1
    have hS : ∀ p ∈ S, IsSplitIn (referenceField d) p.1 := fun p hp =>
      (Finset.mem_filter.1 hp).2.2.2.2
    have hScard : 0.1 / (8 * deg) * bOf X ≤ (S.card : ℝ) :=
      hδ.trans (hsplitcount _ hI)
    have hsub : (↑(F.filter fun m => ¬ span {i | lo * bOf X ≤ cellLogLog X i.1.1 ∧
        cellLogLog X i.1.1 ≤ hi * bOf X} m) : Set _) ⊆
        {m | m ∈ smallLabels d X a zS ∧ ∃ v, ∀ p ∈ S, (m p).1 ≠ v} := by
      intro m hm
      rw [Finset.coe_filter] at hm
      obtain ⟨hmF, hns'⟩ := hm
      have hm' := (Set.Finite.mem_toFinset _).1 hmF
      refine ⟨hm'.1, Classical.byContradiction fun hall => hns' ?_⟩
      refine closure_eq_top_of_all_labels d (fun i : LargePosition D X a => m i.1) _
        (fun i _ => hm'.1.1 i.1) fun v => ?_
      obtain ⟨p, hp, hpv⟩ : ∃ p ∈ S, (m p).1 = v := Classical.byContradiction fun h =>
        hall ⟨v, fun p hp e => h ⟨p, hp, e⟩⟩
      have hp' := (Finset.mem_filter.1 hp).2
      exact ⟨⟨p, hp'.1⟩, ⟨hp'.2.1, hp'.2.2.1⟩, hpv⟩
    have hcount : ((F.filter fun m => ¬ span {i | lo * bOf X ≤ cellLogLog X i.1.1 ∧
        cellLogLog X i.1.1 ≤ hi * bOf X} m).card : ℝ) ≤
        ({m | m ∈ smallLabels d X a zS ∧ ∃ v, ∀ p ∈ S, (m p).1 ≠ v}.ncard : ℝ) := by
      have h := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_coe_finset] at h
      exact_mod_cast h
    have hc2 := card_missing_smallLabels_le hd X a zS S hS
    have hBX := hB ns W S.card hns hWle hScard
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
    have hpow0 : (0 : ℝ) ≤ (1 - 1 / (q : ℝ)) ^ S.card := by
      apply pow_nonneg
      rw [sub_nonneg, div_le_one (by exact_mod_cast hq)]
      exact_mod_cast hq
    have hK₁ : K₁ = (μ : ℝ) ^ (σ * (W + 1)) := by rw [hK₁def, Nat.cast_pow]
    calc ((F.filter fun m => ¬ span {i | lo * bOf X ≤ cellLogLog X i.1.1 ∧
          cellLogLog X i.1.1 ≤ hi * bOf X} m).card : ℝ) * K₁
        ≤ ((q : ℝ) * (∏ p : oddSupportFinset D a, (annihilatorCard d p.1 : ℝ)) *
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
  have hd₁ : 0.1 / (8 * deg) * bOf X ≤ (0.25 * bOf X - 0.15 * bOf X) / (8 * deg) := by
    rw [show (0.25 : ℝ) * bOf X - 0.15 * bOf X = 0.1 * bOf X by linarith]
    rw [div_mul_eq_mul_div]
  have hd₂ : 0.1 / (8 * deg) * bOf X ≤ (0.7 * bOf X - 0.6 * bOf X) / (8 * deg) := by
    rw [show (0.7 : ℝ) * bOf X - 0.6 * bOf X = 0.1 * bOf X by linarith]
    rw [div_mul_eq_mul_div]
  have hB₁ : ((F.filter fun m => ¬ span J₁ m).card : ℝ) * K₁ ≤ Pl / 2 :=
    hcaseB 0.15 0.25 hI₁ hd₁
  have hB₂ : ((F.filter fun m => ¬ span J₂ m).card : ℝ) * K₁ ≤ Pl / 2 :=
    hcaseB 0.6 0.7 hI₂ hd₂
  have hsum : ∑ m ∈ F, (((dualTuples d X a).filter fun l =>
      l ∈ matchingSet d X a Dstar m).card : ℝ) ≤ (K + 1) * Pl := by
    calc _ ≤ ∑ m ∈ F, (K + (if span J₁ m then 0 else K₁) + (if span J₂ m then 0 else K₁)) :=
          Finset.sum_le_sum hper
      _ = (F.card : ℝ) * K + ((F.filter fun m => ¬ span J₁ m).card : ℝ) * K₁ +
          ((F.filter fun m => ¬ span J₂ m).card : ℝ) * K₁ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            hite, hite]
      _ ≤ Pl * K + Pl / 2 + Pl / 2 := by
          have := mul_le_mul_of_nonneg_right hFcard hK0
          linarith
      _ = (K + 1) * Pl := by ring
  have hmain : ((labelSet d X a zS).ncard : ℝ) * Pl ≤
      ∑ m ∈ F, (((dualTuples d X a).filter fun l => l ∈ matchingSet d X a Dstar m).card : ℝ) +
        offMatching d X a Dstar zS := card_labelSet_mul_le d X a Dstar zS
  rw [← hK, ← sub_le_iff_le_add', le_div_iff₀ hPl]
  linarith

end B0198.Moment
