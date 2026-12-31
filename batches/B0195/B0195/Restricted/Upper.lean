module

public import B0195.Restricted.Lower

@[expose] public section

namespace B0195

open Finset B0135 MeasureTheory Filter MulAction
open scoped Pointwise

theorem exists_translate_cover {Γ V : Type*} [Group Γ] [MulAction Γ V] [Fintype V]
    [DecidableEq V] [DecidableEq Γ] (W₀ : Finset Γ) (h1 : (1 : Γ) ∈ W₀)
    (hinj : ∀ v : V, Set.InjOn (fun w : Γ => w • v) (W₀ : Set Γ)) :
    ∃ (C : Finset V) (g : V → Γ) (c : V → V), C.card * W₀.card ≤ Fintype.card V ∧
      (∀ v, c v ∈ C) ∧ (∀ v, g v ∈ W₀⁻¹ * W₀) ∧ (∀ v, g v • c v = v) := by
  let P : Finset (Finset V) := (univ : Finset (Finset V)).filter fun C =>
    ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Disjoint (W₀.image (· • x)) (W₀.image (· • y))
  have hP : P.Nonempty := ⟨∅, by simp [P]⟩
  obtain ⟨C, hCP, hmax⟩ := P.exists_max_image card hP
  have hCdisj := (mem_filter.1 hCP).2
  have hcard : ∀ x : V, (W₀.image (· • x)).card = W₀.card := fun x =>
    card_image_of_injOn (hinj x)
  have hbound : C.card * W₀.card ≤ Fintype.card V := by
    have h := card_biUnion (s := C) (t := fun x => W₀.image (· • x)) fun x hx y hy hxy =>
      hCdisj x hx y hy hxy
    rw [sum_congr rfl fun x _ => hcard x, sum_const, smul_eq_mul] at h
    rw [← h]
    exact card_le_univ _
  have hmeet : ∀ v : V, ∃ x ∈ C, ¬ Disjoint (W₀.image (· • v)) (W₀.image (· • x)) := by
    intro v
    by_cases hv : v ∈ C
    · refine ⟨v, hv, fun h => ?_⟩
      have hmem : v ∈ W₀.image (· • v) := mem_image.2 ⟨1, h1, one_smul _ v⟩
      exact (disjoint_left.1 h hmem) hmem
    · by_contra hall
      push Not at hall
      have hins : insert v C ∈ P := by
        refine mem_filter.2 ⟨mem_univ _, fun x hx y hy hxy => ?_⟩
        rcases mem_insert.1 hx with rfl | hx' <;> rcases mem_insert.1 hy with rfl | hy'
        · exact absurd rfl hxy
        · exact hall y hy'
        · exact (hall x hx').symm
        · exact hCdisj x hx' y hy' hxy
      have := hmax _ hins
      rw [card_insert_of_notMem hv] at this
      omega
  have hpair : ∀ v : V, ∃ x ∈ C, ∃ e ∈ W₀⁻¹ * W₀, e • x = v := by
    intro v
    obtain ⟨x, hx, hnd⟩ := hmeet v
    obtain ⟨u, hu1, hu2⟩ := not_disjoint_iff.1 hnd
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hu1
    obtain ⟨w', hw', hww'⟩ := mem_image.1 hu2
    refine ⟨x, hx, w⁻¹ * w', mul_mem_mul (inv_mem_inv hw) hw', ?_⟩
    have hww2 : w' • x = w • v := hww'
    rw [mul_smul, hww2, inv_smul_smul]
  choose c hcC g hgE hgc using hpair
  exact ⟨C, g, c, hbound, hcC, hgE, hgc⟩

theorem ncard_ne_net_le {Γ V L : Type*} [Group Γ] [MulAction Γ V] [MulAction Γ L] [Fintype V]
    [DecidableEq V] (E : Finset Γ) (g : V → Γ) (c : V → V) (hgE : ∀ v, g v ∈ E)
    (hgc : ∀ v, g v • c v = v) (φ : V → L) :
    ({v | φ v ≠ g v • φ (c v)}.ncard : ℝ) ≤ ∑ e ∈ E, ({u | φ (e • u) ≠ e • φ u}.ncard : ℝ) := by
  classical
  have hsub : {v | φ v ≠ g v • φ (c v)} ⊆
      ↑(E.biUnion fun e => (univ.filter fun u => φ (e • u) ≠ e • φ u).image (e • ·)) := by
    intro v hv
    simp only [coe_biUnion, coe_image, coe_filter, mem_univ, true_and, Set.mem_iUnion,
      Set.mem_image, Set.mem_ofPred_eq, mem_coe, exists_prop]
    refine ⟨g v, hgE v, c v, ?_, hgc v⟩
    rw [hgc v]
    exact hv
  have h1 := Set.ncard_le_ncard hsub
  rw [Set.ncard_coe_finset] at h1
  have h2 := card_biUnion_le (s := E)
    (t := fun e => (univ.filter fun u => φ (e • u) ≠ e • φ u).image (e • ·))
  have h3 : ∀ e ∈ E, ((univ.filter fun u => φ (e • u) ≠ e • φ u).image (e • ·)).card ≤
      {u | φ (e • u) ≠ e • φ u}.ncard := by
    intro e _
    refine card_image_le.trans (le_of_eq ?_)
    rw [← Set.ncard_coe_finset]
    congr 1
    ext u
    simp
  have h4 := h2.trans (sum_le_sum h3)
  exact_mod_cast h1.trans h4

def pointPartition (L : Type) [Fintype L] [DecidableEq L] [MeasurableSpace L]
    [MeasurableSingletonClass L] : FinitePartition L where
  ι := L
  cell := id
  measurable ℓ := measurableSet_singleton ℓ

def pointValue {L : Type} [Fintype L] [DecidableEq L] [MeasurableSpace L]
    [MeasurableSingletonClass L] : (pointPartition L).ι → L := fun x => x

theorem ncard_point_defect_le {Γ V L : Type} [Group Γ] [DecidableEq Γ] [MulAction Γ L]
    [Finite V] [MulAction Γ V] [Fintype L] [DecidableEq L] [MeasurableSpace L]
    [MeasurableSingletonClass L] (ν : Measure L) [IsProbabilityMeasure ν] (g : Γ) {ε : ℝ}
    (hε : 0 ≤ ε) {φ : V → (pointPartition L).ι}
    (hφ : φ ∈ measureMicrostatesOn V (ν.map (partitionName (Γ := Γ) (pointPartition L)))
      ({1, g⁻¹} : Finset Γ) ε) :
    ({v | pointValue (φ (g • v)) ≠ g • pointValue (φ v)}.ncard : ℝ) ≤
      Nat.card (({1, g⁻¹} : Finset Γ) → (pointPartition L).ι) * ε * Nat.card V := by
  have h1 : (1 : Γ) ∈ ({1, g⁻¹} : Finset Γ) := mem_insert_self _ _
  have h2 : g⁻¹ ∈ ({1, g⁻¹} : Finset Γ) := mem_insert_of_mem (mem_singleton_self _)
  have h := ncard_pattern_le _ _ hε hφ (fun a => pointValue (a ⟨_, h2⟩) ≠
    g • pointValue (a ⟨_, h1⟩))
  have e1 : {v | (fun a : ({1, g⁻¹} : Finset Γ) → (pointPartition L).ι =>
      pointValue (a ⟨_, h2⟩) ≠ g • pointValue (a ⟨_, h1⟩)) (restrictPattern _ (nameOn φ v))} =
      {v | pointValue (φ (g • v)) ≠ g • pointValue (φ v)} := by
    ext v
    simp [restrictPattern, nameOn]
  rw [e1, map_partitionName_apply (fun _ => Measurable.of_discrete)] at h
  have e2 : {ℓ : L | restrictPattern ({1, g⁻¹} : Finset Γ)
      (partitionName (Γ := Γ) (pointPartition L) ℓ) ∈
      {a : ({1, g⁻¹} : Finset Γ) → (pointPartition L).ι |
        pointValue (a ⟨_, h2⟩) ≠ g • pointValue (a ⟨_, h1⟩)}} = ∅ := by
    ext ℓ
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
    show (g⁻¹)⁻¹ • ℓ = g • ((1 : Γ)⁻¹ • ℓ)
    rw [inv_inv, inv_one, one_smul]
  rw [e2, measure_empty, ENNReal.toReal_zero, zero_add] at h
  exact h

theorem logCard_range_div_le {V C L A : Type*} [Finite V] [Nonempty V] [Fintype C] [Fintype L]
    (F : (C → L) → (V → A)) {r : ℕ} (hr : 0 < r) (hC : Fintype.card C * r ≤ Nat.card V) :
    logCard (Set.range F).ncard / (Nat.card V : EReal) ≤
      ((Real.log (Fintype.card L) / r : ℝ) : EReal) := by
  classical
  have hV : 0 < Nat.card V := Nat.card_pos
  rcases Nat.eq_zero_or_pos (Set.range F).ncard with h0 | h0
  · rw [h0, logCard_zero_div _ hV.ne']
    exact bot_le
  rw [logCard_div_eq h0.ne', EReal.coe_le_coe_iff]
  have hle : (Set.range F).ncard ≤ Fintype.card L ^ Fintype.card C := by
    rw [← Set.image_univ]
    refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
    rw [Set.ncard_univ, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hlog : Real.log (Set.range F).ncard ≤ Fintype.card C * Real.log (Fintype.card L) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast hle)
  have hlogL : 0 ≤ Real.log (Fintype.card L) := Real.log_natCast_nonneg _
  have hV' : (0 : ℝ) < Nat.card V := by exact_mod_cast hV
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hC' : (Fintype.card C : ℝ) * r ≤ Nat.card V := by exact_mod_cast hC
  rw [div_le_div_iff₀ hV' hr']
  nlinarith

theorem relMeasureEntropyOn_point_le_zero {Γ : Type} [Group Γ] [Infinite Γ] (V : ℕ → Type)
    [∀ j, MulAction Γ (V j)] [∀ j, Finite (V j)] [∀ j, Nonempty (V j)]
    (hinj : ∀ W₀ : Finset Γ, ∀ᶠ j in atTop, ∀ v : V j,
      Set.InjOn (fun w : Γ => w • v) (W₀ : Set Γ))
    {L : Type} [Fintype L] [DecidableEq L] [MeasurableSpace L] [MeasurableSingletonClass L]
    [MulAction Γ L] (ν : Measure L) [IsProbabilityMeasure ν] :
    relMeasureEntropyOn V (ν.map (partitionName (Γ := Γ) (pointPartition L))) id ≤ 0 := by
  classical
  refine ereal_le_of_forall_pos_le_add fun η hη => ?_
  rw [add_zero]
  have hLne : Nonempty L := MeasureTheory.nonempty_of_isProbabilityMeasure ν
  set ℓL : ℝ := Real.log (Fintype.card L) with hℓL
  have hℓL0 : 0 ≤ ℓL := Real.log_natCast_nonneg _
  obtain ⟨κ, hκ0, -, hκ1, hκη⟩ := exists_small_parameter ℓL 1 (η / 2) one_pos (by positivity)
  obtain ⟨r, hr, hrη⟩ : ∃ r : ℕ, 0 < r ∧ ℓL / r ≤ η / 2 := by
    refine ⟨⌈2 * ℓL / η⌉₊ + 1, Nat.succ_pos _, ?_⟩
    have h1 : 2 * ℓL / η ≤ ⌈2 * ℓL / η⌉₊ := Nat.le_ceil _
    have hpos : (0 : ℝ) < ((⌈2 * ℓL / η⌉₊ + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ hpos]
    push_cast
    rw [div_le_iff₀ hη] at h1
    nlinarith
  obtain ⟨W₀, hW₀1, hW₀r⟩ :=
    Infinite.exists_superset_card_eq ({1} : Finset Γ) r (by rw [card_singleton]; exact hr)
  have h1 : (1 : Γ) ∈ W₀ := hW₀1 (mem_singleton_self 1)
  set E : Finset Γ := W₀⁻¹ * W₀ with hE
  have hEpos : (0 : ℝ) < E.card := by
    have h1E : (1 : Γ) ∈ E := by
      have := mul_mem_mul (inv_mem_inv h1) h1
      rwa [inv_one, one_mul] at this
    exact_mod_cast card_pos.2 ⟨1, h1E⟩
  have hL1 : (1 : ℝ) ≤ Fintype.card L := by exact_mod_cast Fintype.card_pos
  set δ : ℝ := κ / E.card with hδ
  set εs : ℝ := δ / (Fintype.card L : ℝ) ^ 2 with hεs
  have hεs0 : 0 < εs := by rw [hεs, hδ]; positivity
  set W : Finset Γ := insert 1 (E.image fun e => e⁻¹) with hW
  set K : ℝ := (Nat.card (W → (pointPartition L).ι) : ℝ) with hK
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  rw [relMeasureEntropyOn_eq]
  refine (iInf_le _ W).trans ((iInf_le _ (εs / (2 * (K + 1)))).trans
    ((iInf_le _ (by positivity)).trans ?_))
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hinj W₀] with j hj
  cases nonempty_fintype (V j)
  obtain ⟨C, g, c, hCW, hcC, hgE, hgc⟩ := exists_translate_cover W₀ h1 hj
  let F : (C → L) → (V j → (pointPartition L).ι) := fun a v => g v • a ⟨c v, hcC v⟩
  have hN : (0 : ℝ) ≤ Nat.card (V j) := Nat.cast_nonneg _
  have hST : ∀ s ∈ (fun φ : V j → (pointPartition L).ι => id ∘ φ) ''
      measureMicrostatesOn (V j) (ν.map (partitionName (Γ := Γ) (pointPartition L))) W
        (εs / (2 * (K + 1))), ∃ t ∈ Set.range F,
        ({v | s v ≠ t v}.ncard : ℝ) ≤ κ * Nat.card (V j) := by
    rintro _ ⟨φ, hφ, rfl⟩
    refine ⟨F fun x => pointValue (φ x.1), ⟨fun x => pointValue (φ x.1), rfl⟩, ?_⟩
    have hdef : ∀ e ∈ E, ({u | pointValue (φ (e • u)) ≠ e • pointValue (φ u)}.ncard : ℝ) ≤
        δ * Nat.card (V j) := by
      intro e he
      have hsub : ({1, e⁻¹} : Finset Γ) ⊆ W :=
        insert_subset_insert 1 (singleton_subset_iff.2 (mem_image_of_mem _ he))
      have hφ' := measureMicrostatesOn_subset _ hsub (η := εs / (2 * (K + 1))) (ε := εs)
        (by positivity) (by
        rw [Fintype.card_eq_nat_card, ← hK, mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith) hφ
      have hd := ncard_point_defect_le ν e hεs0.le hφ'
      have hcard : (Nat.card (({1, e⁻¹} : Finset Γ) → (pointPartition L).ι) : ℝ) ≤
          (Fintype.card L : ℝ) ^ 2 := by
        rw [Nat.card_fun, Nat.card_eq_finsetCard]
        have h2 : ({1, e⁻¹} : Finset Γ).card ≤ 2 := card_le_two
        have : Nat.card (pointPartition L).ι = Fintype.card L := Nat.card_eq_fintype_card
        rw [this]
        exact_mod_cast Nat.pow_le_pow_right Fintype.card_pos h2
      calc ({u | pointValue (φ (e • u)) ≠ e • pointValue (φ u)}.ncard : ℝ)
          ≤ _ := hd
        _ ≤ (Fintype.card L : ℝ) ^ 2 * εs * Nat.card (V j) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard hεs0.le) hN
        _ = δ * Nat.card (V j) := by
          rw [hεs]
          field_simp
    have hnet := ncard_ne_net_le E g c hgE hgc (fun v => pointValue (φ v))
    calc ({v | (id ∘ φ) v ≠ F (fun x => pointValue (φ x.1)) v}.ncard : ℝ)
        = ({v | pointValue (φ v) ≠ g v • pointValue (φ (c v))}.ncard : ℝ) := rfl
      _ ≤ ∑ e ∈ E, ({u | pointValue (φ (e • u)) ≠ e • pointValue (φ u)}.ncard : ℝ) := hnet
      _ ≤ ∑ _e ∈ E, δ * Nat.card (V j) := sum_le_sum hdef
      _ = κ * Nat.card (V j) := by
        rw [sum_const, nsmul_eq_mul, hδ]
        field_simp
  have hκη' : Real.binEntropy κ + κ * Real.log (Nat.card (pointPartition L).ι) ≤ η / 2 := by
    rw [show Nat.card (pointPartition L).ι = Fintype.card L from Nat.card_eq_fintype_card]
    exact hκη
  have hham := logCard_div_le_add_of_hammingClose _ (Set.range F) hκ0 hκ1 hκη' hST
  have hrange := logCard_range_div_le F hr (by
    rw [Fintype.card_coe, ← hW₀r, Nat.card_eq_fintype_card]
    exact hCW)
  refine hham.trans ?_
  calc ((η / 2 : ℝ) : EReal) + logCard (Set.range F).ncard / (Nat.card (V j) : EReal)
      ≤ ((η / 2 : ℝ) : EReal) + ((ℓL / r : ℝ) : EReal) := add_le_add le_rfl hrange
    _ = ((η / 2 + ℓL / r : ℝ) : EReal) := (EReal.coe_add _ _).symm
    _ ≤ (η : EReal) := EReal.coe_le_coe_iff.2 (by linarith)

theorem partitionEntropy_finite_le_zero {Γ : Type} [Group Γ] [Infinite Γ] (V : ℕ → Type)
    [∀ j, MulAction Γ (V j)] [∀ j, Finite (V j)] [∀ j, Nonempty (V j)]
    (hinj : ∀ W₀ : Finset Γ, ∀ᶠ j in atTop, ∀ v : V j,
      Set.InjOn (fun w : Γ => w • v) (W₀ : Set Γ))
    {L : Type} [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    [MulAction Γ L] (ν : Measure L) [IsProbabilityMeasure ν] :
    partitionEntropy (Γ := Γ) V ν ≤ 0 := by
  classical
  refine iSup_le fun ξ => (iInf_le _ (pointPartition L)).trans
    ((iInf_le _ (fun x => ξ.cell (pointValue x))).trans
    ((iInf_le _ rfl).trans ?_))
  rw [relPartitionEntropy_eq_relMeasureEntropyOn (fun _ => Measurable.of_discrete)]
  refine le_trans ?_ (relMeasureEntropyOn_point_le_zero V hinj ν)
  rw [relMeasureEntropyOn_eq, relMeasureEntropyOn_eq]
  refine iInf_mono fun W => iInf_mono fun ε => iInf_mono fun _ => limsup_le_limsup ?_
  refine Eventually.of_forall fun j => logCard_div_mono ?_
  have : (fun φ : V j → (pointPartition L).ι => (fun x => ξ.cell (pointValue x)) ∘ φ) ''
      measureMicrostatesOn (V j) (ν.map (partitionName (Γ := Γ) (pointPartition L))) W ε =
      (fun φ : V j → (pointPartition L).ι => (fun x => ξ.cell (pointValue x)) ∘ φ) ''
        ((fun φ : V j → (pointPartition L).ι => id ∘ φ) ''
          measureMicrostatesOn (V j) (ν.map (partitionName (Γ := Γ) (pointPartition L))) W ε) := by
    rw [Set.image_image]
    rfl
  rw [this]
  exact Set.ncard_image_le (Set.toFinite _)

theorem injOn_eventually {G : Type} [Group G] {H : Subgroup G} {c : ℕ → Subgroup G}
    (hc : IsResidualChain c) (W₀ : Finset H) :
    ∀ᶠ j in atTop, ∀ v : G ⧸ c j, Set.InjOn (fun w : H => w • v) (W₀ : Set H) := by
  classical
  have hev : ∀ x ∈ (W₀⁻¹ * W₀).filter (· ≠ 1), ∀ᶠ j in atTop, ((x : H) : G) ∉ c j := by
    intro x hx
    have hx1 : ((x : H) : G) ≠ 1 := fun h => (mem_filter.1 hx).2 (Subtype.ext h)
    have : ∃ j₀, ((x : H) : G) ∉ c j₀ := by
      by_contra h
      push Not at h
      apply hx1
      have hmem : ((x : H) : G) ∈ ⨅ j, c j := Subgroup.mem_iInf.2 h
      rwa [hc.2.2.2, Subgroup.mem_bot] at hmem
    obtain ⟨j₀, hj₀⟩ := this
    exact eventually_atTop.2 ⟨j₀, fun j hj hmem => hj₀ (hc.2.2.1 hj hmem)⟩
  filter_upwards [(Finset.eventually_all _).2 hev] with j hj
  intro v w hw w' hw' hww'
  induction v using QuotientGroup.induction_on with
  | H a =>
    have := hc.1 j
    simp only [Subgroup.smul_def, MulAction.Quotient.smul_mk, smul_eq_mul,
      QuotientGroup.eq] at hww'
    by_contra hne
    have hx : w⁻¹ * w' ∈ (W₀⁻¹ * W₀).filter (· ≠ 1) := by
      refine mem_filter.2 ⟨mul_mem_mul (inv_mem_inv hw) hw', fun h => hne ?_⟩
      rw [inv_mul_eq_one] at h
      exact h
    apply hj _ hx
    have := (hc.1 j).conj_mem _ hww' a
    convert this using 1
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    group

end B0195
