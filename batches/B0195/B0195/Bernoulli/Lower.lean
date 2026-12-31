module

public import B0195.Bernoulli.Upper
public import B0195.Bernoulli.SecondMoment

@[expose] public section

namespace B0195

open Finset B0135 MeasureTheory Filter ProbabilityTheory MulAction

theorem bernoulliPartition_cylinder {H L B : Type} [Group H] [MulAction H L] [MeasurableSpace L]
    [MeasurableSingletonClass L] [Fintype L] [DecidableEq L] [Nonempty L] [MeasurableSpace B]
    [MeasurableSingletonClass B] [Fintype B] [DecidableEq B] [Nonempty B] (W : Finset H)
    (a : W → L × B) :
    ((bernoulliProductMeasure H L B).map (partitionName (Γ := H) (bernoulliPartition H L B))
      (cylinder W a)).toReal =
      (uniformOn (Set.univ : Set L) {ℓ | ∀ w : W, (w : H)⁻¹ • ℓ = (a w).1}).toReal *
        ((Fintype.card B : ℝ)⁻¹) ^ W.card := by
  classical
  have hact : ∀ h : H, Measurable (h • · : BernoulliProduct H L B → BernoulliProduct H L B) :=
    measurable_bernoulliProduct_smul
  rw [Measure.map_apply (measurable_partitionName hact _)
    (measurableSet_cylinder (A := (bernoulliPartition H L B).ι) W a)]
  obtain ⟨t, ht⟩ : ∃ t : H → Set B, ∀ x, t x = if h : x ∈ W then {(a ⟨x, h⟩).2} else Set.univ :=
    ⟨_, fun _ => rfl⟩
  have hpre : partitionName (Γ := H) (bernoulliPartition H L B) ⁻¹' cylinder W a =
      ({ℓ | ∀ w : W, (w : H)⁻¹ • ℓ = (a w).1} ×ˢ Set.pi (W : Set H) t : Set (L × (H → B))) := by
    ext z
    constructor
    · intro hz
      have hz' : ∀ w : W, (w : H)⁻¹ • (z : L × (H → B)).1 = (a w).1 ∧
          (z : L × (H → B)).2 w = (a w).2 := by
        intro w
        have h1 : (((w : H)⁻¹ • (z : L × (H → B)).1,
            (z : L × (H → B)).2 ((w : H)⁻¹⁻¹ * 1)) : L × B) = a w := hz w
        rw [inv_inv, mul_one] at h1
        exact Prod.ext_iff.1 h1
      refine ⟨fun w => (hz' w).1, fun x hx => ?_⟩
      rw [ht x]
      simp only [mem_coe] at hx
      simp only [hx, ↓reduceDIte, Set.mem_singleton_iff]
      exact (hz' ⟨x, hx⟩).2
    · rintro ⟨hL, hB⟩ w
      show (((w : H)⁻¹ • (z : L × (H → B)).1, (z : L × (H → B)).2 ((w : H)⁻¹⁻¹ * 1)) :
        L × B) = a w
      rw [inv_inv, mul_one]
      refine Prod.ext (hL w) ?_
      have h2 := hB w (mem_coe.2 w.2)
      rw [ht w] at h2
      simp only [w.2, ↓reduceDIte, Set.mem_singleton_iff] at h2
      exact h2
  rw [hpre]
  show (((uniformOn (Set.univ : Set L)).prod
    (Measure.infinitePi fun _ : H => uniformOn (Set.univ : Set B)))
      ({ℓ | ∀ w : W, (w : H)⁻¹ • ℓ = (a w).1} ×ˢ Set.pi (W : Set H) t)).toReal = _
  have hβ : Measure.infinitePi (fun _ : H => uniformOn (Set.univ : Set B)) (Set.pi (W : Set H) t) =
      ∏ i ∈ W, uniformOn (Set.univ : Set B) (t i) :=
    Measure.infinitePi_pi (μ := fun _ : H => uniformOn (Set.univ : Set B))
      (fun i _ => (Set.toFinite _).measurableSet)
  rw [Measure.prod_prod, hβ, ENNReal.toReal_mul]
  congr 1
  have hprod : ∏ i ∈ W, uniformOn (Set.univ : Set B) (t i) =
      ∏ _i ∈ W, (Fintype.card B : ENNReal)⁻¹ := by
    refine prod_congr rfl fun i hi => ?_
    rw [ht i]
    simp only [hi, ↓reduceDIte]
    exact uniformOn_singleton_univ _
  rw [hprod, prod_const, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast]

section Counting

variable {G : Type} [Group G] {H : Subgroup G} {L B : Type} [MulAction H L] [MeasurableSpace L]
  [MeasurableSingletonClass L] [Fintype L] [DecidableEq L] [Nonempty L] [IsPretransitive H L]
  [MeasurableSpace B] [MeasurableSingletonClass B] [Fintype B] [DecidableEq B] [Nonempty B]
  [DecidableEq H] (N : Subgroup G) [N.Normal] [N.FiniteIndex] [Fintype (G ⧸ N)]
  [DecidableEq (G ⧸ N)]

omit [MeasurableSpace B] [MeasurableSingletonClass B] [Fintype B] [DecidableEq B] [Nonempty B]
  [DecidableEq H] [DecidableEq (G ⧸ N)] in
theorem card_filter_exactName (hL : ∀ h ∈ N.subgroupOf H, ∀ ℓ : L, h • ℓ = ℓ) (ℓ₀ : L)
    (W : Finset H) (a : W → L × B) :
    ((univ.filter fun v : G ⧸ N => ∀ w : W, exactName H N ℓ₀ ((w : H)⁻¹ • v) = (a w).1).card :
      ℝ) = Nat.card (G ⧸ N) *
      (uniformOn (Set.univ : Set L) {ℓ | ∀ w : W, (w : H)⁻¹ • ℓ = (a w).1}).toReal := by
  classical
  have hinvU : ∀ h : H, (uniformOn (Set.univ : Set L)).map (h • ·) = uniformOn Set.univ :=
    fun h => uniformOn_map_bijective (MulAction.bijective h)
  rw [← ncard_setOf_eq_card_filter]
  have e : {v : G ⧸ N | ∀ w : W, exactName H N ℓ₀ ((w : H)⁻¹ • v) = (a w).1} =
      {v | exactName H N ℓ₀ v ∈ {ℓ : L | ∀ w : W, (w : H)⁻¹ • ℓ = (a w).1}} := by
    ext v
    simp only [Set.mem_ofPred_eq, exactName_smul H N hL]
  rw [e, ncard_exactName_mem H N hL ℓ₀, measure_eq_card_div_of_transitive _ hinvU]
  ring

omit [DecidableEq H] [DecidableEq (G ⧸ N)] in
theorem frequencyOn_exactName_sub (hL : ∀ h ∈ N.subgroupOf H, ∀ ℓ : L, h • ℓ = ℓ) (ℓ₀ : L)
    (W : Finset H) (a : W → L × B) (χ : G ⧸ N → B) :
    frequencyOn (fun v => (exactName H N ℓ₀ v, χ v) : G ⧸ N → (bernoulliPartition H L B).ι) W
      a - ((bernoulliProductMeasure H L B).map
        (partitionName (Γ := H) (bernoulliPartition H L B)) (cylinder W a)).toReal =
      (∑ v ∈ univ.filter (fun v : G ⧸ N => ∀ w : W, exactName H N ℓ₀ ((w : H)⁻¹ • v) = (a w).1),
        ((if ∀ w : W, χ ((w : H)⁻¹ • v) = (a w).2 then (1 : ℝ) else 0) -
          ((Fintype.card B : ℝ)⁻¹) ^ W.card)) / Nat.card (G ⧸ N) := by
  classical
  have hnpos : (0 : ℝ) < Nat.card (G ⧸ N) := Nat.cast_pos.2 Nat.card_pos
  have hcount : ({v : G ⧸ N | nameOn (fun v => (exactName H N ℓ₀ v, χ v) :
      G ⧸ N → (bernoulliPartition H L B).ι) v ∈ cylinder W a}.ncard : ℝ) =
      ∑ v ∈ univ.filter (fun v : G ⧸ N => ∀ w : W, exactName H N ℓ₀ ((w : H)⁻¹ • v) = (a w).1),
        (if ∀ w : W, χ ((w : H)⁻¹ • v) = (a w).2 then (1 : ℝ) else 0) := by
    rw [← natCast_card_filter, filter_filter, ncard_setOf_eq_card_filter]
    congr 2
    refine filter_congr fun v _ => ?_
    show (∀ w : W, ((exactName H N ℓ₀ ((w : H)⁻¹ • v), χ ((w : H)⁻¹ • v)) : L × B) = a w) ↔ _
    simp only [Prod.ext_iff, forall_and]
  show ({v : G ⧸ N | nameOn (fun v => (exactName H N ℓ₀ v, χ v) :
      G ⧸ N → (bernoulliPartition H L B).ι) v ∈ cylinder W a}.ncard : ℝ) /
      Nat.card (G ⧸ N) - _ = _
  rw [hcount, bernoulliPartition_cylinder, sum_sub_distrib, sum_const, nsmul_eq_mul,
    card_filter_exactName N hL ℓ₀ W a, sub_div, mul_assoc, mul_div_cancel_left₀ _ hnpos.ne']

omit [MeasurableSpace L] [MeasurableSingletonClass L] [Nonempty L] [IsPretransitive H L]
  [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem card_bad_le (W : Finset H)
    (hinj : ∀ v : G ⧸ N, Set.InjOn (fun w : H => w⁻¹ • v) (W : Set H)) (ℓ₀ : L) {ε : ℝ}
    (hε : 0 < ε)
    (hn : 2 * (Nat.card (W → L × B) : ℝ) * W.card ^ 2 / ε ^ 2 ≤ Nat.card (G ⧸ N)) :
    ((univ.filter fun χ : G ⧸ N → B => ∃ a : W → L × B, (Nat.card (G ⧸ N) : ℝ) * ε ≤
      |∑ v ∈ univ.filter (fun v : G ⧸ N => ∀ w : W,
        exactName H N ℓ₀ ((w : H)⁻¹ • v) = (a w).1),
        ((if ∀ w : W, χ ((w : H)⁻¹ • v) = (a w).2 then (1 : ℝ) else 0) -
          ((Fintype.card B : ℝ)⁻¹) ^ W.card)|).card : ℝ) ≤
      (Fintype.card B : ℝ) ^ Nat.card (G ⧸ N) / 2 := by
  classical
  have hnpos : (0 : ℝ) < Nat.card (G ⧸ N) := Nat.cast_pos.2 Nat.card_pos
  have hnF : Fintype.card (G ⧸ N) = Nat.card (G ⧸ N) := Nat.card_eq_fintype_card.symm
  obtain ⟨n, hn_def⟩ : ∃ n : ℝ, (Nat.card (G ⧸ N) : ℝ) = n := ⟨_, rfl⟩
  obtain ⟨NB, hNB⟩ : ∃ NB : ℝ, (Fintype.card B : ℝ) ^ Nat.card (G ⧸ N) = NB := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ, (Nat.card (W → L × B) : ℝ) = P := ⟨_, rfl⟩
  have hNB0 : 0 ≤ NB := by rw [← hNB]; positivity
  have hP0 : 0 ≤ P := by rw [← hP]; positivity
  rw [hn_def] at hnpos hn
  rw [hP] at hn
  rw [hn_def, hNB]
  set Bad : (W → L × B) → Finset (G ⧸ N → B) := fun a => univ.filter fun χ : G ⧸ N → B =>
    n * ε ≤ |∑ v ∈ univ.filter (fun v : G ⧸ N => ∀ w : W,
      exactName H N ℓ₀ ((w : H)⁻¹ • v) = (a w).1),
      ((if ∀ w : W, χ ((w : H)⁻¹ • v) = (a w).2 then (1 : ℝ) else 0) -
        ((Fintype.card B : ℝ)⁻¹) ^ W.card)| with hBad
  have hbad1 : ∀ a, ((Bad a).card : ℝ) * (n * ε) ^ 2 ≤ n * W.card ^ 2 * NB := by
    intro a
    have h := card_large_deviation_le W hinj (fun w => (a w).2)
      (univ.filter (fun v : G ⧸ N => ∀ w : W, exactName H N ℓ₀ ((w : H)⁻¹ • v) = (a w).1))
      (t := n * ε) (by positivity)
    refine h.trans ?_
    rw [hnF, hNB]
    have hUn : ((univ.filter (fun v : G ⧸ N => ∀ w : W,
        exactName H N ℓ₀ ((w : H)⁻¹ • v) = (a w).1)).card : ℝ) ≤ n := by
      rw [← hn_def, ← hnF]
      exact_mod_cast card_le_univ _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hUn (by positivity)) hNB0
  have hsub : (univ.filter fun χ : G ⧸ N → B => ∃ a : W → L × B, n * ε ≤
      |∑ v ∈ univ.filter (fun v : G ⧸ N => ∀ w : W,
        exactName H N ℓ₀ ((w : H)⁻¹ • v) = (a w).1),
        ((if ∀ w : W, χ ((w : H)⁻¹ • v) = (a w).2 then (1 : ℝ) else 0) -
          ((Fintype.card B : ℝ)⁻¹) ^ W.card)|) ⊆ univ.biUnion Bad := by
    intro χ hχ
    simp only [hBad, mem_filter, mem_univ, true_and, mem_biUnion] at hχ ⊢
    exact hχ
  have h1 := (card_le_card hsub).trans card_biUnion_le
  have h1' : ((univ.filter fun χ : G ⧸ N → B => ∃ a : W → L × B, n * ε ≤
      |∑ v ∈ univ.filter (fun v : G ⧸ N => ∀ w : W,
        exactName H N ℓ₀ ((w : H)⁻¹ • v) = (a w).1),
        ((if ∀ w : W, χ ((w : H)⁻¹ • v) = (a w).2 then (1 : ℝ) else 0) -
          ((Fintype.card B : ℝ)⁻¹) ^ W.card)|).card : ℝ) ≤ ∑ a, ((Bad a).card : ℝ) := by
    exact_mod_cast h1
  have h2 : (∑ a, ((Bad a).card : ℝ)) * (n * ε) ^ 2 ≤ P * (n * W.card ^ 2 * NB) := by
    rw [sum_mul]
    calc ∑ a, ((Bad a).card : ℝ) * (n * ε) ^ 2 ≤ ∑ _a : W → L × B, n * W.card ^ 2 * NB :=
          sum_le_sum fun a _ => hbad1 a
      _ = P * (n * W.card ^ 2 * NB) := by
          rw [sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card, hP]
  have hk : 2 * P * W.card ^ 2 ≤ n * ε ^ 2 := by
    rw [div_le_iff₀ (by positivity)] at hn
    linarith
  have hpos : (0 : ℝ) < (n * ε) ^ 2 := by positivity
  have h3 : P * (n * W.card ^ 2 * NB) ≤ NB / 2 * (n * ε) ^ 2 := by
    have e1 : P * (n * W.card ^ 2 * NB) = n * NB * (P * W.card ^ 2) := by ring
    have e2 : NB / 2 * (n * ε) ^ 2 = n * NB * (n * ε ^ 2 / 2) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h4 := (mul_le_mul_of_nonneg_right h1' hpos.le).trans (h2.trans h3)
  exact le_of_mul_le_mul_right h4 hpos

theorem pow_le_two_mul_ncard_microstates
    (hL : ∀ h ∈ N.subgroupOf H, ∀ ℓ : L, h • ℓ = ℓ) (W : Finset H)
    (hinj : ∀ v : G ⧸ N, Set.InjOn (fun w : H => w⁻¹ • v) (W : Set H)) {ε : ℝ} (hε : 0 < ε)
    (hn : 2 * (Nat.card (W → L × B) : ℝ) * W.card ^ 2 / ε ^ 2 ≤ Nat.card (G ⧸ N)) :
    (Fintype.card B : ℝ) ^ Nat.card (G ⧸ N) ≤ 2 * (measureMicrostatesOn (G ⧸ N)
      ((bernoulliProductMeasure H L B).map (partitionName (Γ := H) (bernoulliPartition H L B)))
        W ε).ncard := by
  set Mic := measureMicrostatesOn (G ⧸ N)
    ((bernoulliProductMeasure H L B).map (partitionName (Γ := H) (bernoulliPartition H L B)))
      W ε with hMic
  obtain ⟨ℓ₀⟩ := (inferInstance : Nonempty L)
  have hnpos : (0 : ℝ) < Nat.card (G ⧸ N) := Nat.cast_pos.2 Nat.card_pos
  have hbad := card_bad_le N W hinj ℓ₀ hε hn
  set Good := univ.filter fun χ : G ⧸ N → B => ¬ ∃ a : W → L × B, (Nat.card (G ⧸ N) : ℝ) * ε ≤
      |∑ v ∈ univ.filter (fun v : G ⧸ N => ∀ w : W,
        exactName H N ℓ₀ ((w : H)⁻¹ • v) = (a w).1),
        ((if ∀ w : W, χ ((w : H)⁻¹ • v) = (a w).2 then (1 : ℝ) else 0) -
          ((Fintype.card B : ℝ)⁻¹) ^ W.card)| with hGood
  have htot : (Fintype.card (G ⧸ N → B) : ℝ) = (Fintype.card B : ℝ) ^ Nat.card (G ⧸ N) := by
    rw [Fintype.card_fun, ← Nat.card_eq_fintype_card (α := G ⧸ N)]
    push_cast
    rfl
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (G ⧸ N → B)))
    (fun χ => ∃ a : W → L × B, (Nat.card (G ⧸ N) : ℝ) * ε ≤
      |∑ v ∈ univ.filter (fun v : G ⧸ N => ∀ w : W,
        exactName H N ℓ₀ ((w : H)⁻¹ • v) = (a w).1),
        ((if ∀ w : W, χ ((w : H)⁻¹ • v) = (a w).2 then (1 : ℝ) else 0) -
          ((Fintype.card B : ℝ)⁻¹) ^ W.card)|)
  rw [card_univ] at hsplit
  have hgoodcard : (Fintype.card B : ℝ) ^ Nat.card (G ⧸ N) / 2 ≤ (Good.card : ℝ) := by
    have h := congrArg (fun m : ℕ => (m : ℝ)) hsplit
    simp only [Nat.cast_add] at h
    linarith [htot, hbad]
  have hgood : ∀ χ ∈ Good, (fun v => (exactName H N ℓ₀ v, χ v) :
      G ⧸ N → (bernoulliPartition H L B).ι) ∈ Mic := by
    intro χ hχ a
    simp only [hGood, mem_filter, mem_univ, true_and, not_exists, not_le] at hχ
    have e := frequencyOn_exactName_sub N hL ℓ₀ W a χ
    have hlt : |(∑ v ∈ univ.filter (fun v : G ⧸ N => ∀ w : W,
        exactName H N ℓ₀ ((w : H)⁻¹ • v) = (a w).1),
        ((if ∀ w : W, χ ((w : H)⁻¹ • v) = (a w).2 then (1 : ℝ) else 0) -
          ((Fintype.card B : ℝ)⁻¹) ^ W.card)) / Nat.card (G ⧸ N)| < ε := by
      rw [abs_div, abs_of_pos hnpos, div_lt_iff₀ hnpos]
      linarith [hχ a]
    exact lt_of_eq_of_lt (congrArg abs e) hlt
  set F : (G ⧸ N → B) → G ⧸ N → (bernoulliPartition H L B).ι :=
    fun χ v => (exactName H N ℓ₀ v, χ v) with hF
  have himg : F '' ↑Good ⊆ Mic := by
    rintro _ ⟨χ, hχ, rfl⟩
    exact hgood χ hχ
  have hinjF : Function.Injective F :=
    fun χ χ' h => funext fun v => congrArg Prod.snd (congrFun h v)
  have h1 := Set.ncard_le_ncard himg (Set.toFinite _)
  rw [Set.ncard_image_of_injective _ hinjF, Set.ncard_coe_finset] at h1
  have h2 : (Good.card : ℝ) ≤ Mic.ncard := by exact_mod_cast h1
  linarith

end Counting

end B0195
