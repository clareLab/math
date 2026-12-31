module

public import B0195.Obstruction.ClosureFails

public section

namespace B0195

open Finset B0135 MeasureTheory Filter
open scoped Pointwise

theorem exists_eq_of_antitone_index_le {Γ : Type*} [Group Γ] (A : ℕ → Subgroup Γ)
    (hA : Antitone A) (hfin : ∀ j, (A j).FiniteIndex) {B : ℕ} (hB : ∀ j, (A j).index ≤ B) :
    ∃ J, ∀ j ≥ J, A j = A J := by
  have hfinr : (Set.range fun j => (A j).index).Finite :=
    (Set.finite_Iic B).subset (by rintro _ ⟨j, rfl⟩; exact hB j)
  obtain ⟨_, ⟨J, rfl⟩, hJ⟩ := Set.exists_max_image _ id hfinr ⟨(A 0).index, 0, rfl⟩
  refine ⟨J, fun j hj => ?_⟩
  have hle : A j ≤ A J := hA hj
  have hidx : (A j).index ≤ (A J).index := hJ _ ⟨j, rfl⟩
  have hmul := Subgroup.relIndex_mul_index hle
  have hpos : 0 < (A J).index := Nat.pos_of_ne_zero (hfin J).index_ne_zero
  have hpos' : 0 < (A j).index := Nat.pos_of_ne_zero (hfin j).index_ne_zero
  have hrel : (A j).relIndex (A J) = 1 := by
    have h1 : (A j).relIndex (A J) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hmul
      omega
    have h2 : (A j).relIndex (A J) * (A J).index ≤ 1 * (A J).index := by
      rw [hmul, one_mul]
      exact hidx
    have := Nat.le_of_mul_le_mul_right h2 hpos
    omega
  exact le_antisymm hle (Subgroup.relIndex_eq_one.1 hrel)

theorem quotient_smul_eq_self {H : Type*} [Group H] {N : Subgroup H} [N.Normal] {h : H}
    (hh : h ∈ N) (x : H ⧸ N) : h • x = x := by
  induction x using QuotientGroup.induction_on with
  | H a =>
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq]
    have := ‹N.Normal›.conj_mem h⁻¹ (inv_mem hh) a⁻¹
    convert this using 1
    group

variable {G : Type*} [Group G] {H : Subgroup G}

theorem card_pattern_image_le {N M : Subgroup G} [N.Normal] [M.Normal]
    (hMH : M ≤ H) [Finite (G ⧸ M)] [Fintype (G ⧸ N)] {L : Type*} [MulAction H L]
    [DecidableEq (G ⧸ H → L)]
    (hL : ∀ h ∈ M.subgroupOf H, ∀ ℓ : L, h • ℓ = ℓ) (ψ : G ⧸ N → L)
    (hψ : ∀ (h : H) (v : G ⧸ N), ψ (h • v) = h • ψ v) :
    ((univ : Finset (G ⧸ N)).image fun v => fun C : G ⧸ H => ψ ((C.out)⁻¹ • v)).card ≤
      Nat.card (G ⧸ M) := by
  classical
  cases nonempty_fintype (G ⧸ M)
  have hF : ∀ a b : G, (a : G ⧸ M) = b →
      (fun C : G ⧸ H => ψ ((C.out)⁻¹ • (b : G ⧸ N))) =
        fun C : G ⧸ H => ψ ((C.out)⁻¹ • (a : G ⧸ N)) := by
    intro a b hab
    have hx : a⁻¹ * b ∈ M := QuotientGroup.eq.1 hab
    funext C
    have hy : C.out⁻¹ * a * (a⁻¹ * b) * (C.out⁻¹ * a)⁻¹ ∈ M := by
      have := ‹M.Normal›.conj_mem _ hx (C.out⁻¹ * a)
      exact this
    have e : (C.out)⁻¹ • (b : G ⧸ N) =
        (⟨_, hMH hy⟩ : H) • ((C.out)⁻¹ • (a : G ⧸ N)) := by
      rw [Subgroup.smul_def, MulAction.Quotient.smul_mk, MulAction.Quotient.smul_mk,
        MulAction.Quotient.smul_mk]
      congr 1
      simp only [smul_eq_mul]
      group
    rw [e, hψ, hL _ (Subgroup.mem_subgroupOf.2 hy)]
  have hsub : ((univ : Finset (G ⧸ N)).image fun v => fun C : G ⧸ H => ψ ((C.out)⁻¹ • v)) ⊆
      (univ : Finset (G ⧸ M)).image fun w =>
        fun C : G ⧸ H => ψ ((C.out)⁻¹ • ((w.out : G) : G ⧸ N)) := by
    intro r hr
    obtain ⟨v, -, rfl⟩ := mem_image.1 hr
    induction v using QuotientGroup.induction_on with
    | H a =>
      refine mem_image.2 ⟨(a : G ⧸ M), mem_univ _, ?_⟩
      exact hF _ _ (QuotientGroup.out_eq' (a : G ⧸ M)).symm
  calc _ ≤ _ := card_le_card hsub
    _ ≤ (univ : Finset (G ⧸ M)).card := card_image_le
    _ = Nat.card (G ⧸ M) := by rw [card_univ, Nat.card_eq_fintype_card]

variable {Z : Type*} [MulAction H Z] [MeasurableSpace Z]

theorem measure_coinduced_mem_finset (hact : ∀ h : H, Measurable (h • · : Z → Z))
    (μ : Measure Z) [IsProbabilityMeasure μ] [Fintype (G ⧸ H)] {L : Type*} [Fintype L]
    (p : Z → L) (hp : ∀ ℓ, MeasurableSet (p ⁻¹' {ℓ}))
    (hν : ∀ x, μ (p ⁻¹' {x}) = (Fintype.card L : ENNReal)⁻¹) (R : Finset (G ⧸ H → L)) :
    (coinducedSpaceMeasure H μ {y | (fun C : G ⧸ H => p (y.1 C.out)) ∈ R}).toReal =
      R.card * ((Fintype.card L : ℝ)⁻¹) ^ Fintype.card (G ⧸ H) := by
  classical
  have := isProbabilityMeasure_coinducedSpaceMeasure hact μ
  have e : {y : CoinducedSpace H Z | (fun C : G ⧸ H => p (y.1 C.out)) ∈ R} =
      ⋃ r ∈ R, {y | ∀ C : G ⧸ H, p (y.1 C.out) = r C} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · intro h
      exact ⟨_, h, fun C => rfl⟩
    · rintro ⟨r, hr, hr'⟩
      convert hr using 1
      funext C
      exact hr' C
  have hmeas : ∀ r : G ⧸ H → L, MeasurableSet {y : CoinducedSpace H Z |
      ∀ C : G ⧸ H, p (y.1 C.out) = r C} := by
    intro r
    have : {y : CoinducedSpace H Z | ∀ C : G ⧸ H, p (y.1 C.out) = r C} =
        ⋂ C : G ⧸ H, (fun y : CoinducedSpace H Z => y.1 C.out) ⁻¹' (p ⁻¹' {r C}) := by
      ext y
      simp
    rw [this]
    exact MeasurableSet.iInter fun C => measurable_coinducedSpace_apply _ (hp _)
  rw [e, measure_biUnion_finset]
  · rw [ENNReal.toReal_sum (fun r _ => measure_ne_top _ _)]
    have hterm : ∀ r : G ⧸ H → L, (coinducedSpaceMeasure H μ
        {y | ∀ C : G ⧸ H, p (y.1 C.out) = r C}).toReal =
        ((Fintype.card L : ℝ)⁻¹) ^ Fintype.card (G ⧸ H) := by
      intro r
      rw [measure_coinduced_forall_eq hact μ p hp r]
      simp only [hν, Finset.prod_const, card_univ, ENNReal.toReal_pow, ENNReal.toReal_inv,
        ENNReal.toReal_natCast]
    simp_rw [hterm]
    rw [Finset.sum_const, nsmul_eq_mul]
  · intro r _ r' _ hrr
    refine Set.disjoint_left.2 fun y hy hy' => hrr ?_
    funext C
    rw [← hy C, ← hy' C]
  · exact fun r _ => hmeas r

theorem microstates_empty_of_finiteIndex (hact : ∀ h : H, Measurable (h • · : Z → Z))
    {c : ℕ → Subgroup G} (hc : IsResidualChain c) (hexp : UniformExpansion H c)
    [Fintype (G ⧸ H)] {k : ℕ} (hkH : c k ≤ H) (μ : Measure Z) [IsProbabilityMeasure μ]
    {L : Type} [Fintype L] [DecidableEq L] [MulAction H L]
    (hL : ∀ h ∈ (c k).subgroupOf H, ∀ ℓ : L, h • ℓ = ℓ)
    (hd : Nat.card (G ⧸ c k) < Fintype.card L ^ Fintype.card (G ⧸ H))
    (p : Z → L) (hp : ∀ ℓ, MeasurableSet (p ⁻¹' {ℓ}))
    (hpe : ∀ (h : H) (z : Z), p (h • z) = h • p z)
    (hν : ∀ x, μ (p ⁻¹' {x}) = (Fintype.card L : ENNReal)⁻¹) :
    ∃ (W : Finset G) (ε : ℝ), 0 < ε ∧ ∀ᶠ j in atTop, measureMicrostatesOn (G ⧸ c j)
      ((coinducedSpaceMeasure H μ).map
        (partitionName (Γ := G) (liftPartition (fiberPartition p hp)))) W ε = ∅ := by
  classical
  obtain ⟨S, κ, hκ, hUE⟩ := hexp
  have := isProbabilityMeasure_coinducedSpaceMeasure hact μ
  have hLne : Nonempty L := ⟨p (MeasureTheory.nonempty_of_isProbabilityMeasure μ).some⟩
  have hιne : Nonempty (liftPartition (H := H) (fiberPartition p hp)).ι := hLne
  have := hc.1 k
  have := hc.2.1 k
  set m : ℕ := Fintype.card (G ⧸ H) with hmdef
  set d : ℝ := (Fintype.card L : ℝ) with hddef
  have hd0 : 0 < d := by rw [hddef]; exact_mod_cast Fintype.card_pos
  let T : Finset G := univ.image fun C : G ⧸ H => C.out
  have hT : ∀ C : G ⧸ H, C.out ∈ T := fun C => mem_image_of_mem _ (mem_univ C)
  let W : Finset G := insert 1 (T ∪ S.image fun s => ((s⁻¹ : H) : G))
  set K : ℝ := (Nat.card (W → (liftPartition (H := H) (fiberPartition p hp)).ι) : ℝ) with hKdef
  have hK1 : 1 ≤ K := by
    have : 0 < Nat.card (W → (liftPartition (H := H) (fiberPartition p hp)).ι) := Nat.card_pos
    rw [hKdef]
    exact_mod_cast this
  set θ : ℝ := 1 - (Nat.card (G ⧸ c k) : ℝ) / d ^ m with hθdef
  have hdm : (0 : ℝ) < d ^ m := by positivity
  have hθ : 0 < θ := by
    rw [hθdef, sub_pos, div_lt_one hdm, hddef]
    exact_mod_cast hd
  set ε₀ := κ * θ / (2 * K * (κ + 2 * m * S.card)) with hε₀def
  have hε₀ : 0 < ε₀ := by positivity
  have key : K * ε₀ * (κ + 2 * m * S.card) = κ * θ / 2 := by
    rw [hε₀def]
    field_simp
  refine ⟨W, ε₀ / (2 * K), by positivity, ?_⟩
  filter_upwards [(eventually_ge_atTop k).and hUE] with j ⟨hjk, hj⟩
  have := hc.1 j
  have := hc.2.1 j
  cases nonempty_fintype (G ⧸ c j)
  refine Set.eq_empty_of_forall_notMem fun φ hφ => ?_
  set n : ℝ := (Nat.card (G ⧸ c j) : ℝ) with hndef
  have hn : 0 < n := by rw [hndef]; exact_mod_cast Nat.card_pos
  have hsmall : ∀ W₀ ⊆ W, φ ∈ measureMicrostatesOn (G ⧸ c j)
      ((coinducedSpaceMeasure H μ).map
        (partitionName (Γ := G) (liftPartition (fiberPartition p hp)))) W₀ ε₀ := by
    intro W₀ hW₀
    refine measureMicrostatesOn_subset _ hW₀ (by positivity) ?_ hφ
    rw [Fintype.card_eq_nat_card, ← hKdef, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  have hcardW : ∀ W₀ ⊆ W, (Nat.card (W₀ → (liftPartition (H := H) (fiberPartition p hp)).ι) : ℝ)
      ≤ K := fun W₀ hW₀ => by
    rw [hKdef]
    exact_mod_cast natCard_fun_le_of_subset hW₀
  let φ' : G ⧸ c j → L := fun v => fiberValue (H := H) p hp (φ v)
  have hA : ∀ s ∈ S, ({v | φ' (s • v) ≠ s • φ' v}.ncard : ℝ) ≤ K * ε₀ * n := by
    intro s hs
    have hW1 : ({1, ((s⁻¹ : H) : G)} : Finset G) ⊆ W := by
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact mem_insert_self _ _
      · rw [mem_singleton.1 hx]
        exact mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hs))
    have h := ncard_defect_le hact μ p hp hpe s hε₀.le (hsmall _ hW1)
    have hc' := hcardW _ hW1
    calc ({v | φ' (s • v) ≠ s • φ' v}.ncard : ℝ) ≤ _ := h
      _ ≤ K * ε₀ * n := by
        rw [← hndef]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc' hε₀.le) hn.le
  have hLj : ∀ h ∈ (c j).subgroupOf H, ∀ ℓ : L, h • ℓ = ℓ := fun h hh =>
    hL h (Subgroup.mem_subgroupOf.2 (hc.2.2.1 hjk (Subgroup.mem_subgroupOf.1 hh)))
  obtain ⟨ψ, hψ, hrep⟩ := exists_equivariant_near H (c j) hLj S hκ hj φ'
  set R : Finset (G ⧸ H → L) :=
    (univ : Finset (G ⧸ c j)).image fun v => fun C : G ⧸ H => ψ ((C.out)⁻¹ • v) with hRdef
  have hRcard : (R.card : ℝ) ≤ Nat.card (G ⧸ c k) := by
    exact_mod_cast card_pattern_image_le hkH hL ψ hψ
  set E := {v : G ⧸ c j | (fun C : G ⧸ H => φ' ((C.out)⁻¹ • v)) ∈ R} with hEdef
  have hEc : Eᶜ ⊆ ⋃ C : G ⧸ H, C.out • {v | φ' v ≠ ψ v} := by
    intro v hv
    by_contra hvD
    simp only [Set.mem_iUnion, not_exists, Set.mem_smul_set_iff_inv_smul_mem, Set.mem_ofPred_eq,
      not_not] at hvD
    apply hv
    show (fun C : G ⧸ H => φ' ((C.out)⁻¹ • v)) ∈ R
    have : (fun C : G ⧸ H => φ' ((C.out)⁻¹ • v)) = fun C : G ⧸ H => ψ ((C.out)⁻¹ • v) :=
      funext fun C => hvD C
    rw [this]
    exact mem_image_of_mem _ (mem_univ v)
  have hEcard : n - m * {v | φ' v ≠ ψ v}.ncard ≤ (E.ncard : ℝ) := by
    have h1 := Set.ncard_le_ncard hEc
    have h2 := Set.ncard_iUnion_le_of_fintype fun C : G ⧸ H => C.out • {v | φ' v ≠ ψ v}
    simp only [Set.ncard_smul_set, Finset.sum_const, card_univ, smul_eq_mul] at h2
    have h3 := Set.ncard_add_ncard_compl E
    have : (Eᶜ.ncard : ℕ) ≤ m * {v | φ' v ≠ ψ v}.ncard := h1.trans h2
    have h4 : (E.ncard : ℝ) + (Eᶜ.ncard : ℝ) = n := by rw [hndef]; exact_mod_cast h3
    have h5 : (Eᶜ.ncard : ℝ) ≤ m * {v | φ' v ≠ ψ v}.ncard := by exact_mod_cast this
    linarith
  have hTW : T ⊆ W := fun x hx => mem_insert_of_mem (mem_union_left _ hx)
  have hfreq := ncard_pattern_le _ _ hε₀.le (hsmall T hTW)
    (fun a => (fun C : G ⧸ H => fiberValue (H := H) p hp (a ⟨C.out, hT C⟩)) ∈ R)
  have hset : {v | (fun a : T → (liftPartition (H := H) (fiberPartition p hp)).ι =>
      (fun C : G ⧸ H => fiberValue (H := H) p hp (a ⟨C.out, hT C⟩)) ∈ R)
        (restrictPattern T (nameOn φ v))} = E := Set.ext fun v => Iff.rfl
  rw [hset, map_fiber_restrict_apply] at hfreq
  have hmeasE := measure_coinduced_mem_finset hact μ p hp hν R
  have hEup : (E.ncard : ℝ) ≤ (R.card * (d⁻¹) ^ m + K * ε₀) * n := by
    refine hfreq.trans ?_
    rw [← hndef]
    refine mul_le_mul_of_nonneg_right (add_le_add (le_of_eq ?_) ?_) hn.le
    · exact hmeasE
    · exact mul_le_mul_of_nonneg_right (hcardW T hTW) hε₀.le
  have hRm : (R.card : ℝ) * (d⁻¹) ^ m ≤ 1 - θ := by
    rw [hθdef, sub_sub_cancel, inv_pow, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hRcard hdm.le
  have hsum : ∑ s ∈ S, ({v | φ' (s • v) ≠ s • φ' v}.ncard : ℝ) ≤ S.card * (K * ε₀ * n) := by
    calc ∑ s ∈ S, ({v | φ' (s • v) ≠ s • φ' v}.ncard : ℝ) ≤ ∑ _s ∈ S, K * ε₀ * n :=
          Finset.sum_le_sum hA
      _ = S.card * (K * ε₀ * n) := by rw [Finset.sum_const, nsmul_eq_mul]
  set Dn : ℝ := ({v | φ' v ≠ ψ v}.ncard : ℝ)
  have h0 : θ * n ≤ m * Dn + K * ε₀ * n := by nlinarith
  have e1 : κ * (θ * n) ≤ κ * (m * Dn + K * ε₀ * n) := mul_le_mul_of_nonneg_left h0 hκ.le
  have e2 : (m : ℝ) * (κ * Dn) ≤ m * (2 * (S.card * (K * ε₀ * n))) :=
    mul_le_mul_of_nonneg_left (hrep.trans (by linarith)) (Nat.cast_nonneg _)
  have e3 : n * (K * ε₀ * (κ + 2 * m * S.card)) = n * (κ * θ / 2) := by rw [key]
  have e4 : 0 < n * (κ * θ) := by positivity
  nlinarith

end B0195
