module

public import B0175.Entropy.ProductLowerBound

@[expose] public section

namespace B0175

open Filter Topology MeasureTheory

variable {G A : Type*} [Group G] [AddCommGroup A] {d : ℕ}

theorem coset_eq_of_smul_eq {L N : Subgroup G} [N.Normal] {W : Finset G}
    {t : Finset (G ⧸ L)} (ht : ∀ w ∈ W, (w : G ⧸ L) ∈ t)
    (h : ∀ a ∈ t, ∀ b ∈ t, a ≠ b → a.out⁻¹ * b.out ∉ L ⊔ N) {v : G ⧸ N} {w w' : W} {l : L}
    (hl : (l : G) • (((w : G) : G ⧸ L).out⁻¹ • v) = ((w' : G) : G ⧸ L).out⁻¹ • v) :
    ((w : G) : G ⧸ L) = ((w' : G) : G ⧸ L) := by
  by_contra hne
  exact smul_ne_of_not_mem_sup (h _ (ht _ w.2) _ (ht _ w'.2) hne) v l hl

theorem mem_overlapPairs_of_smul_eq {L N : Subgroup G} [Fintype (G ⧸ N)] {W : Finset G}
    {v v' : G ⧸ N} {w w' : W} {l : L}
    (hl : (l : G) • (((w : G) : G ⧸ L).out⁻¹ • v) = ((w' : G) : G ⧸ L).out⁻¹ • v') :
    (v, v') ∈ overlapPairs L N W := by
  classical
  unfold overlapPairs
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, w.2, w', w'.2, l, hl⟩

open Classical in
noncomputable def overlapPairsUpTo (L : ℕ → Subgroup G) (N : Subgroup G) [Finite (G ⧸ N)]
    (W : Finset G) (K : ℕ) : Finset ((G ⧸ N) × (G ⧸ N)) :=
  letI := Fintype.ofFinite (G ⧸ N)
  Finset.univ.biUnion fun k : Fin K => overlapPairs (L k) N W

theorem not_smul_eq_of_not_mem_overlapPairsUpTo {L : ℕ → Subgroup G} {N : Subgroup G}
    [Finite (G ⧸ N)] {W : Finset G} {K : ℕ} {v v' : G ⧸ N}
    (h : (v, v') ∉ overlapPairsUpTo L N W K) (k : Fin K) (w w' : W) (l : L k) :
    (l : G) • (((w : G) : G ⧸ L k).out⁻¹ • v) ≠ ((w' : G) : G ⧸ L k).out⁻¹ • v' := by
  classical
  let := Fintype.ofFinite (G ⧸ N)
  intro hl
  apply h
  unfold overlapPairsUpTo
  exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, mem_overlapPairs_of_smul_eq hl⟩

theorem card_overlapPairsUpTo_le (L : ℕ → Subgroup G) (N : Subgroup G) [N.Normal]
    [Finite (G ⧸ N)] (W : Finset G) (K : ℕ) :
    (overlapPairsUpTo L N W K).card ≤
      ∑ k : Fin K, N.index * (W.card * (W.card * (N.subgroupOf (L k)).index)) := by
  classical
  let := Fintype.ofFinite (G ⧸ N)
  unfold overlapPairsUpTo
  refine (Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin K)))
    (t := fun k : Fin K => overlapPairs (L k) N W)).trans (Finset.sum_le_sum fun k _ => ?_)
  have h := card_overlapPairs_le (L := L k) (N := N) W
  rwa [Fintype.card_eq_nat_card] at h

theorem overlap_bound_eq {n o i w : ℕ} (h : o * i = n) (hn : n ≠ 0) :
    ((n * (w * (w * i)) : ℕ) : ℝ) / (n : ℝ) ^ 2 = (w : ℝ) ^ 2 / o := by
  subst h
  have ho : (o : ℝ) ≠ 0 := by exact_mod_cast left_ne_zero_of_mul hn
  have hi : (i : ℝ) ≠ 0 := by exact_mod_cast right_ne_zero_of_mul hn
  push_cast
  field_simp

section Single

variable (hd : 0 < d) {L : ℕ → Subgroup G} {Y : ∀ k, AddSubgroup (L k → Fin d → A)}
  (hY : ∀ k, ∀ l₀ : L k, ∀ y ∈ Y k, (fun l => y (l₀ * l)) ∈ Y k)
  {C : ∀ k, AddSubgroup (L k → Fin d → A)} {N : Subgroup G} [N.Normal]
  (hCinv : ∀ k, ∀ l₀ : L k, ∀ y ∈ C k, (fun l => y (l₀ * l)) ∈ C k)
  (hCper : ∀ k, ∀ y ∈ C k, ∀ m : L k, (m : G) ∈ N → ∀ l, y (m * l) = y l)
  (W : Finset G) {K r : ℕ} (hK : K ≤ r)
  (hpat : ∀ k : Fin K,
    (fun y : L k → Fin d → A => fun f : offsetSet (L k) W => y f) '' (C k : Set _) =
      (fun y : L k → Fin d → A => fun f : offsetSet (L k) W => y f) '' (Y k : Set _))

include hd hY hCinv hCper hK hpat in
theorem image_namePatternMap_blockMicrostates (v : G ⧸ N)
    (hsep : ∀ k : Fin K, ∀ (w w' : W) (l : L k),
      (l : G) • (((w : G) : G ⧸ L k).out⁻¹ • v) = ((w' : G) : G ⧸ L k).out⁻¹ • v →
        ((w : G) : G ⧸ L k) = ((w' : G) : G ⧸ L k)) :
    namePatternMap W K v '' (blockMicrostates d L C N r : Set (G ⧸ N → ℕ → A)) =
      patternMap W K '' (productSubshift d L Y : Set (G → ℕ → A)) := by
  have h := image_jointPattern (J := Unit) hd hY hCinv hCper W hK (fun _ => v)
    (fun k _ _ w w' l hl => ⟨rfl, hsep k w w' l hl⟩) hpat
  have e : (namePatternMap W K v : (G ⧸ N → ℕ → A) → W → Fin K → A) =
      (fun π : Unit × W → Fin K → A => fun w => π ((), w)) ∘
        (fun φ : G ⧸ N → ℕ → A => fun (p : Unit × W) (t : Fin K) =>
          φ ((p.2 : G)⁻¹ • v) (t : ℕ)) := rfl
  rw [e, Set.image_comp, h]
  ext π
  constructor
  · rintro ⟨π', hπ', rfl⟩
    exact hπ' ()
  · intro hπ
    exact ⟨fun p => π p.2, fun _ => hπ, rfl⟩

include hd hY hCinv hCper hK hpat in
theorem image_pairNamePatternMap_blockMicrostates (v v' : G ⧸ N)
    (hsep : ∀ k : Fin K, ∀ (b b' : Bool) (w w' : W) (l : L k),
      (l : G) • (((w : G) : G ⧸ L k).out⁻¹ • cond b v' v) =
          ((w' : G) : G ⧸ L k).out⁻¹ • cond b' v' v →
        b = b' ∧ ((w : G) : G ⧸ L k) = ((w' : G) : G ⧸ L k)) :
    (fun φ => (namePatternMap W K v φ, namePatternMap W K v' φ)) ''
        (blockMicrostates d L C N r : Set (G ⧸ N → ℕ → A)) =
      (patternMap W K '' (productSubshift d L Y : Set (G → ℕ → A))) ×ˢ
        (patternMap W K '' (productSubshift d L Y : Set (G → ℕ → A))) := by
  have h := image_jointPattern (J := Bool) hd hY hCinv hCper W hK (fun b => cond b v' v)
    hsep hpat
  have e : (fun φ : G ⧸ N → ℕ → A => (namePatternMap W K v φ, namePatternMap W K v' φ)) =
      (fun π : Bool × W → Fin K → A => ((fun w => π (false, w)), fun w => π (true, w))) ∘
        (fun φ : G ⧸ N → ℕ → A => fun (p : Bool × W) (t : Fin K) =>
          φ ((p.2 : G)⁻¹ • cond p.1 v' v) (t : ℕ)) := rfl
  rw [e, Set.image_comp, h]
  ext ⟨s, s'⟩
  constructor
  · rintro ⟨π, hπ, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨hπ false, hπ true⟩
  · rintro ⟨hs, hs'⟩
    refine ⟨fun p => cond p.1 (s' p.2) (s p.2), fun b => ?_, rfl⟩
    cases b
    · exact hs
    · exact hs'

end Single

section Lower

variable [Fintype A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [MeasurableAdd A] (hd : 0 < d) {L : ℕ → Subgroup G} [∀ k, Infinite (G ⧸ L k)]
  {Y : ∀ k, AddSubgroup (L k → Fin d → A)}
  (hY : ∀ k, ∀ l₀ : L k, ∀ y ∈ Y k, (fun l => y (l₀ * l)) ∈ Y k)
  {c : ℕ → Subgroup G} [∀ j, (c j).Normal] [∀ j, (c j).FiniteIndex]
  (hsep : ∀ k, ∀ g ∉ L k, ∀ᶠ j in atTop, g ∉ L k ⊔ c j)
  (C : ℕ → ∀ k, AddSubgroup (L k → Fin d → A))
  (hCinv : ∀ j k, ∀ l₀ : L k, ∀ y ∈ C j k, (fun l => y (l₀ * l)) ∈ C j k)
  (hCper : ∀ j k, ∀ y ∈ C j k, ∀ m : L k, (m : G) ∈ c j → ∀ l, y (m * l) = y l)
  (hpat : ∀ k (F : Finset (L k)), ∀ᶠ j in atTop,
    (fun y : L k → Fin d → A => fun f : F => y f) '' (C j k : Set _) =
      (fun y : L k → Fin d → A => fun f : F => y f) '' (Y k : Set _))
  {μ : Measure (G → ℕ → A)} [IsProbabilityMeasure μ]
  (hμX : μ (productSubshift d L Y : Set (G → ℕ → A)) = 1)
  (hinv : ∀ y ∈ productSubshift d L Y, μ.map (· + y) = μ) (γ : ℕ → ℝ)
  (hγ : ∀ k, Tendsto (fun j => Real.log (Nat.card (C j k)) / ((c j).subgroupOf (L k)).index)
    atTop (𝓝 (γ k)))

include hd hY hsep hCinv hCper hpat hμX hinv hγ in
theorem sum_le_iInf_coordinateSoficMeasureEntropy_productSubshift (K : ℕ) :
    ((∑ k : Fin K, γ k : ℝ) : EReal) ≤ ⨅ (K' : ℕ) (h : K * d ≤ K') (W : Finset G) (δ : ℝ)
      (_ : 0 < δ), limsup (fun j => ENNReal.log (Nat.card (restrictCoordinates h ''
        measureMicrostates (μ.map (firstCoordinates K')) (c j) W δ)) /
          ((c j).index : EReal)) atTop := by
  classical
  have horb := fun k => tendsto_card_orbits (L := L k) (c := c) (hsep k)
  have hn : Tendsto (fun j => (c j).index) atTop atTop := by
    refine tendsto_atTop_mono (fun j => ?_) (horb 0)
    have h := card_orbits_mul_index (L := L 0) (N := c j)
    have h0 : (c j).index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
    rw [← h] at h0 ⊢
    exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (right_ne_zero_of_mul h0))
  have hcos : ∀ (K' : ℕ) (W : Finset G), ∀ᶠ j in atTop, ∀ k : Fin K',
      ∀ a ∈ W.image (fun w : G => (w : G ⧸ L k)), ∀ b ∈ W.image (fun w : G => (w : G ⧸ L k)),
        a ≠ b → a.out⁻¹ * b.out ∉ L k ⊔ c j := fun K' W =>
    eventually_all.mpr fun k => eventually_not_mem_sup (hsep k) _
  have hW : ∀ (k : ℕ) (W : Finset G), ∀ w ∈ W, (w : G ⧸ L k) ∈
      W.image (fun w : G => (w : G ⧸ L k)) := fun k W w hw => Finset.mem_image_of_mem _ hw
  have hpat' : ∀ (K' : ℕ) (W : Finset G), ∀ᶠ j in atTop, ∀ k : Fin K',
      (fun y : L k → Fin d → A => fun f : offsetSet (L k) W => y f) '' (C j k : Set _) =
        (fun y : L k → Fin d → A => fun f : offsetSet (L k) W => y f) '' (Y k : Set _) :=
    fun K' W => eventually_all.mpr fun k => hpat k (offsetSet (L k) W)
  refine le_iInf_coordinateSoficMeasureEntropy hμX hinv hn
    (fun j => blockMicrostates d L (C j) (c j) j)
    (fun j => finite_blockMicrostates hd L (C j) (c j) j) ?_ ?_ (K * d)
    (fun j => ∑ k : Fin K, Real.log (Nat.card (C j k)) / ((c j).subgroupOf (L k)).index)
    (tendsto_finsetSum Finset.univ fun k _ => hγ k) ?_
  · intro K' W
    filter_upwards [eventually_ge_atTop K', hcos K' W, hpat' K' W] with j hj1 hj2 hj3
    intro v
    exact image_namePatternMap_blockMicrostates hd hY (hCinv j) (hCper j) W hj1 hj3 v
      fun k w w' l hl => coset_eq_of_smul_eq (hW k W) (hj2 k) hl
  · intro K' W
    refine ⟨fun j => overlapPairsUpTo L (c j) W K', ?_, ?_⟩
    · have hbound : ∀ j, ((overlapPairsUpTo L (c j) W K').card : ℝ) / ((c j).index : ℝ) ^ 2 ≤
          ∑ k : Fin K', (W.card : ℝ) ^ 2 /
            Nat.card (MulAction.orbitRel.Quotient (L k) (G ⧸ c j)) := by
        intro j
        have hn0 : (c j).index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
        have hnpos : (0 : ℝ) < ((c j).index : ℝ) ^ 2 :=
          pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)) 2
        rw [div_le_iff₀ hnpos]
        have h1 := card_overlapPairsUpTo_le L (c j) W K'
        calc ((overlapPairsUpTo L (c j) W K').card : ℝ)
            ≤ ∑ k : Fin K', (((c j).index * (W.card * (W.card *
                ((c j).subgroupOf (L k)).index)) : ℕ) : ℝ) := by exact_mod_cast h1
          _ = ∑ k : Fin K', (W.card : ℝ) ^ 2 /
                Nat.card (MulAction.orbitRel.Quotient (L k) (G ⧸ c j)) *
                  ((c j).index : ℝ) ^ 2 := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [← overlap_bound_eq (card_orbits_mul_index (L := L k) (N := c j)) hn0,
                div_mul_cancel₀ _ hnpos.ne']
          _ = _ := by rw [Finset.sum_mul]
      have hlim : Tendsto (fun j => ∑ k : Fin K', (W.card : ℝ) ^ 2 /
          Nat.card (MulAction.orbitRel.Quotient (L k) (G ⧸ c j))) atTop (𝓝 0) := by
        have h := tendsto_finsetSum (Finset.univ : Finset (Fin K')) fun k _ =>
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (W.card : ℝ) ^ 2) atTop (𝓝 _)).div_atTop
            (tendsto_natCast_atTop_atTop.comp (horb k))
        simp only [Finset.sum_const_zero] at h
        exact h
      exact squeeze_zero (fun j => by positivity) hbound hlim
    · filter_upwards [eventually_ge_atTop K', hcos K' W, hpat' K' W] with j hj1 hj2 hj3
      intro v v' hvv'
      have hno := not_smul_eq_of_not_mem_overlapPairsUpTo hvv'
      refine image_pairNamePatternMap_blockMicrostates hd hY (hCinv j) (hCper j) W hj1 hj3 v v'
        fun k b b' w w' l hl => ?_
      cases b <;> cases b'
      · exact ⟨rfl, coset_eq_of_smul_eq (hW k W) (hj2 k) hl⟩
      · exact absurd hl (hno k w w' l)
      · have hl' : (l : G) • (((w : G) : G ⧸ L k).out⁻¹ • v') =
            ((w' : G) : G ⧸ L k).out⁻¹ • v := hl
        refine absurd ?_ (hno k w' w l⁻¹)
        rw [← hl', InvMemClass.coe_inv, inv_smul_smul]
      · exact ⟨rfl, coset_eq_of_smul_eq (hW k W) (hj2 k) hl⟩
  · filter_upwards [eventually_ge_atTop K] with j hj
    have h1 := prod_card_le_card_truncation hd L (C j) (c j) hj
    have hcardk : ∀ k : Fin K, Nat.card (exactMicrostates (c j)
        (coinduced (L k) (C j k : Set (L k → Fin d → A)))) =
          Nat.card (C j k) ^ Nat.card (MulAction.orbitRel.Quotient (L k) (G ⧸ c j)) := by
      intro k
      rw [card_exactMicrostates_coinduced fun l₀ y hy => hCinv j k l₀ y hy]
      congr 1
      have e : periodicPoints (L k) (c j) (C j k : Set (L k → Fin d → A)) =
          (C j k : Set (L k → Fin d → A)) :=
        Set.ext fun y => ⟨fun h => h.1, fun h => ⟨h, hCper j k y h⟩⟩
      rw [e]
      rfl
    have hpos : ∀ k : Fin K, (0 : ℝ) < Nat.card (exactMicrostates (c j)
        (coinduced (L k) (C j k : Set (L k → Fin d → A)))) := by
      intro k
      have : Nonempty (exactMicrostates (c j)
          (coinduced (L k) (C j k : Set (L k → Fin d → A)))) :=
        ⟨⟨0, (mem_exactMicrostates_coinduced_iff (L k) (c j) _ 0).mpr
          fun v => (C j k).zero_mem⟩⟩
      exact Nat.cast_pos.mpr Nat.card_pos
    have hprod : (0 : ℝ) < ∏ k : Fin K, (Nat.card (exactMicrostates (c j)
        (coinduced (L k) (C j k : Set (L k → Fin d → A)))) : ℝ) :=
      Finset.prod_pos fun k _ => hpos k
    have hlog : ∑ k : Fin K, (Nat.card (MulAction.orbitRel.Quotient (L k) (G ⧸ c j)) : ℝ) *
        Real.log (Nat.card (C j k)) ≤ Real.log (Nat.card (truncation (G ⧸ c j) (K * d) ''
          (blockMicrostates d L (C j) (c j) j : Set (G ⧸ c j → ℕ → A)))) := by
      have e : Real.log (∏ k : Fin K, (Nat.card (exactMicrostates (c j)
          (coinduced (L k) (C j k : Set (L k → Fin d → A)))) : ℝ)) =
          ∑ k : Fin K, (Nat.card (MulAction.orbitRel.Quotient (L k) (G ⧸ c j)) : ℝ) *
            Real.log (Nat.card (C j k)) := by
        rw [Real.log_prod (fun k _ => (hpos k).ne')]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hcardk k, Nat.cast_pow, Real.log_pow]
      rw [← e]
      exact Real.log_le_log hprod (by exact_mod_cast h1)
    have hn0 : (0 : ℝ) < (c j).index :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero)
    rw [le_div_iff₀ hn0, Finset.sum_mul]
    refine le_of_eq_of_le (Finset.sum_congr rfl fun k _ => ?_) hlog
    have h := card_orbits_mul_index (L := L k) (N := c j)
    have hi : (((c j).subgroupOf (L k)).index : ℝ) ≠ 0 := by
      have h0 : (c j).index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
      rw [← h] at h0
      exact_mod_cast right_ne_zero_of_mul h0
    rw [← h, Nat.cast_mul, mul_comm (Nat.card (MulAction.orbitRel.Quotient (L k) (G ⧸ c j)) : ℝ),
      ← mul_assoc, div_mul_cancel₀ _ hi, mul_comm]

include hd hY hsep hCinv hCper hpat hμX hinv hγ in
theorem sum_le_coordinateSoficMeasureEntropy_productSubshift (K : ℕ) :
    ((∑ k : Fin K, γ k : ℝ) : EReal) ≤ coordinateSoficMeasureEntropy μ c := by
  unfold coordinateSoficMeasureEntropy
  exact le_iSup_of_le (K * d) (sum_le_iInf_coordinateSoficMeasureEntropy_productSubshift hd hY
    hsep C hCinv hCper hpat hμX hinv γ hγ K)

include hd hY hsep hCinv hCper hpat hμX hinv hγ in
theorem sum_le_soficMeasureEntropy_productSubshift (K : ℕ) :
    ((∑ k : Fin K, γ k : ℝ) : EReal) ≤
      soficMeasureEntropy (μ.map (firstCoordinates (K * d))) c := by
  refine (sum_le_iInf_coordinateSoficMeasureEntropy_productSubshift hd hY hsep C hCinv hCper
    hpat hμX hinv γ hγ K).trans ?_
  refine (iInf_le _ (K * d)).trans ((iInf_le _ (le_refl (K * d))).trans (le_of_eq ?_))
  unfold soficMeasureEntropy
  simp only [restrictCoordinates_refl, Set.image_id]

include hd hY hsep hCinv hCper hpat hμX hinv hγ in
theorem tsum_le_coordinateSoficMeasureEntropy_productSubshift (hγ0 : ∀ k, 0 ≤ γ k) :
    ((∑' k, ENNReal.ofReal (γ k) : ENNReal) : EReal) ≤ coordinateSoficMeasureEntropy μ c := by
  have hmain := sum_le_coordinateSoficMeasureEntropy_productSubshift hd hY hsep C hCinv hCper
    hpat hμX hinv γ hγ
  have hx0 : (0 : EReal) ≤ coordinateSoficMeasureEntropy μ c := by
    have h := hmain 0
    simpa using h
  rw [← EReal.coe_toENNReal hx0, EReal.coe_ennreal_le_coe_ennreal_iff]
  refine ENNReal.tsum_le_of_sum_range_le fun K => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => hγ0 k, ← EReal.coe_ennreal_le_coe_ennreal_iff,
    EReal.coe_toENNReal hx0, EReal.coe_ennreal_ofReal,
    max_eq_left (Finset.sum_nonneg fun k _ => hγ0 k), Finset.sum_range]
  exact hmain K

end Lower

end B0175
