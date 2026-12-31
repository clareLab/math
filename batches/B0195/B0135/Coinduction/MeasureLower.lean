module

public import B0135.Coinduction.CosetPatterns
public import B0135.Entropy.Comparison

@[expose] public section

namespace B0135

open MulAction Filter MeasureTheory Finset

theorem abs_prod_sub_prod_le {ι : Type*} (s : Finset ι) (x y : ι → ℝ)
    (hx0 : ∀ i ∈ s, 0 ≤ x i) (hx1 : ∀ i ∈ s, x i ≤ 1) (hy0 : ∀ i ∈ s, 0 ≤ y i)
    (hy1 : ∀ i ∈ s, y i ≤ 1) : |∏ i ∈ s, x i - ∏ i ∈ s, y i| ≤ ∑ i ∈ s, |x i - y i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, sum_insert ha]
    have ih' := ih (fun i hi => hx0 i (mem_insert_of_mem hi))
      (fun i hi => hx1 i (mem_insert_of_mem hi)) (fun i hi => hy0 i (mem_insert_of_mem hi))
      (fun i hi => hy1 i (mem_insert_of_mem hi))
    have hP0 : 0 ≤ ∏ i ∈ s, x i := prod_nonneg fun i hi => hx0 i (mem_insert_of_mem hi)
    have hP1 : ∏ i ∈ s, x i ≤ 1 :=
      prod_le_one₀ (fun i hi => hx0 i (mem_insert_of_mem hi))
        (fun i hi => hx1 i (mem_insert_of_mem hi))
    have hya0 := hy0 a (mem_insert_self a s)
    have hya1 := hy1 a (mem_insert_self a s)
    have key : x a * ∏ i ∈ s, x i - y a * ∏ i ∈ s, y i =
        (x a - y a) * ∏ i ∈ s, x i + y a * (∏ i ∈ s, x i - ∏ i ∈ s, y i) := by ring
    rw [key]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hP0, abs_of_nonneg hya0]
    have h1 : |x a - y a| * ∏ i ∈ s, x i ≤ |x a - y a| :=
      mul_le_of_le_one_right (abs_nonneg _) hP1
    have h2 : y a * |∏ i ∈ s, x i - ∏ i ∈ s, y i| ≤ ∑ i ∈ s, |x i - y i| :=
      (mul_le_of_le_one_left (abs_nonneg _) hya1).trans ih'
    linarith

open Classical in
theorem ncard_le_two_mul_ncard {V B R : Type*} [Finite V] [Group R] [Fintype R]
    (act : R → Equiv.Perm V) (Q 𝒢 : Set (V → B)) (hQ : Q.Finite) (h𝒢 : 𝒢.Finite)
    (hgood : ∀ τ ∈ Q, Fintype.card R ≤ 2 * (univ.filter fun σ => τ ∘ act σ ∈ 𝒢).card) :
    Q.ncard ≤ 2 * 𝒢.ncard := by
  classical
  have hR : 0 < Fintype.card R := Fintype.card_pos
  set Qf := hQ.toFinset
  set Gf := h𝒢.toFinset
  have h1 : Fintype.card R * Qf.card ≤ 2 * ∑ τ ∈ Qf, (univ.filter fun σ => τ ∘ act σ ∈ 𝒢).card := by
    rw [mul_sum, mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun τ hτ => hgood τ ((Set.Finite.mem_toFinset hQ).1 hτ)
  have h2 : ∑ τ ∈ Qf, (univ.filter fun σ => τ ∘ act σ ∈ 𝒢).card ≤ Fintype.card R * Gf.card := by
    have hswap : ∑ τ ∈ Qf, (univ.filter fun σ => τ ∘ act σ ∈ 𝒢).card =
        ∑ σ : R, (Qf.filter fun τ => τ ∘ act σ ∈ 𝒢).card := by
      simp only [card_filter]
      exact sum_comm
    rw [hswap, ← card_univ, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun σ _ => ?_
    refine card_le_card_of_injOn (fun τ => τ ∘ act σ) (fun τ hτ => ?_) (fun τ _ τ' _ h => ?_)
    · exact (Set.Finite.mem_toFinset h𝒢).2 (mem_filter.1 hτ).2
    · funext x
      have := congrFun h ((act σ).symm x)
      simpa using this
  rw [Set.ncard_eq_toFinset_card Q hQ, Set.ncard_eq_toFinset_card 𝒢 h𝒢]
  have h3 : Fintype.card R * Qf.card ≤ Fintype.card R * (2 * Gf.card) := by
    calc Fintype.card R * Qf.card ≤ 2 * (Fintype.card R * Gf.card) := h1.trans
          (Nat.mul_le_mul_left 2 h2)
      _ = Fintype.card R * (2 * Gf.card) := by ring
  exact Nat.le_of_mul_le_mul_left h3 hR

variable {G : Type*} [Group G] {H : Subgroup G} {A : Type*}

theorem eventually_not_mem_sup {c : ℕ → Subgroup G} (hc : Antitone c)
    (hH : ⨅ j, (H ⊔ c j) = H) {g : G} (hg : g ∉ H) : ∀ᶠ j in atTop, g ∉ H ⊔ c j := by
  have : ∃ j₀, g ∉ H ⊔ c j₀ := by
    by_contra h
    push Not at h
    apply hg
    rw [← hH]
    exact Subgroup.mem_iInf.2 h
  obtain ⟨j₀, hj₀⟩ := this
  exact eventually_atTop.2 ⟨j₀, fun j hj hmem => hj₀ (sup_le_sup_left (hc hj) H hmem)⟩

theorem tendsto_card_orbits {c : ℕ → Subgroup G} (hc : IsResidualChain c)
    (hH : ⨅ j, (H ⊔ c j) = H) (hind : H.index = 0) :
    Tendsto (fun j => Nat.card (orbitRel.Quotient H (G ⧸ c j))) atTop atTop := by
  have hinf : Infinite (G ⧸ H) := by
    rw [Subgroup.index] at hind
    exact (Nat.card_eq_zero.1 hind).resolve_left (not_isEmpty_of_nonempty _)
  refine tendsto_atTop.2 fun M => ?_
  set e := Infinite.natEmbedding (G ⧸ H)
  set a : Fin M → G := fun k => (e k).out
  have hne : ∀ k l : Fin M, k ≠ l → (a k)⁻¹ * a l ∉ H := by
    intro k l hkl hmem
    apply hkl
    have : e k = e l := by
      rw [← Quotient.out_eq (e k), ← Quotient.out_eq (e l)]
      exact QuotientGroup.eq.2 hmem
    exact Fin.ext (e.injective this)
  have hev : ∀ᶠ j in atTop, ∀ p : Fin M × Fin M, p.1 ≠ p.2 → (a p.1)⁻¹ * a p.2 ∉ H ⊔ c j := by
    refine eventually_all.2 fun p => ?_
    by_cases hp : p.1 = p.2
    · exact Eventually.of_forall fun j h => absurd hp h
    · filter_upwards [eventually_not_mem_sup hc.2.2.1 hH (hne p.1 p.2 hp)] with j hj _
      exact hj
  filter_upwards [hev] with j hj
  have := hc.1 j
  have := hc.2.1 j
  have := finite_orbits H (c j)
  let f : Fin M → orbitRel.Quotient H (G ⧸ c j) := fun k =>
    Quotient.mk _ ((a k)⁻¹ • ((1 : G) : G ⧸ c j))
  have hf : Function.Injective f := by
    intro k l hkl
    by_contra hne'
    have hrel := Quotient.exact hkl
    obtain ⟨h, hh⟩ := hrel
    exact smul_ne_of_not_mem_sup H (c j) (hj (l, k) (Ne.symm hne')) _ h hh
  have := Nat.card_le_card_of_injective f hf
  simpa using this


section Level

variable (N : Subgroup G) [N.Normal] [N.FiniteIndex] [MeasurableSpace A]

omit [N.Normal] [N.FiniteIndex] [MeasurableSpace A] in
theorem frequencyOn_comp_eq [Fintype (G ⧸ N)] (σ : equivariantPerms H (G ⧸ N))
    (ψ : G ⧸ N → A) (W : Finset G) (b : W → A) :
    frequencyOn (ψ ∘ (σ : Equiv.Perm (G ⧸ N))) W b =
      ({v | ∀ C : cosetIndex H W, (σ : Equiv.Perm (G ⧸ N)) (basePoint H (C : G ⧸ H) v) ∈
        {s | nameOn (Γ := H) ψ s ∈ cosetPatternSet H W b C}}.ncard : ℝ) /
        Fintype.card (G ⧸ N) := by
  unfold frequencyOn
  rw [Nat.card_eq_fintype_card]
  congr 3
  ext v
  exact nameOn_comp_mem_cylinder_iff H σ.2 ψ W b v

theorem toReal_measure_le_one (μ : Measure (H → A)) [IsProbabilityMeasure μ]
    (s : Set (H → A)) : (μ s).toReal ≤ 1 := by
  have := ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := μ) (s := s))
  rwa [ENNReal.toReal_one] at this

theorem sum_sq_frequencyOn_comp_sub_le [Fintype (G ⧸ N)]
    [Fintype (equivariantPerms H (G ⧸ N))] (W : Finset G)
    (hsep : ∀ C ∈ cosetIndex H W, ∀ C' ∈ cosetIndex H W, C ≠ C' →
      (C.out)⁻¹ * C'.out ∉ H ⊔ N)
    (μ : Measure (H → A)) [IsProbabilityMeasure μ] (ψ : G ⧸ N → A) (b : W → A) :
    ∑ σ : equivariantPerms H (G ⧸ N),
      (frequencyOn (ψ ∘ (σ : Equiv.Perm (G ⧸ N))) W b -
        ∏ C ∈ cosetIndex H W, (μ (cosetPatternSet H W b C)).toReal) ^ 2 ≤
    Fintype.card (equivariantPerms H (G ⧸ N)) *
      ((∏ C ∈ cosetIndex H W,
          ({s | nameOn (Γ := H) ψ s ∈ cosetPatternSet H W b C}.ncard : ℝ) /
            Fintype.card (G ⧸ N) -
        ∏ C ∈ cosetIndex H W, (μ (cosetPatternSet H W b C)).toReal) ^ 2 +
        7 * (cosetIndex H W).card ^ 2 / Nat.card (orbitRel.Quotient H (G ⧸ N))) := by
  classical
  have hVne : Nonempty (G ⧸ N) := ⟨((1 : G) : G ⧸ N)⟩
  have hu : ∀ v : G ⧸ N, DistinctOrbits H
      (fun C : cosetIndex H W => basePoint H (C : G ⧸ H) v) :=
    distinctOrbits_basePoint H N hsep
  have hν0 : 0 ≤ ∏ C ∈ cosetIndex H W, (μ (cosetPatternSet H W b C)).toReal :=
    prod_nonneg fun C _ => ENNReal.toReal_nonneg
  have hν1 : ∏ C ∈ cosetIndex H W, (μ (cosetPatternSet H W b C)).toReal ≤ 1 :=
    prod_le_one₀ (fun C _ => ENNReal.toReal_nonneg) fun C _ => toReal_measure_le_one μ _
  have h₂ := ncard_not_distinctOrbits_le H N (κ := cosetIndex H W ⊕ cosetIndex H W)
  rw [Fintype.card_sum] at h₂
  have key := sum_sq_frequency_sub_le (Γ := H) (tuplesTransitive_quotient H N (cosetIndex H W))
    (tuplesTransitive_quotient H N (cosetIndex H W ⊕ cosetIndex H W))
    (fun v (C : cosetIndex H W) => basePoint H (C : G ⧸ H) v) hu
    (fun C : cosetIndex H W => {s | nameOn (Γ := H) ψ s ∈ cosetPatternSet H W b C})
    (ncard_not_distinctOrbits_le H N) h₂
    (ncard_bad_pairs_le H N (fun C : cosetIndex H W => (C : G ⧸ H).out) hu) hν0 hν1
  have hP : ∏ i : cosetIndex H W,
      (({s | nameOn (Γ := H) ψ s ∈ cosetPatternSet H W b i}.ncard : ℝ) /
        Fintype.card (G ⧸ N)) = ∏ C ∈ cosetIndex H W,
      (({s | nameOn (Γ := H) ψ s ∈ cosetPatternSet H W b C}.ncard : ℝ) /
        Fintype.card (G ⧸ N)) :=
    Finset.prod_coe_sort (cosetIndex H W) fun C =>
      (({s | nameOn (Γ := H) ψ s ∈ cosetPatternSet H W b C}.ncard : ℝ) /
        Fintype.card (G ⧸ N))
  beta_reduce at key
  rw [hP, Fintype.card_coe] at key
  simp only [frequencyOn_comp_eq]
  refine key.trans (le_of_eq ?_)
  push_cast
  ring

open Classical in
theorem two_mul_card_bad_le [Fintype A] [MeasurableSingletonClass A] [Fintype (G ⧸ N)]
    [Fintype (equivariantPerms H (G ⧸ N))] (W : Finset G)
    (hsep : ∀ C ∈ cosetIndex H W, ∀ C' ∈ cosetIndex H W, C ≠ C' →
      (C.out)⁻¹ * C'.out ∉ H ⊔ N)
    (μ : Measure (H → A)) [IsProbabilityMeasure μ] {ε ε' : ℝ} (hε : 0 < ε) (hε' : 0 < ε')
    (hsmall : (Fintype.card (W → A) : ℝ) *
      ((cosetIndex H W).card * Fintype.card (offsetWindow H W → A) * ε') ^ 2 ≤ ε ^ 2 / 4)
    (hlarge : (Fintype.card (W → A) : ℝ) *
      (7 * (cosetIndex H W).card ^ 2 / Nat.card (orbitRel.Quotient H (G ⧸ N))) ≤ ε ^ 2 / 4)
    {ψ : G ⧸ N → A}
    (hψ : ψ ∈ measureMicrostatesOn (Γ := H) (G ⧸ N) μ (offsetWindow H W) ε') :
    2 * (univ.filter fun σ : equivariantPerms H (G ⧸ N) =>
      ψ ∘ (σ : Equiv.Perm (G ⧸ N)) ∉
        measureMicrostatesOn (G ⧸ N) (coinducedShiftMeasure H μ) W ε).card ≤
      Fintype.card (equivariantPerms H (G ⧸ N)) := by
  classical
  set NR : ℝ := (((Fintype.card (equivariantPerms H (G ⧸ N)) : ℕ)) : ℝ) with hNR
  set r : ℝ := ((((cosetIndex H W).card : ℕ)) : ℝ) with hr
  set M : ℝ := (((Fintype.card (offsetWindow H W → A) : ℕ)) : ℝ) with hM
  set o : ℝ := (((Nat.card (orbitRel.Quotient H (G ⧸ N)) : ℕ)) : ℝ) with ho
  have hNR0 : 0 ≤ NR := Nat.cast_nonneg _
  have hp : ∀ (b : W → A) (C : G ⧸ H),
      |({s | nameOn (Γ := H) ψ s ∈ cosetPatternSet H W b C}.ncard : ℝ) /
          Fintype.card (G ⧸ N) - (μ (cosetPatternSet H W b C)).toReal| ≤ M * ε' := by
    intro b C
    have h := abs_frequency_sub_measure_le μ (offsetWindow H W) ε' hψ
      (consistentPatterns H W b C)
    rw [preimage_consistentPatterns, Nat.card_eq_fintype_card] at h
    have hset : {v | restrictPattern (offsetWindow H W) (nameOn (Γ := H) ψ v) ∈
        consistentPatterns H W b C} = {s | nameOn (Γ := H) ψ s ∈ cosetPatternSet H W b C} := by
      ext s
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← preimage_consistentPatterns]
      rfl
    rw [hset] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hε'.le)
    rw [hM]
    exact_mod_cast card_le_univ _
  have hdiff : ∀ b : W → A,
      (∏ C ∈ cosetIndex H W,
          ({s | nameOn (Γ := H) ψ s ∈ cosetPatternSet H W b C}.ncard : ℝ) /
            Fintype.card (G ⧸ N) -
        ∏ C ∈ cosetIndex H W, (μ (cosetPatternSet H W b C)).toReal) ^ 2 ≤ (r * M * ε') ^ 2 := by
    intro b
    have hV : (0 : ℝ) < Fintype.card (G ⧸ N) := by
      have : Nonempty (G ⧸ N) := ⟨((1 : G) : G ⧸ N)⟩
      exact_mod_cast Fintype.card_pos
    have habs := abs_prod_sub_prod_le (cosetIndex H W)
      (fun C => ({s | nameOn (Γ := H) ψ s ∈ cosetPatternSet H W b C}.ncard : ℝ) /
        Fintype.card (G ⧸ N)) (fun C => (μ (cosetPatternSet H W b C)).toReal)
      (fun C _ => by positivity)
      (fun C _ => by
        rw [div_le_one hV]
        exact_mod_cast (Set.ncard_le_ncard (Set.subset_univ _)).trans
          (by rw [Set.ncard_univ, Nat.card_eq_fintype_card]))
      (fun C _ => ENNReal.toReal_nonneg) (fun C _ => toReal_measure_le_one μ _)
    have hsum : ∑ C ∈ cosetIndex H W,
        |({s | nameOn (Γ := H) ψ s ∈ cosetPatternSet H W b C}.ncard : ℝ) /
          Fintype.card (G ⧸ N) - (μ (cosetPatternSet H W b C)).toReal| ≤ r * M * ε' := by
      calc _ ≤ ∑ _C ∈ cosetIndex H W, M * ε' := sum_le_sum fun C _ => hp b C
        _ = r * M * ε' := by rw [sum_const, nsmul_eq_mul, hr]; ring
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (habs.trans hsum) 2
  have hcheb : ∀ b : W → A,
      ((univ.filter fun σ : equivariantPerms H (G ⧸ N) =>
        ¬ |frequencyOn (ψ ∘ (σ : Equiv.Perm (G ⧸ N))) W b -
          (coinducedShiftMeasure H μ (cylinder W b)).toReal| < ε).card : ℝ) * ε ^ 2 ≤
        NR * ((r * M * ε') ^ 2 + 7 * r ^ 2 / o) := by
    intro b
    have hν : (coinducedShiftMeasure H μ (cylinder W b)).toReal =
        ∏ C ∈ cosetIndex H W, (μ (cosetPatternSet H W b C)).toReal := by
      rw [coinducedShiftMeasure_cylinder_eq_prod, ENNReal.toReal_prod]
    rw [hν]
    have hS := sum_sq_frequencyOn_comp_sub_le N W hsep μ ψ b
    calc ((univ.filter fun σ : equivariantPerms H (G ⧸ N) =>
          ¬ |frequencyOn (ψ ∘ (σ : Equiv.Perm (G ⧸ N))) W b -
            ∏ C ∈ cosetIndex H W, (μ (cosetPatternSet H W b C)).toReal| < ε).card : ℝ) * ε ^ 2
        = ∑ σ ∈ univ.filter (fun σ : equivariantPerms H (G ⧸ N) =>
          ¬ |frequencyOn (ψ ∘ (σ : Equiv.Perm (G ⧸ N))) W b -
            ∏ C ∈ cosetIndex H W, (μ (cosetPatternSet H W b C)).toReal| < ε), ε ^ 2 := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ σ ∈ univ.filter (fun σ : equivariantPerms H (G ⧸ N) =>
          ¬ |frequencyOn (ψ ∘ (σ : Equiv.Perm (G ⧸ N))) W b -
            ∏ C ∈ cosetIndex H W, (μ (cosetPatternSet H W b C)).toReal| < ε),
            (frequencyOn (ψ ∘ (σ : Equiv.Perm (G ⧸ N))) W b -
              ∏ C ∈ cosetIndex H W, (μ (cosetPatternSet H W b C)).toReal) ^ 2 := by
          refine sum_le_sum fun σ hσ => ?_
          have h := not_lt.1 (mem_filter.1 hσ).2
          rw [← sq_abs (frequencyOn _ W b - _)]
          exact pow_le_pow_left₀ hε.le h 2
      _ ≤ ∑ σ : equivariantPerms H (G ⧸ N),
            (frequencyOn (ψ ∘ (σ : Equiv.Perm (G ⧸ N))) W b -
              ∏ C ∈ cosetIndex H W, (μ (cosetPatternSet H W b C)).toReal) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
      _ ≤ NR * ((r * M * ε') ^ 2 + 7 * r ^ 2 / o) := by
          refine hS.trans (mul_le_mul_of_nonneg_left ?_ hNR0)
          rw [hr, ho]
          linarith [hdiff b]
  have hsub : univ.filter (fun σ : equivariantPerms H (G ⧸ N) =>
      ψ ∘ (σ : Equiv.Perm (G ⧸ N)) ∉ measureMicrostatesOn (G ⧸ N) (coinducedShiftMeasure H μ) W ε) ⊆
      univ.biUnion fun b : W → A => univ.filter fun σ : equivariantPerms H (G ⧸ N) =>
        ¬ |frequencyOn (ψ ∘ (σ : Equiv.Perm (G ⧸ N))) W b -
          (coinducedShiftMeasure H μ (cylinder W b)).toReal| < ε := by
    intro σ hσ
    simp only [mem_filter, mem_univ, true_and, measureMicrostatesOn, Set.mem_ofPred_eq,
      not_forall] at hσ
    obtain ⟨b, hb⟩ := hσ
    exact mem_biUnion.2 ⟨b, mem_univ _, mem_filter.2 ⟨mem_univ _, hb⟩⟩
  have hK : ((univ.filter fun σ : equivariantPerms H (G ⧸ N) =>
      ψ ∘ (σ : Equiv.Perm (G ⧸ N)) ∉
        measureMicrostatesOn (G ⧸ N) (coinducedShiftMeasure H μ) W ε).card : ℝ) * ε ^ 2 ≤
      NR * (ε ^ 2 / 2) := by
    calc _ ≤ ((univ.biUnion fun b : W → A => univ.filter fun σ : equivariantPerms H (G ⧸ N) =>
          ¬ |frequencyOn (ψ ∘ (σ : Equiv.Perm (G ⧸ N))) W b -
            (coinducedShiftMeasure H μ (cylinder W b)).toReal| < ε).card : ℝ) * ε ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact_mod_cast card_le_card hsub
      _ ≤ (∑ b : W → A, ((univ.filter fun σ : equivariantPerms H (G ⧸ N) =>
          ¬ |frequencyOn (ψ ∘ (σ : Equiv.Perm (G ⧸ N))) W b -
            (coinducedShiftMeasure H μ (cylinder W b)).toReal| < ε).card : ℝ)) * ε ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact_mod_cast card_biUnion_le
      _ = ∑ b : W → A, ((univ.filter fun σ : equivariantPerms H (G ⧸ N) =>
          ¬ |frequencyOn (ψ ∘ (σ : Equiv.Perm (G ⧸ N))) W b -
            (coinducedShiftMeasure H μ (cylinder W b)).toReal| < ε).card : ℝ) * ε ^ 2 := by
          rw [sum_mul]
      _ ≤ ∑ _b : W → A, NR * ((r * M * ε') ^ 2 + 7 * r ^ 2 / o) :=
          sum_le_sum fun b _ => hcheb b
      _ = NR * ((Fintype.card (W → A) : ℝ) * (r * M * ε') ^ 2 +
            (Fintype.card (W → A) : ℝ) * (7 * r ^ 2 / o)) := by
          rw [sum_const, card_univ, nsmul_eq_mul]
          ring
      _ ≤ NR * (ε ^ 2 / 4 + ε ^ 2 / 4) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hNR0
          · rw [hr, hM]
            exact hsmall
          · rw [hr, ho]
            exact hlarge
      _ = NR * (ε ^ 2 / 2) := by ring
  have hε2 : 0 < ε ^ 2 := by positivity
  have : ((univ.filter fun σ : equivariantPerms H (G ⧸ N) =>
      ψ ∘ (σ : Equiv.Perm (G ⧸ N)) ∉
        measureMicrostatesOn (G ⧸ N) (coinducedShiftMeasure H μ) W ε).card : ℝ) * 2 ≤ NR := by
    nlinarith
  have h2 : ((2 * (univ.filter fun σ : equivariantPerms H (G ⧸ N) =>
      ψ ∘ (σ : Equiv.Perm (G ⧸ N)) ∉
        measureMicrostatesOn (G ⧸ N) (coinducedShiftMeasure H μ) W ε).card : ℕ) : ℝ) ≤ NR := by
    push_cast
    linarith
  rw [hNR] at h2
  exact_mod_cast h2

end Level

theorem relMeasureEntropyOn_le_coinducedShiftMeasure [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {c : ℕ → Subgroup G} (hc : IsResidualChain c)
    (hH : ⨅ j, (H ⊔ c j) = H) (hind : H.index = 0) (μ : Measure (H → A))
    [IsProbabilityMeasure μ] {A' : Type*} (q : A → A') :
    relMeasureEntropyOn (Γ := H) (fun j => G ⧸ c j) μ q ≤
      relMeasureEntropyOn (fun j => G ⧸ c j) (coinducedShiftMeasure H μ) q := by
  classical
  apply relMeasureEntropyOn_le_relMeasureEntropyOn_of_add
  intro W ε hε η hη
  set K : ℝ := (((Fintype.card (W → A) : ℕ)) : ℝ) with hK
  set r : ℝ := ((((cosetIndex H W).card : ℕ)) : ℝ) with hr
  set M : ℝ := (((Fintype.card (offsetWindow H W → A) : ℕ)) : ℝ) with hM
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have hr0 : 0 ≤ r := Nat.cast_nonneg _
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  set ε' : ℝ := ε / (2 * (K + 1) * (r + 1) * (M + 1)) with hε'_def
  have hε' : 0 < ε' := by positivity
  refine ⟨offsetWindow H W, ε', hε', ?_⟩
  have hsmall : K * (r * M * ε') ^ 2 ≤ ε ^ 2 / 4 := by
    have h1 : r * M * ε' ≤ ε / (2 * (K + 1)) := by
      rw [hε'_def, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have : r * M ≤ (r + 1) * (M + 1) := by nlinarith
      have h2 : r * M * ε * (2 * (K + 1)) ≤ (r + 1) * (M + 1) * ε * (2 * (K + 1)) := by
        have : 0 ≤ ε * (2 * (K + 1)) := by positivity
        nlinarith
      nlinarith
    have h3 : (r * M * ε') ^ 2 ≤ (ε / (2 * (K + 1))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have h4 : K * (ε / (2 * (K + 1))) ^ 2 ≤ ε ^ 2 / 4 := by
      rw [div_pow, mul_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [sq_nonneg (K - 1), sq_nonneg ε, mul_nonneg hK0 (sq_nonneg ε)]
    calc K * (r * M * ε') ^ 2 ≤ K * (ε / (2 * (K + 1))) ^ 2 :=
          mul_le_mul_of_nonneg_left h3 hK0
      _ ≤ ε ^ 2 / 4 := h4
  set B : ℝ := 28 * K * r ^ 2 / ε ^ 2 + Real.log 2 / η + 1 with hB
  have hev1 : ∀ᶠ j in atTop, B ≤ Nat.card (orbitRel.Quotient H (G ⧸ c j)) := by
    have := (tendsto_card_orbits hc hH hind).eventually_ge_atTop ⌈B⌉₊
    filter_upwards [this] with j hj
    exact (Nat.le_ceil B).trans (by exact_mod_cast hj)
  have hev2 : ∀ᶠ j in atTop, ∀ C ∈ cosetIndex H W, ∀ C' ∈ cosetIndex H W, C ≠ C' →
      (C.out)⁻¹ * C'.out ∉ H ⊔ c j := by
    refine (eventually_all_finset _).2 fun C _ => (eventually_all_finset _).2 fun C' _ => ?_
    by_cases hCC : C = C'
    · exact Eventually.of_forall fun j h => absurd hCC h
    · have hnot : (C.out)⁻¹ * C'.out ∉ H := by
        intro hmem
        apply hCC
        rw [← Quotient.out_eq C, ← Quotient.out_eq C']
        exact QuotientGroup.eq.2 hmem
      filter_upwards [eventually_not_mem_sup hc.2.2.1 hH hnot] with j hj _
      exact hj
  filter_upwards [hev1, hev2] with j hoj hsepj
  have := hc.1 j
  have := hc.2.1 j
  have := finite_orbits H (c j)
  have := finite_quotient_subgroupOf H (c j)
  let : Fintype (G ⧸ c j) := Fintype.ofFinite _
  let : Fintype (equivariantPerms H (G ⧸ c j)) := Fintype.ofFinite _
  have ho : (0 : ℝ) < Nat.card (orbitRel.Quotient H (G ⧸ c j)) := by
    have : Nonempty (orbitRel.Quotient H (G ⧸ c j)) := ⟨Quotient.mk _ ((1 : G) : G ⧸ c j)⟩
    exact_mod_cast Nat.card_pos
  have hlarge : K * (7 * r ^ 2 / Nat.card (orbitRel.Quotient H (G ⧸ c j))) ≤ ε ^ 2 / 4 := by
    have hε2 : 0 < ε ^ 2 := by positivity
    have hlb : 28 * K * r ^ 2 / ε ^ 2 ≤ Nat.card (orbitRel.Quotient H (G ⧸ c j)) := by
      have : 0 ≤ Real.log 2 / η := div_nonneg (Real.log_nonneg (by norm_num)) hη.le
      linarith
    rw [div_le_iff₀ hε2] at hlb
    rw [mul_div_assoc', div_le_iff₀ ho]
    nlinarith
  have hgood : ∀ τ ∈ (fun φ : G ⧸ c j → A => q ∘ φ) ''
      measureMicrostatesOn (Γ := H) (G ⧸ c j) μ (offsetWindow H W) ε',
      Fintype.card (equivariantPerms H (G ⧸ c j)) ≤
        2 * (univ.filter fun σ : equivariantPerms H (G ⧸ c j) =>
          τ ∘ (σ : Equiv.Perm (G ⧸ c j)) ∈ (fun φ : G ⧸ c j → A => q ∘ φ) ''
            measureMicrostatesOn (G ⧸ c j) (coinducedShiftMeasure H μ) W ε).card := by
    rintro _ ⟨ψ, hψ, rfl⟩
    beta_reduce
    have hbad := two_mul_card_bad_le (c j) W hsepj μ hε hε' hsmall hlarge hψ
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset (equivariantPerms H (G ⧸ c j))))
      (fun σ : equivariantPerms H (G ⧸ c j) => ψ ∘ (σ : Equiv.Perm (G ⧸ c j)) ∈
        measureMicrostatesOn (G ⧸ c j) (coinducedShiftMeasure H μ) W ε)
    have hmono : (univ.filter fun σ : equivariantPerms H (G ⧸ c j) =>
        ψ ∘ (σ : Equiv.Perm (G ⧸ c j)) ∈
          measureMicrostatesOn (G ⧸ c j) (coinducedShiftMeasure H μ) W ε).card ≤
        (univ.filter fun σ : equivariantPerms H (G ⧸ c j) =>
          (q ∘ ψ) ∘ (σ : Equiv.Perm (G ⧸ c j)) ∈ (fun φ : G ⧸ c j → A => q ∘ φ) ''
            measureMicrostatesOn (G ⧸ c j) (coinducedShiftMeasure H μ) W ε).card := by
      refine card_le_card fun σ hσ => ?_
      rw [mem_filter] at hσ ⊢
      exact ⟨hσ.1, ψ ∘ (σ : Equiv.Perm (G ⧸ c j)), hσ.2, rfl⟩
    rw [card_univ] at hsplit
    omega
  have hle := ncard_le_two_mul_ncard (fun σ : equivariantPerms H (G ⧸ c j) =>
    (σ : Equiv.Perm (G ⧸ c j))) _ _ ((Set.toFinite _).image _) ((Set.toFinite _).image _) hgood
  have hVpos : 0 < Nat.card (G ⧸ c j) := Nat.card_pos
  refine logCard_div_le_add_of_le_two_mul hVpos ?_ hle
  have hVo : (Nat.card (orbitRel.Quotient H (G ⧸ c j)) : ℝ) ≤ Nat.card (G ⧸ c j) := by
    rw [card_quotient_eq_mul H (c j)]
    push_cast
    have : (1 : ℝ) ≤ Nat.card (H ⧸ (c j).subgroupOf H) := by exact_mod_cast Nat.card_pos
    nlinarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB2 : Real.log 2 / η < Nat.card (G ⧸ c j) := by
    have : 0 ≤ 28 * K * r ^ 2 / ε ^ 2 := by positivity
    linarith
  rw [div_le_iff₀ (by exact_mod_cast hVpos)]
  rw [div_lt_iff₀ hη] at hB2
  linarith

end B0135
