module

public import B0135.Entropy.CylinderFunctions
public import B0135.PartitionEntropy.PartitionVersusMicrostates

@[expose] public section

namespace B0135

open MeasureTheory Filter Finset Classical

variable {Γ X : Type*} [Group Γ] [MulAction Γ X] [MeasurableSpace X]

theorem ereal_coe_add_iInf {ι : Sort*} (c : ℝ) (f : ι → EReal) :
    (c : EReal) + ⨅ i, f i = ⨅ i, ((c : EReal) + f i) := by
  refine le_antisymm (le_iInf fun i => add_le_add le_rfl (iInf_le f i)) ?_
  have h : ((-c : ℝ) : EReal) + ⨅ i, ((c : EReal) + f i) ≤ ⨅ i, f i := by
    refine le_iInf fun i => ?_
    calc ((-c : ℝ) : EReal) + ⨅ i, ((c : EReal) + f i)
        ≤ ((-c : ℝ) : EReal) + ((c : EReal) + f i) := add_le_add le_rfl (iInf_le _ i)
      _ = f i := by
          rw [← add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, zero_add]
  calc ⨅ i, ((c : EReal) + f i)
      = (c : EReal) + (((-c : ℝ) : EReal) + ⨅ i, ((c : EReal) + f i)) := by
        rw [← add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, zero_add]
    _ ≤ (c : EReal) + ⨅ i, f i := add_le_add le_rfl h

theorem relMeasureEntropyOn_add_eq_iInf {A A' : Type*} [MeasurableSpace A]
    (V : ℕ → Type*) [∀ j, MulAction Γ (V j)] (m : Measure (Γ → A)) (q : A → A') (η : ℝ) :
    (η : EReal) + relMeasureEntropyOn V m q = ⨅ (W : Finset Γ) (ε : ℝ) (_ : 0 < ε),
      ((η : EReal) + limsup (fun j =>
        logCard ((fun φ : V j → A => q ∘ φ) '' measureMicrostatesOn (V j) m W ε).ncard /
          (Nat.card (V j) : EReal)) atTop) := by
  rw [relMeasureEntropyOn_eq]
  simp only [ereal_coe_add_iInf]

omit [Group Γ] in
theorem measurable_pointwise {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [DiscreteMeasurableSpace A] (g : A → B) : Measurable (fun (y : Γ → A) (s : Γ) => g (y s)) :=
  measurable_pi_iff.2 fun s => Measurable.of_discrete.comp (measurable_pi_apply s)

theorem map_partitionName_apply (hact : ∀ g : Γ, Measurable (g • · : X → X)) (μ : Measure X)
    (β : FinitePartition X) (W : Finset Γ) (S : Set (W → β.ι)) :
    μ.map (partitionName (Γ := Γ) β) (restrictPattern W ⁻¹' S) =
      μ {x | restrictPattern W (partitionName β x) ∈ S} := by
  rw [Measure.map_apply (measurable_partitionName hact β)
    ((measurable_restrictPattern W) MeasurableSet.of_discrete)]
  rfl

theorem abs_toReal_sub_le_of_subset_union (μ : Measure X) [IsFiniteMeasure μ] {P Q D : Set X}
    (h1 : P ⊆ Q ∪ D) (h2 : Q ⊆ P ∪ D) : |(μ P).toReal - (μ Q).toReal| ≤ (μ D).toReal := by
  have e1 : (μ P).toReal ≤ (μ Q).toReal + (μ D).toReal := by
    rw [← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
    exact ENNReal.toReal_mono (by finiteness)
      ((measure_mono h1).trans (measure_union_le _ _))
  have e2 : (μ Q).toReal ≤ (μ P).toReal + (μ D).toReal := by
    rw [← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
    exact ENNReal.toReal_mono (by finiteness)
      ((measure_mono h2).trans (measure_union_le _ _))
  rw [abs_sub_le_iff]
  constructor <;> linarith

theorem mem_measureMicrostatesOn_comp (hact : ∀ g : Γ, Measurable (g • · : X → X))
    (μ : Measure X) [IsProbabilityMeasure μ] (α β : FinitePartition X) (g : β.ι → α.ι)
    (hg : α.cell = g ∘ β.cell) {W W' : Finset Γ} (hW : W' ⊆ W) {ε ε' : ℝ} (hε : 0 ≤ ε)
    (h : (Fintype.card (W → β.ι) : ℝ) * ε < ε') {V : Type*} [Finite V] [MulAction Γ V]
    {ψ : V → β.ι} (hψ : ψ ∈ measureMicrostatesOn V (μ.map (partitionName (Γ := Γ) β)) W ε) :
    g ∘ ψ ∈ measureMicrostatesOn V (μ.map (partitionName (Γ := Γ) α)) W' ε' := by
  intro a
  set S : Finset (W → β.ι) := univ.filter fun b => ∀ w : W', g (b ⟨w, hW w.2⟩) = a w
  have h1 := abs_frequency_sub_measure_le _ W ε hψ S
  have e1 : {v : V | restrictPattern W (nameOn ψ v) ∈ S} =
      {v | nameOn (g ∘ ψ) v ∈ cylinder W' a} := by
    ext v
    simp [S, restrictPattern, cylinder, nameOn]
  have e2 : μ.map (partitionName (Γ := Γ) β) (restrictPattern W ⁻¹' (S : Set (W → β.ι))) =
      μ.map (partitionName (Γ := Γ) α) (cylinder W' a) := by
    rw [map_partitionName_apply hact, Measure.map_apply (measurable_partitionName hact α)
      (measurableSet_cylinder W' a)]
    congr 1
    ext x
    simp [S, restrictPattern, cylinder, partitionName, hg]
  rw [e1, e2] at h1
  have hc : (S.card : ℝ) * ε ≤ Fintype.card (W → β.ι) * ε :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ S) hε
  exact lt_of_le_of_lt (h1.trans hc) h

theorem relMeasureEntropyOn_le_add_of_coding (hact : ∀ g : Γ, Measurable (g • · : X → X))
    (V : ℕ → Type*) [∀ j, MulAction Γ (V j)] [∀ j, Finite (V j)] [∀ j, Nonempty (V j)]
    (μ : Measure X) [IsProbabilityMeasure μ] (ξ α β γ : FinitePartition X) (fξ : α.ι → ξ.ι)
    (g : β.ι → α.ι) (hg : α.cell = g ∘ β.cell) (fγ : β.ι → γ.ι) (hγ : γ.cell = fγ ∘ β.cell)
    (hξ : ξ.cell = fξ ∘ α.cell) (K₀ : Finset Γ) (σ : (K₀ → ξ.ι) → γ.ι) {κ η : ℝ}
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 2)
    (hκη : Real.binEntropy κ + κ * Real.log (Nat.card γ.ι) ≤ η)
    (hbad : (μ {x | γ.cell x ≠ σ (partCode ξ.cell K₀ x)}).toReal ≤ κ / 2) :
    relMeasureEntropyOn V (μ.map (partitionName (Γ := Γ) β)) fγ ≤
      (η : EReal) + relMeasureEntropyOn V (μ.map (partitionName (Γ := Γ) α)) fξ := by
  rw [relMeasureEntropyOn_add_eq_iInf, relMeasureEntropyOn_eq]
  refine le_iInf fun W' => le_iInf fun ε' => le_iInf fun hε' => ?_
  set W : Finset Γ := insert 1 (W' ∪ K₀)
  have hW' : W' ⊆ W := fun w hw => mem_insert_of_mem (mem_union_left _ hw)
  have hK : ∀ k ∈ K₀, k ∈ W := fun k hk => mem_insert_of_mem (mem_union_right _ hk)
  have h1W : (1 : Γ) ∈ W := mem_insert_self _ _
  set N : ℝ := ((Fintype.card (W → β.ι) : ℕ) : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  set ε : ℝ := min (ε' / (2 * (N + 1))) (κ / (2 * (N + 1)))
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hNε1 : N * ε < ε' := by
    have : N * ε ≤ N * (ε' / (2 * (N + 1))) := mul_le_mul_of_nonneg_left (min_le_left _ _) hN
    have e : N * (ε' / (2 * (N + 1))) < ε' := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  have hNε2 : N * ε ≤ κ / 2 := by
    have : N * ε ≤ N * (κ / (2 * (N + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hN
    have e : N * (κ / (2 * (N + 1))) ≤ κ / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  refine (iInf_le _ W).trans ((iInf_le _ ε).trans ((iInf_le _ hε).trans
    ((limsup_le_limsup (Eventually.of_forall fun j => ?_)).trans (limsup_const_add_le η _))))
  set Φ : (V j → ξ.ι) → V j → γ.ι := fun u v => σ (restrictPattern K₀ (nameOn u v))
  set T := (fun φ : V j → α.ι => fξ ∘ φ) '' measureMicrostatesOn (V j)
    (μ.map (partitionName (Γ := Γ) α)) W' ε'
  have hT : logCard (Φ '' T).ncard / (Nat.card (V j) : EReal) ≤
      logCard T.ncard / (Nat.card (V j) : EReal) :=
    logCard_div_mono (Set.ncard_image_le (Set.toFinite _))
  refine le_trans ?_ (add_le_add le_rfl hT)
  refine logCard_div_le_add_of_hammingClose _ _ hκ0 hκ1 hκη ?_
  rintro _ ⟨ψ, hψ, rfl⟩
  refine ⟨Φ (fξ ∘ (g ∘ ψ)), ⟨_, ⟨g ∘ ψ, mem_measureMicrostatesOn_comp hact μ α β g hg hW'
    hε.le hNε1 hψ, rfl⟩, rfl⟩, ?_⟩
  set Bad : Finset (W → β.ι) := univ.filter fun b =>
    fγ (b ⟨1, h1W⟩) ≠ σ (fun k : K₀ => fξ (g (b ⟨k, hK k k.2⟩)))
  have hsub : {v | (fγ ∘ ψ) v ≠ Φ (fξ ∘ (g ∘ ψ)) v} ⊆
      {v | restrictPattern W (nameOn ψ v) ∈ Bad} := by
    intro v hv
    simp only [Set.mem_ofPred_eq] at hv ⊢
    simp only [Bad, mem_filter, mem_univ, true_and]
    convert hv using 2
    all_goals first | (funext k; rfl) | simp [restrictPattern, nameOn]
  have h1 := abs_frequency_sub_measure_le _ W ε hψ Bad
  have hm : (μ.map (partitionName (Γ := Γ) β)
      (restrictPattern W ⁻¹' (Bad : Set (W → β.ι)))).toReal ≤
      κ / 2 := by
    rw [map_partitionName_apply hact]
    refine le_trans (le_of_eq ?_) hbad
    congr 2
    ext x
    simp [Bad, restrictPattern, partitionName, hγ, hξ, hg]
    exact Iff.rfl
  have hd : (0 : ℝ) < Nat.card (V j) := Nat.cast_pos.2 Nat.card_pos
  have hBc : (Bad.card : ℝ) * ε ≤ N * ε :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_univ Bad)) hε.le
  have hfreq : ({v | restrictPattern W (nameOn ψ v) ∈ Bad}.ncard : ℝ) / Nat.card (V j) ≤ κ := by
    have := (abs_le.1 h1).2
    linarith
  rw [div_le_iff₀ hd] at hfreq
  exact le_trans (by exact_mod_cast Set.ncard_le_ncard hsub (Set.toFinite _)) hfreq

theorem relMeasureEntropyOn_le_add_of_blockCode (hact : ∀ g : Γ, Measurable (g • · : X → X))
    (V : ℕ → Type*) [∀ j, MulAction Γ (V j)] [∀ j, Finite (V j)] [∀ j, Nonempty (V j)]
    (μ : Measure X) [IsProbabilityMeasure μ] (hμ : ∀ g : Γ, μ.map (g • ·) = μ)
    (ξ α β : FinitePartition X) (fα : α.ι → ξ.ι) (hα : ξ.cell = fα ∘ α.cell) (fβ : β.ι → ξ.ι)
    (hβ : ξ.cell = fβ ∘ β.cell) (E : Finset Γ) (τ : (E → β.ι) → α.ι) (W' : Finset Γ)
    {ε' κ η ϱ : ℝ} (hε' : 0 < ε') (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 2)
    (hκη : Real.binEntropy κ + κ * Real.log (Nat.card ξ.ι) ≤ η)
    (hϱ : (μ {x | α.cell x ≠ τ (partCode β.cell E x)}).toReal ≤ ϱ) (hϱκ : ϱ ≤ κ / 2)
    (hϱε : (W'.card : ℝ) * ϱ ≤ ε' / 2) :
    relMeasureEntropyOn V (μ.map (partitionName (Γ := Γ) β)) fβ ≤ (η : EReal) + limsup (fun j =>
      logCard ((fun φ : V j → α.ι => fα ∘ φ) ''
        measureMicrostatesOn (V j) (μ.map (partitionName (Γ := Γ) α)) W' ε').ncard /
          (Nat.card (V j) : EReal)) atTop := by
  rw [relMeasureEntropyOn_eq]
  set W : Finset Γ := insert 1 (E ∪ W'.biUnion fun s => E.image (s * ·))
  have h1W : (1 : Γ) ∈ W := mem_insert_self _ _
  have hEW : ∀ e ∈ E, e ∈ W := fun e he => mem_insert_of_mem (mem_union_left _ he)
  have hsEW : ∀ s ∈ W', ∀ e ∈ E, s * e ∈ W := fun s hs e he =>
    mem_insert_of_mem (mem_union_right _ (mem_biUnion.2 ⟨s, hs, mem_image_of_mem _ he⟩))
  set N : ℝ := ((Fintype.card (W → β.ι) : ℕ) : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  set ε : ℝ := min (ε' / (2 * (N + 1))) (κ / (2 * (N + 1)))
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hNε1 : N * ε < ε' / 2 := by
    have : N * ε ≤ N * (ε' / (2 * (N + 1))) := mul_le_mul_of_nonneg_left (min_le_left _ _) hN
    have e : N * (ε' / (2 * (N + 1))) < ε' / 2 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hNε2 : N * ε ≤ κ / 2 := by
    have : N * ε ≤ N * (κ / (2 * (N + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hN
    have e : N * (κ / (2 * (N + 1))) ≤ κ / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  set Bad₀ : Set X := {x | α.cell x ≠ τ (partCode β.cell E x)}
  have htrans : ∀ s : Γ, (μ ((fun x => s⁻¹ • x) ⁻¹' Bad₀)).toReal ≤ ϱ := by
    intro s
    refine le_trans (ENNReal.toReal_mono (measure_ne_top μ _) ?_) hϱ
    calc μ ((fun x => s⁻¹ • x) ⁻¹' Bad₀) ≤ μ.map (fun x => s⁻¹ • x) Bad₀ :=
          Measure.le_map_apply (hact s⁻¹).aemeasurable _
      _ = μ Bad₀ := by rw [hμ s⁻¹]
  refine (iInf_le _ W).trans ((iInf_le _ ε).trans ((iInf_le _ hε).trans
    ((limsup_le_limsup (Eventually.of_forall fun j => ?_)).trans (limsup_const_add_le η _))))
  refine logCard_div_le_add_of_hammingClose _ _ hκ0 hκ1 hκη ?_
  rintro _ ⟨ψ, hψ, rfl⟩
  set ψ' : V j → α.ι := fun v => τ (fun e : E => ψ ((e : Γ)⁻¹ • v))
  have hd : (0 : ℝ) < Nat.card (V j) := Nat.cast_pos.2 Nat.card_pos
  have hψ' : ψ' ∈ measureMicrostatesOn (V j) (μ.map (partitionName (Γ := Γ) α)) W' ε' := by
    intro a
    set S : Finset (W → β.ι) := univ.filter fun b =>
      ∀ s : W', τ (fun e : E => b ⟨s * e, hsEW s s.2 e e.2⟩) = a s
    have h1 := abs_frequency_sub_measure_le _ W ε hψ S
    have e1 : {v : V j | restrictPattern W (nameOn ψ v) ∈ S} =
        {v | nameOn ψ' v ∈ cylinder W' a} := by
      ext v
      simp [S, restrictPattern, cylinder, nameOn, ψ', mul_inv_rev, mul_smul]
    rw [e1, map_partitionName_apply hact] at h1
    set Q : Set X := {x | restrictPattern W (partitionName β x) ∈ (S : Set (W → β.ι))}
    set P : Set X := partitionName α ⁻¹' cylinder W' a
    set D : Set X := ⋃ s ∈ W', (fun x => s⁻¹ • x) ⁻¹' Bad₀
    have hPQ : ∀ x ∉ D, (x ∈ P ↔ x ∈ Q) := by
      intro x hx
      simp only [D, Set.mem_iUnion, Set.mem_preimage, not_exists] at hx
      have hx' : ∀ s : W', α.cell ((s : Γ)⁻¹ • x) =
          τ (fun e : E => partitionName β x ((s : Γ) * (e : Γ))) := by
        intro s
        have := hx s s.2
        simp only [Bad₀, Set.mem_ofPred_eq, not_not] at this
        rw [this]
        congr 1
        funext e
        simp [partCode, partitionName, mul_inv_rev, mul_smul]
      simp only [P, Q, S, Set.mem_preimage, cylinder, Set.mem_ofPred_eq, coe_filter, mem_univ,
        true_and, restrictPattern, partitionName] at hx' ⊢
      constructor
      · intro h s
        rw [← h s, hx' s]
      · intro h s
        rw [hx' s, ← h s]
    have hsub1 : P ⊆ Q ∪ D := fun x hx => by
      by_cases hD : x ∈ D
      · exact Or.inr hD
      · exact Or.inl ((hPQ x hD).1 hx)
    have hsub2 : Q ⊆ P ∪ D := fun x hx => by
      by_cases hD : x ∈ D
      · exact Or.inr hD
      · exact Or.inl ((hPQ x hD).2 hx)
    have hDle : (μ D).toReal ≤ W'.card * ϱ := by
      have h := measure_biUnion_finset_le (μ := μ) W' fun s => (fun x => s⁻¹ • x) ⁻¹' Bad₀
      calc (μ D).toReal ≤ (∑ s ∈ W', μ ((fun x => s⁻¹ • x) ⁻¹' Bad₀)).toReal :=
            ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun s _ => measure_ne_top μ _) h
        _ = ∑ s ∈ W', (μ ((fun x => s⁻¹ • x) ⁻¹' Bad₀)).toReal :=
            ENNReal.toReal_sum fun s _ => measure_ne_top μ _
        _ ≤ ∑ _s ∈ W', ϱ := sum_le_sum fun s _ => htrans s
        _ = W'.card * ϱ := by rw [sum_const, nsmul_eq_mul]
    have hPQm := abs_toReal_sub_le_of_subset_union μ hsub1 hsub2
    have hmα : μ.map (partitionName (Γ := Γ) α) (cylinder W' a) = μ P :=
      Measure.map_apply (measurable_partitionName hact α) (measurableSet_cylinder W' a)
    have hBc : (S.card : ℝ) * ε ≤ N * ε :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_univ S)) hε.le
    unfold frequencyOn
    rw [hmα]
    calc |({v : V j | nameOn ψ' v ∈ cylinder W' a}.ncard : ℝ) / Nat.card (V j) -
          (μ P).toReal|
        ≤ |({v : V j | nameOn ψ' v ∈ cylinder W' a}.ncard : ℝ) / Nat.card (V j) -
            (μ Q).toReal| + |(μ Q).toReal - (μ P).toReal| := abs_sub_le _ _ _
      _ < ε' / 2 + ε' / 2 := by
          refine add_lt_add_of_lt_of_le (lt_of_le_of_lt (h1.trans hBc) hNε1) ?_
          rw [abs_sub_comm]
          exact hPQm.trans (hDle.trans hϱε)
      _ = ε' := by ring
  refine ⟨fα ∘ ψ', ⟨ψ', hψ', rfl⟩, ?_⟩
  set Bad : Finset (W → β.ι) := univ.filter fun b =>
    fβ (b ⟨1, h1W⟩) ≠ fα (τ (fun e : E => b ⟨e, hEW e e.2⟩))
  have hsub : {v | (fβ ∘ ψ) v ≠ (fα ∘ ψ') v} ⊆ {v | restrictPattern W (nameOn ψ v) ∈ Bad} := by
    intro v hv
    simp only [Set.mem_ofPred_eq] at hv ⊢
    simp only [Bad, mem_filter, mem_univ, true_and]
    convert hv using 2
    all_goals first | rfl | simp [restrictPattern, nameOn]
  have h1 := abs_frequency_sub_measure_le _ W ε hψ Bad
  have hm : (μ.map (partitionName (Γ := Γ) β)
      (restrictPattern W ⁻¹' (Bad : Set (W → β.ι)))).toReal ≤
      κ / 2 := by
    rw [map_partitionName_apply hact]
    refine le_trans (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono ?_)) (hϱ.trans hϱκ)
    intro x hx
    simp only [Set.mem_ofPred_eq, Bad, coe_filter, mem_univ, true_and, restrictPattern,
      partitionName, inv_one, one_smul] at hx
    simp only [Bad₀, Set.mem_ofPred_eq]
    intro h
    apply hx
    have e1 : fβ (β.cell x) = ξ.cell x := by rw [hβ]; rfl
    rw [e1, hα, Function.comp_apply, h]
    rfl
  have hBc : (Bad.card : ℝ) * ε ≤ N * ε :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_univ Bad)) hε.le
  have hfreq : ({v | restrictPattern W (nameOn ψ v) ∈ Bad}.ncard : ℝ) / Nat.card (V j) ≤ κ := by
    have := (abs_le.1 h1).2
    linarith
  rw [div_le_iff₀ hd] at hfreq
  exact le_trans (by exact_mod_cast Set.ncard_le_ncard hsub (Set.toFinite _)) hfreq

end B0135
