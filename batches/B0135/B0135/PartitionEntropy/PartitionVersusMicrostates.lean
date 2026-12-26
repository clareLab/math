module

public import B0135.Entropy.Comparison
public import B0135.Entropy.HammingBalls
public import B0135.PartitionEntropy.Names

@[expose] public section

namespace B0135

open MeasureTheory Filter Finset Classical

variable {Γ X : Type*} [Group Γ] [MulAction Γ X] [MeasurableSpace X]

theorem measureMicrostatesOn_subset {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] {V : Type*} [Finite V] [MulAction Γ V] (m : Measure (Γ → A)) [IsFiniteMeasure m]
    {W W' : Finset Γ} (hW : W ⊆ W') {η ε : ℝ} (hη : 0 ≤ η)
    (h : (Fintype.card (W' → A) : ℝ) * η < ε) :
    measureMicrostatesOn V m W' η ⊆ measureMicrostatesOn V m W ε := by
  intro φ hφ a
  set S : Finset (W' → A) := univ.filter fun b => ∀ w : W, b ⟨w, hW w.2⟩ = a w
  have hS : ∀ y : Γ → A, restrictPattern W' y ∈ S ↔ y ∈ cylinder W a := by
    intro y
    simp only [S, mem_filter, mem_univ, true_and, restrictPattern, cylinder, Set.mem_ofPred_eq]
  have h1 := abs_frequency_sub_measure_le m W' η hφ S
  have e1 : {v : V | restrictPattern W' (nameOn φ v) ∈ S} = {v | nameOn φ v ∈ cylinder W a} := by
    ext v
    exact hS _
  have e2 : restrictPattern W' ⁻¹' (S : Set (W' → A)) = cylinder W a := by
    ext y
    exact hS y
  rw [e1, e2] at h1
  have hc : (S.card : ℝ) * η ≤ Fintype.card (W' → A) * η :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ S) hη
  exact lt_of_le_of_lt (h1.trans hc) h

theorem ncard_le_ncard_add_of_subset_union {V : Type*} [Finite V] {A B D : Set V}
    (h : A ⊆ B ∪ D) : (A.ncard : ℝ) ≤ B.ncard + D.ncard := by
  have := (Set.ncard_le_ncard h (Set.toFinite _)).trans (Set.ncard_union_le B D)
  exact_mod_cast this

theorem name_mem_measureMicrostatesOn (hact : ∀ g : Γ, Measurable (g • · : X → X))
    (μ : Measure X) [IsProbabilityMeasure μ] (α : FinitePartition X) (F : Finset Γ) {δ : ℝ}
    (hδ : 0 < δ) {V : Type*} [Finite V] [Nonempty V] [MulAction Γ V]
    {θ : V → Set.range (partCode α.cell (insert 1 F))} (hθ : θ ∈ partitionHom μ α F δ V) :
    (fun v => (θ v).1 ⟨1, mem_insert_self 1 F⟩) ∈
      measureMicrostatesOn V (μ.map (partitionName (Γ := Γ) α)) (insert 1 F)
        ((F.card + 1) * δ) := by
  set ψ : V → α.ι := fun v => (θ v).1 ⟨1, mem_insert_self 1 F⟩ with hψ
  have hd : (0 : ℝ) < Nat.card V := Nat.cast_pos.2 Nat.card_pos
  set Ds : Γ → Set V := fun s => {v | ∃ hs : s ∈ F, ψ (s⁻¹ • v) ≠ (θ v).1 ⟨s, mem_insert_of_mem hs⟩}
  set D : Set V := ⋃ s ∈ F, Ds s
  have hDs : ∀ s ∈ F, ((Ds s).ncard : ℝ) ≤ δ * Nat.card V := by
    intro s hs
    have hsub : Ds s ⊆ ⋃ a ∈ (univ : Finset α.ι), {w : V |
        ((θ (s⁻¹ • w)).1 ⟨1, mem_insert_self 1 F⟩ = a) ≠
         ((θ w).1 ⟨s, mem_insert_of_mem hs⟩ = a)} := by
      rintro w ⟨_, hw⟩
      simp only [Set.mem_iUnion, mem_univ, exists_true_left, Set.mem_ofPred_eq]
      refine ⟨ψ (s⁻¹ • w), ?_⟩
      simp only [hψ, ne_eq, eq_iff_iff, true_iff]
      exact fun h => hw h.symm
    have h1 := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      (Finset.set_ncard_biUnion_le univ _)
    have h2 := hθ.1 s hs
    calc ((Ds s).ncard : ℝ) ≤ ((∑ a ∈ (univ : Finset α.ι), {w : V |
          ((θ (s⁻¹ • w)).1 ⟨1, mem_insert_self 1 F⟩ = a) ≠
           ((θ w).1 ⟨s, mem_insert_of_mem hs⟩ = a)}.ncard : ℕ) : ℝ) := by exact_mod_cast h1
      _ ≤ δ * Nat.card V := by
          push_cast
          exact h2.le
  have hD : (D.ncard : ℝ) ≤ F.card * δ * Nat.card V := by
    have h1 := Finset.set_ncard_biUnion_le F Ds
    calc (D.ncard : ℝ) ≤ ((∑ s ∈ F, (Ds s).ncard : ℕ) : ℝ) := by exact_mod_cast h1
      _ = ∑ s ∈ F, ((Ds s).ncard : ℝ) := by push_cast; rfl
      _ ≤ ∑ _s ∈ F, δ * Nat.card V := sum_le_sum hDs
      _ = F.card * δ * Nat.card V := by rw [sum_const, nsmul_eq_mul]; ring
  have hgood : ∀ v ∉ D, restrictPattern (insert 1 F) (nameOn ψ v) = (θ v).1 := by
    intro v hv
    funext ⟨w, hw⟩
    rcases mem_insert.1 hw with rfl | hs
    · simp only [restrictPattern, nameOn, inv_one, one_smul, hψ]
    · simp only [D, Set.mem_iUnion, not_exists] at hv
      have := hv w hs
      simp only [Ds, Set.mem_ofPred_eq, not_exists, not_not] at this
      exact this hs
  intro b
  set m := μ.map (partitionName (Γ := Γ) α)
  set A : Set V := {v | nameOn ψ v ∈ cylinder (insert 1 F) b}
  set B : Set V := {v | (θ v).1 = b}
  have hAB : A ⊆ B ∪ D := by
    intro v hv
    by_cases hvD : v ∈ D
    · exact Or.inr hvD
    · left
      have := hgood v hvD
      simp only [A, Set.mem_ofPred_eq, mem_cylinder_iff] at hv
      simp only [B, Set.mem_ofPred_eq]
      rw [← this, hv]
  have hBA : B ⊆ A ∪ D := by
    intro v hv
    by_cases hvD : v ∈ D
    · exact Or.inr hvD
    · left
      have := hgood v hvD
      simp only [B, Set.mem_ofPred_eq] at hv
      simp only [A, Set.mem_ofPred_eq, mem_cylinder_iff]
      rw [this, hv]
  have hA := ncard_le_ncard_add_of_subset_union hAB
  have hB := ncard_le_ncard_add_of_subset_union hBA
  have hBm : |(B.ncard : ℝ) / Nat.card V - (m (cylinder (insert 1 F) b)).toReal| < δ := by
    by_cases hb : b ∈ Set.range (partCode α.cell (insert 1 F))
    · have hBc : B = {v | θ v = ⟨b, hb⟩} := by
        ext v
        simp only [B, Set.mem_ofPred_eq, Subtype.ext_iff]
      have h2 := hθ.2
      have hsingle := single_le_finsum (⟨b, hb⟩ : Set.range (partCode α.cell (insert 1 F)))
        (f := fun c : Set.range (partCode α.cell (insert 1 F)) =>
          |({v : V | θ v = c}.ncard : ℝ) / Nat.card V -
            (μ (partCode α.cell (insert 1 F) ⁻¹' {c.1})).toReal|)
        (Set.toFinite _) (fun _ => abs_nonneg _)
      rw [hBc, ← measure_partCode_preimage hact]
      exact lt_of_le_of_lt hsingle h2
    · have hB0 : B = ∅ := by
        ext v
        simp only [B, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hv
        exact hb (hv ▸ (θ v).2)
      rw [hB0, Set.ncard_empty, measure_cylinder_eq_zero_of_not_mem_range hact μ α _ b hb]
      simpa using hδ
  unfold frequencyOn
  have hdiff : |(A.ncard : ℝ) / Nat.card V - (B.ncard : ℝ) / Nat.card V| ≤ F.card * δ := by
    rw [← sub_div, abs_div, abs_of_pos hd, div_le_iff₀ hd, abs_le]
    constructor <;> nlinarith
  calc |(A.ncard : ℝ) / Nat.card V - (m (cylinder (insert 1 F) b)).toReal|
      ≤ |(A.ncard : ℝ) / Nat.card V - (B.ncard : ℝ) / Nat.card V| +
          |(B.ncard : ℝ) / Nat.card V - (m (cylinder (insert 1 F) b)).toReal| :=
        abs_sub_le _ _ _
    _ < F.card * δ + δ := add_lt_add_of_le_of_lt hdiff hBm
    _ = (F.card + 1) * δ := by ring

theorem relPartitionEntropy_le_relMeasureEntropyOn (hact : ∀ g : Γ, Measurable (g • · : X → X))
    (V : ℕ → Type*) [∀ j, MulAction Γ (V j)] [∀ j, Finite (V j)] [∀ j, Nonempty (V j)]
    (μ : Measure X) [IsProbabilityMeasure μ] (ξ α : FinitePartition X) (f : α.ι → ξ.ι) :
    relPartitionEntropy (Γ := Γ) V μ ξ α f ≤
      relMeasureEntropyOn V (μ.map (partitionName (Γ := Γ) α)) f := by
  rw [relMeasureEntropyOn_eq]
  unfold relPartitionEntropy
  refine le_iInf fun W => le_iInf fun ε => le_iInf fun hε => ?_
  set N : ℝ := (((Fintype.card ((insert (1 : Γ) W : Finset Γ) → α.ι) : ℕ)) : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  set δ : ℝ := ε / (2 * (N + 1) * (W.card + 1))
  have hδ : 0 < δ := by positivity
  refine (iInf_le _ W).trans ((iInf_le _ δ).trans ((iInf_le _ hδ).trans
    (limsup_le_limsup (Eventually.of_forall fun j => ?_))))
  refine logCard_div_mono (Set.ncard_le_ncard ?_ (Set.toFinite _))
  rintro _ ⟨θ, hθ, rfl⟩
  have hmem := name_mem_measureMicrostatesOn hact μ α W hδ hθ
  refine ⟨_, measureMicrostatesOn_subset _ (subset_insert 1 W) (by positivity) ?_ hmem, rfl⟩
  have hW : (0 : ℝ) < W.card + 1 := by positivity
  have e : N * ((W.card + 1) * δ) = ε * N / (2 * (N + 1)) := by
    simp only [δ]
    field_simp
  rw [e, div_lt_iff₀ (by positivity)]
  nlinarith

theorem exists_partitionHom_close (hact : ∀ g : Γ, Measurable (g • · : X → X))
    (μ : Measure X) [IsProbabilityMeasure μ] (α : FinitePartition X) (F : Finset Γ) {δ κ ε : ℝ}
    (hδ : 0 < δ) (hκ : 8 * κ ≤ δ) (hε : 0 < ε)
    (hεκ : (Fintype.card ((insert (1 : Γ) F : Finset Γ) → α.ι) : ℝ) * ε ≤ κ)
    {V : Type*} [Finite V] [Nonempty V]
    [MulAction Γ V] {ψ : V → α.ι}
    (hψ : ψ ∈ measureMicrostatesOn V (μ.map (partitionName (Γ := Γ) α)) (insert 1 F) ε) :
    ∃ θ ∈ partitionHom μ α F δ V,
      ({v | (θ v).1 ⟨1, mem_insert_self 1 F⟩ ≠ ψ v}.ncard : ℝ) ≤ κ * Nat.card V := by
  let : Fintype V := Fintype.ofFinite V
  have hX := nonempty_of_isProbabilityMeasure μ
  obtain ⟨x₀⟩ := hX
  set W := insert 1 F
  set R := Set.range (partCode α.cell W)
  set m := μ.map (partitionName (Γ := Γ) α)
  set c₀ : R := ⟨partCode α.cell W x₀, x₀, rfl⟩
  set pat : V → W → α.ι := fun v => restrictPattern W (nameOn ψ v)
  set θ : V → R := fun v => if h : pat v ∈ R then ⟨pat v, h⟩ else c₀
  set Bd : Set V := {v | pat v ∉ R}
  have hd : (0 : ℝ) < Nat.card V := Nat.cast_pos.2 Nat.card_pos
  have hBd : (Bd.ncard : ℝ) ≤ κ * Nat.card V := by
    set S : Finset (W → α.ι) := univ.filter fun b => b ∉ R
    have h1 := abs_frequency_sub_measure_le m W ε hψ S
    have hm0 : m (restrictPattern W ⁻¹' (S : Set (W → α.ι))) = 0 := by
      rw [measure_preimage_restrictPattern]
      refine sum_eq_zero fun b hb => ?_
      exact measure_cylinder_eq_zero_of_not_mem_range hact μ α W b (mem_filter.1 hb).2
    have e1 : {v | restrictPattern W (nameOn ψ v) ∈ S} = Bd := by
      ext v
      simp [S, Bd, pat]
    rw [hm0, e1, ENNReal.toReal_zero, sub_zero, abs_of_nonneg (by positivity)] at h1
    have hS : (S.card : ℝ) * ε ≤ κ :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ S) hε.le).trans hεκ
    rw [div_le_iff₀ hd] at h1
    nlinarith
  have hθgood : ∀ v ∉ Bd, (θ v).1 = pat v := by
    intro v hv
    simp only [Bd, Set.mem_ofPred_eq, not_not] at hv
    simp only [θ, dite_eq_left hv]
  have hθone : ∀ v ∉ Bd, (θ v).1 ⟨1, mem_insert_self 1 F⟩ = ψ v := by
    intro v hv
    rw [hθgood v hv]
    simp only [pat, restrictPattern, nameOn, inv_one, one_smul]
  have hκ0 : 0 ≤ κ := le_trans (mul_nonneg (Nat.cast_nonneg _) hε.le) hεκ
  refine ⟨θ, ⟨fun s hs => ?_, ?_⟩, ?_⟩
  · set u : V → α.ι := fun w => (θ (s⁻¹ • w)).1 ⟨1, mem_insert_self 1 F⟩
    set u' : V → α.ι := fun w => (θ w).1 ⟨s, mem_insert_of_mem hs⟩
    have hsplit : ∀ a, {w : V | (u w = a) ≠ (u' w = a)} ⊆
        {w | w ∈ Bd ∨ s⁻¹ • w ∈ Bd} ∩ ({w | u w = a} ∪ {w | u' w = a}) := by
      intro a w hw
      simp only [Set.mem_ofPred_eq] at hw
      refine ⟨?_, ?_⟩
      · by_contra hc
        simp only [Set.mem_ofPred_eq, not_or] at hc
        apply hw
        have e1 : u w = ψ (s⁻¹ • w) := hθone _ hc.2
        have e2 : u' w = ψ (s⁻¹ • w) := by
          simp only [u', hθgood w hc.1, pat, restrictPattern, nameOn]
        rw [e1, e2]
      · by_contra hc
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hc
        exact hw (by simp [hc.1, hc.2])
    set G : Set V := {w | w ∈ Bd ∨ s⁻¹ • w ∈ Bd}
    have hG : (G.ncard : ℝ) ≤ 2 * (κ * Nat.card V) := by
      have hsh : {w : V | s⁻¹ • w ∈ Bd}.ncard = Bd.ncard := by
        have : {w : V | s⁻¹ • w ∈ Bd} = (fun w => s • w) '' Bd := by
          ext w
          simp only [Set.mem_ofPred_eq, Set.mem_image]
          constructor
          · intro h
            exact ⟨s⁻¹ • w, h, smul_inv_smul s w⟩
          · rintro ⟨w', hw', rfl⟩
            rwa [inv_smul_smul]
        rw [this, Set.ncard_image_of_injective _ (MulAction.injective s)]
      have h1 := Set.ncard_union_le Bd {w : V | s⁻¹ • w ∈ Bd}
      have e : G = Bd ∪ {w : V | s⁻¹ • w ∈ Bd} := rfl
      rw [← e, hsh] at h1
      have : (G.ncard : ℝ) ≤ Bd.ncard + Bd.ncard := by exact_mod_cast h1
      linarith
    have hfib : ∑ a : α.ι, ((G ∩ ({w | u w = a} ∪ {w | u' w = a})).ncard : ℝ) ≤
        2 * G.ncard := by
      have h1 : ∀ a, ((G ∩ ({w | u w = a} ∪ {w | u' w = a})).ncard : ℝ) ≤
          (G ∩ {w | u w = a}).ncard + (G ∩ {w | u' w = a}).ncard := by
        intro a
        rw [Set.inter_union_distrib_left]
        exact_mod_cast Set.ncard_union_le _ _
      have h2 : ∀ g : V → α.ι, ∑ a : α.ι, ((G ∩ {w | g w = a}).ncard : ℝ) = G.ncard := by
        intro g
        have e1 : ∀ a, ((G ∩ {w | g w = a}).ncard : ℝ) =
            ((univ.filter fun w => w ∈ G ∧ g w = a).card : ℝ) := fun a => by
          exact_mod_cast ncard_setOf_eq_card_filter (fun w => w ∈ G ∧ g w = a)
        have e2 : (G.ncard : ℝ) = ((univ.filter fun w => w ∈ G).card : ℝ) := by
          exact_mod_cast ncard_setOf_eq_card_filter (fun w => w ∈ G)
        rw [Finset.sum_congr rfl fun a _ => e1 a, e2, Finset.card_eq_sum_card_fiberwise
          (f := g) (t := univ) (fun _ _ => mem_univ _)]
        push_cast
        refine Finset.sum_congr rfl fun a _ => ?_
        simp [Finset.filter_filter]
      calc ∑ a : α.ι, ((G ∩ ({w | u w = a} ∪ {w | u' w = a})).ncard : ℝ)
          ≤ ∑ a : α.ι, (((G ∩ {w | u w = a}).ncard : ℝ) + (G ∩ {w | u' w = a}).ncard) :=
            sum_le_sum fun a _ => h1 a
        _ = 2 * G.ncard := by rw [sum_add_distrib, h2 u, h2 u']; ring
    calc ∑ a : α.ι, ({w : V | (u w = a) ≠ (u' w = a)}.ncard : ℝ)
        ≤ ∑ a : α.ι, ((G ∩ ({w | u w = a} ∪ {w | u' w = a})).ncard : ℝ) :=
          sum_le_sum fun a _ => by exact_mod_cast Set.ncard_le_ncard (hsplit a) (Set.toFinite _)
      _ ≤ 2 * (2 * (κ * Nat.card V)) := hfib.trans (by linarith)
      _ < δ * Nat.card V := by nlinarith
  · have hterm : ∀ c : R, |({v : V | θ v = c}.ncard : ℝ) / Nat.card V -
        (μ (partCode α.cell W ⁻¹' {c.1})).toReal| ≤
        ε + (if c = c₀ then κ else 0) := by
      intro c
      rw [measure_partCode_preimage hact]
      set P : Set V := {v | nameOn ψ v ∈ cylinder W c.1}
      have hP := hψ c.1
      unfold frequencyOn at hP
      have hsub1 : {v : V | θ v = c} ⊆ P ∪ (if c = c₀ then Bd else ∅) := by
        intro v hv
        simp only [Set.mem_ofPred_eq] at hv
        by_cases hvB : v ∈ Bd
        · right
          have : θ v = c₀ := by
            simp only [Bd, Set.mem_ofPred_eq] at hvB
            simp only [θ, dite_eq_right hvB]
          rw [ite_eq_left (hv.symm.trans this)]
          exact hvB
        · left
          simp only [P, Set.mem_ofPred_eq, mem_cylinder_iff]
          rw [← hv, hθgood v hvB]
      have hsub2 : P ⊆ {v : V | θ v = c} := by
        intro v hv
        simp only [P, Set.mem_ofPred_eq, mem_cylinder_iff] at hv
        simp only [Set.mem_ofPred_eq]
        have hvB : v ∉ Bd := by
          simp only [Bd, Set.mem_ofPred_eq, not_not]
          have e : pat v = c.1 := hv
          rw [e]
          exact c.2
        exact Subtype.ext (by rw [hθgood v hvB]; exact hv)
      have h1 := ncard_le_ncard_add_of_subset_union hsub1
      have h2 : (P.ncard : ℝ) ≤ {v : V | θ v = c}.ncard := by
        exact_mod_cast Set.ncard_le_ncard hsub2 (Set.toFinite _)
      have h3 : ((if c = c₀ then Bd else ∅ : Set V).ncard : ℝ) ≤
          (if c = c₀ then κ else 0) * Nat.card V := by
        split_ifs
        · exact hBd
        · simp
      have hdiff : |({v : V | θ v = c}.ncard : ℝ) / Nat.card V - (P.ncard : ℝ) / Nat.card V| ≤
          (if c = c₀ then κ else 0) := by
        rw [← sub_div, abs_div, abs_of_pos hd, div_le_iff₀ hd, abs_le]
        constructor <;> nlinarith
      calc |({v : V | θ v = c}.ncard : ℝ) / Nat.card V - (m (cylinder W c.1)).toReal|
          ≤ |({v : V | θ v = c}.ncard : ℝ) / Nat.card V - (P.ncard : ℝ) / Nat.card V| +
            |(P.ncard : ℝ) / Nat.card V - (m (cylinder W c.1)).toReal| := abs_sub_le _ _ _
        _ ≤ (if c = c₀ then κ else 0) + ε := add_le_add hdiff hP.le
        _ = ε + (if c = c₀ then κ else 0) := add_comm _ _
    let : Fintype R := Fintype.ofFinite R
    rw [finsum_eq_sum_of_fintype]
    calc ∑ c : R, |({v : V | θ v = c}.ncard : ℝ) / Nat.card V -
          (μ (partCode α.cell W ⁻¹' {c.1})).toReal|
        ≤ ∑ c : R, (ε + (if c = c₀ then κ else 0)) := sum_le_sum fun c _ => hterm c
      _ = Fintype.card R * ε + κ := by
          rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sum_ite_eq']
          simp
      _ ≤ Fintype.card (W → α.ι) * ε + κ := by
          have : (Fintype.card R : ℝ) ≤ Fintype.card (W → α.ι) := by
            exact_mod_cast Fintype.card_subtype_le _
          nlinarith
      _ < δ := by linarith
  · refine le_trans ?_ hBd
    exact_mod_cast Set.ncard_le_ncard (fun v hv => by
      simp only [Set.mem_ofPred_eq] at hv
      by_contra hvB
      exact hv (hθone v hvB)) (Set.toFinite _)

theorem relMeasureEntropyOn_le_relPartitionEntropy (hact : ∀ g : Γ, Measurable (g • · : X → X))
    (V : ℕ → Type*) [∀ j, MulAction Γ (V j)] [∀ j, Finite (V j)] [∀ j, Nonempty (V j)]
    (μ : Measure X) [IsProbabilityMeasure μ] (ξ α : FinitePartition X) (f : α.ι → ξ.ι) :
    relMeasureEntropyOn V (μ.map (partitionName (Γ := Γ) α)) f ≤
      relPartitionEntropy (Γ := Γ) V μ ξ α f := by
  rw [relMeasureEntropyOn_eq]
  unfold relPartitionEntropy
  refine le_iInf fun F => le_iInf fun δ => le_iInf fun hδ => ?_
  refine ereal_le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨κ, hκ0, hκδ, hκ2, hκη⟩ :=
    exists_small_parameter (Real.log (Nat.card ξ.ι)) (δ / 8) η (by positivity) hη
  set N : ℝ := (((Fintype.card ((insert (1 : Γ) F : Finset Γ) → α.ι) : ℕ)) : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  set ε : ℝ := κ / (N + 1)
  have hε : 0 < ε := by positivity
  have hNε : N * ε ≤ κ := by
    simp only [ε]
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  refine (iInf_le _ (insert 1 F)).trans ((iInf_le _ ε).trans ((iInf_le _ hε).trans
    ((limsup_le_limsup (Eventually.of_forall fun j => ?_)).trans (limsup_const_add_le η _))))
  refine logCard_div_le_add_of_hammingClose _ _ hκ0 hκ2 hκη ?_
  rintro _ ⟨ψ, hψ, rfl⟩
  obtain ⟨θ, hθ, hclose⟩ := exists_partitionHom_close hact μ α F hδ (by linarith) hε hNε hψ
  refine ⟨_, ⟨θ, hθ, rfl⟩, le_trans ?_ hclose⟩
  exact_mod_cast Set.ncard_le_ncard (fun v hv => by
    simp only [Set.mem_ofPred_eq] at hv ⊢
    intro h
    exact hv (by simp only [Function.comp_apply, h])) (Set.toFinite _)

theorem relPartitionEntropy_eq_relMeasureEntropyOn (hact : ∀ g : Γ, Measurable (g • · : X → X))
    (V : ℕ → Type*) [∀ j, MulAction Γ (V j)] [∀ j, Finite (V j)] [∀ j, Nonempty (V j)]
    (μ : Measure X) [IsProbabilityMeasure μ] (ξ α : FinitePartition X) (f : α.ι → ξ.ι) :
    relPartitionEntropy (Γ := Γ) V μ ξ α f =
      relMeasureEntropyOn V (μ.map (partitionName (Γ := Γ) α)) f :=
  le_antisymm (relPartitionEntropy_le_relMeasureEntropyOn hact V μ ξ α f)
    (relMeasureEntropyOn_le_relPartitionEntropy hact V μ ξ α f)

end B0135
