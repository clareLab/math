module

public import B0195.Bernoulli.Basic
public import B0195.Entropy.Generator
public import B0195.Restricted.Upper

@[expose] public section

namespace B0195

open Finset B0135 MeasureTheory Filter ProbabilityTheory

variable (H L B : Type) [Group H] [MulAction H L] [MeasurableSpace L] [MeasurableSingletonClass L]
  [Fintype L] [DecidableEq L] [MeasurableSpace B] [MeasurableSingletonClass B] [Fintype B]
  [DecidableEq B]

def bernoulliPartition : FinitePartition (BernoulliProduct H L B) where
  ι := L × B
  cell z := ((z : L × (H → B)).1, (z : L × (H → B)).2 1)
  measurable i := by
    exact (Measurable.prodMk measurable_fst ((measurable_pi_apply 1).comp measurable_snd))
      (measurableSet_singleton i)

def firstPartition : FinitePartition (BernoulliProduct H L B) where
  ι := L
  cell z := (z : L × (H → B)).1
  measurable i := by
    exact measurable_fst (measurableSet_singleton i)

variable {H L B}

theorem generateFrom_codeCylinders_bernoulliPartition :
    (inferInstance : MeasurableSpace (BernoulliProduct H L B)) =
      MeasurableSpace.generateFrom (codeCylinders H (bernoulliPartition H L B)) := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · let m : MeasurableSpace (BernoulliProduct H L B) :=
      MeasurableSpace.generateFrom (codeCylinders H (bernoulliPartition H L B))
    have h1 : Measurable (fun z : BernoulliProduct H L B => (z : L × (H → B)).1) := by
      refine measurable_to_countable' fun ℓ => MeasurableSpace.measurableSet_generateFrom
        ⟨{1}, {a | (a ⟨1, mem_singleton_self 1⟩).1 = ℓ}, ?_⟩
      ext z
      show (z : L × (H → B)).1 = ℓ ↔ ((1 : H)⁻¹ • z : L × (H → B)).1 = ℓ
      rw [inv_one, one_smul]
    have h2 : ∀ s : H, Measurable (fun z : BernoulliProduct H L B => (z : L × (H → B)).2 s) := by
      intro s
      refine measurable_to_countable' fun b => MeasurableSpace.measurableSet_generateFrom
        ⟨{s}, {a | (a ⟨s, mem_singleton_self s⟩).2 = b}, ?_⟩
      ext z
      show (z : L × (H → B)).2 s = b ↔ (z : L × (H → B)).2 (s⁻¹⁻¹ * 1) = b
      rw [inv_inv, mul_one]
    have h3 : Measurable (fun z : BernoulliProduct H L B =>
        (((z : L × (H → B)).1, (z : L × (H → B)).2) : L × (H → B))) :=
      h1.prodMk (measurable_pi_iff.2 h2)
    intro s hs
    exact h3 hs
  · rintro _ ⟨K, P, rfl⟩
    have hm : Measurable (partCode (bernoulliPartition H L B).cell K) :=
      measurable_pi_iff.2 fun k => (measurable_cell _).comp (measurable_bernoulliProduct_smul _)
    exact hm (Set.toFinite P).measurableSet

theorem logCard_div_le_of_le_mul {N M n b : ℕ} (hn : 0 < n) (hb : 0 < b) (h : N ≤ M * b ^ n) :
    logCard N / (n : EReal) ≤ ((Real.log b : ℝ) : EReal) + logCard M / (n : EReal) := by
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · rw [h0, logCard_zero_div n hn.ne']
    exact bot_le
  have hM : 0 < M := by
    rcases Nat.eq_zero_or_pos M with hM | hM
    · rw [hM, zero_mul] at h
      omega
    · exact hM
  rw [logCard_div_eq h0.ne', logCard_div_eq hM.ne', ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog : Real.log N ≤ Real.log M + n * Real.log b := by
    rw [← Real.log_pow, ← Real.log_mul (by exact_mod_cast hM.ne') (by positivity)]
    exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast h)
  rw [div_le_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne']
  linarith

omit [MeasurableSingletonClass B] [DecidableEq B] in
theorem map_partitionName_firstPartition [Nonempty L] [Nonempty B] :
    (bernoulliProductMeasure H L B).map (partitionName (Γ := H) (firstPartition H L B)) =
      (uniformOn (Set.univ : Set L)).map (partitionName (Γ := H) (pointPartition L)) := by
  have hm : Measurable (partitionName (Γ := H) (pointPartition L)) :=
    measurable_partitionName (Γ := H) (fun _ => Measurable.of_discrete) _
  show ((uniformOn (Set.univ : Set L)).prod
    (Measure.infinitePi fun _ : H => uniformOn (Set.univ : Set B))).map
      (partitionName (Γ := H) (pointPartition L) ∘ Prod.fst) = _
  rw [← Measure.map_map hm measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]

theorem relMeasureEntropyOn_bernoulliPartition_le [Infinite H] [Nonempty L] [Nonempty B]
    (V : ℕ → Type) [∀ j, MulAction H (V j)] [∀ j, Finite (V j)] [∀ j, Nonempty (V j)]
    (hinj : ∀ W₀ : Finset H, ∀ᶠ j in atTop, ∀ v : V j,
      Set.InjOn (fun w : H => w • v) (W₀ : Set H)) :
    relMeasureEntropyOn V ((bernoulliProductMeasure H L B).map
      (partitionName (Γ := H) (bernoulliPartition H L B))) id ≤
      ((Real.log (Fintype.card B) : ℝ) : EReal) := by
  classical
  have hact : ∀ h : H, Measurable (h • · : BernoulliProduct H L B → BernoulliProduct H L B) :=
    measurable_bernoulliProduct_smul
  have hmeq := map_partitionName_firstPartition (H := H) (L := L) (B := B)
  have hL0 := relMeasureEntropyOn_point_le_zero V hinj (uniformOn (Set.univ : Set L))
  rw [relMeasureEntropyOn_eq] at hL0
  refine ereal_le_of_forall_pos_le_add fun η hη => ?_
  have hlt := lt_of_le_of_lt hL0 (EReal.coe_pos.2 hη)
  obtain ⟨W, hW⟩ := iInf_lt_iff.1 hlt
  obtain ⟨ε, hε⟩ := iInf_lt_iff.1 hW
  obtain ⟨hε0, hεlt⟩ := iInf_lt_iff.1 hε
  set K : ℝ := (Fintype.card (W → (bernoulliPartition H L B).ι) : ℝ) with hK
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have hε₀ : 0 < ε / (K + 1) := by positivity
  rw [relMeasureEntropyOn_eq]
  refine (iInf_le _ W).trans ((iInf_le _ (ε / (K + 1))).trans ((iInf_le _ hε₀).trans ?_))
  set M : ℕ → ℕ := fun j => ((fun φ : V j → (pointPartition L).ι => id ∘ φ) ''
    measureMicrostatesOn (V j) ((uniformOn (Set.univ : Set L)).map
      (partitionName (Γ := H) (pointPartition L))) W ε).ncard with hMdef
  have hstep : ∀ j, logCard ((fun φ : V j → (bernoulliPartition H L B).ι => id ∘ φ) ''
      measureMicrostatesOn (V j) ((bernoulliProductMeasure H L B).map
        (partitionName (Γ := H) (bernoulliPartition H L B))) W (ε / (K + 1))).ncard /
        (Nat.card (V j) : EReal) ≤ ((Real.log (Fintype.card B) : ℝ) : EReal) +
      logCard (M j) / (Nat.card (V j) : EReal) := by
    intro j
    cases nonempty_fintype (V j)
    refine logCard_div_le_of_le_mul Nat.card_pos Fintype.card_pos ?_
    set S := (fun φ : V j → (pointPartition L).ι => id ∘ φ) ''
      measureMicrostatesOn (V j) ((uniformOn (Set.univ : Set L)).map
        (partitionName (Γ := H) (pointPartition L))) W ε with hS
    have hsub : (fun φ : V j → (bernoulliPartition H L B).ι => id ∘ φ) ''
        measureMicrostatesOn (V j) ((bernoulliProductMeasure H L B).map
          (partitionName (Γ := H) (bernoulliPartition H L B))) W (ε / (K + 1)) ⊆
        (fun p : (V j → (pointPartition L).ι) × (V j → B) =>
          fun v => ((p.1 v : L), p.2 v)) '' (S ×ˢ Set.univ) := by
      rintro _ ⟨φ, hφ, rfl⟩
      refine ⟨(fun v => (φ v).1, fun v => (φ v).2), ⟨⟨fun v => (φ v).1, ?_, rfl⟩, trivial⟩, rfl⟩
      have hlt' : (Fintype.card (W → (bernoulliPartition H L B).ι) : ℝ) * (ε / (K + 1)) < ε := by
        rw [← hK, mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith
      have h := mem_measureMicrostatesOn_comp hact (bernoulliProductMeasure H L B)
        (firstPartition H L B) (bernoulliPartition H L B) Prod.fst rfl (subset_refl W)
        hε₀.le hlt' hφ
      exact Eq.mp (congrArg (fun m => (Prod.fst ∘ φ : V j → (firstPartition H L B).ι) ∈
        measureMicrostatesOn (V j) m W ε) hmeq) h
    calc _ ≤ ((fun p : (V j → (pointPartition L).ι) × (V j → B) =>
          fun v => ((p.1 v : L), p.2 v)) '' (S ×ˢ Set.univ)).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ (S ×ˢ (Set.univ : Set (V j → B))).ncard := Set.ncard_image_le (Set.toFinite _)
      _ = M j * Fintype.card B ^ Nat.card (V j) := by
          rw [Set.ncard_prod, Set.ncard_univ, Nat.card_fun, Nat.card_eq_fintype_card (α := B)]
  calc limsup _ atTop ≤ limsup (fun j => ((Real.log (Fintype.card B) : ℝ) : EReal) +
        logCard (M j) / (Nat.card (V j) : EReal)) atTop :=
        limsup_le_limsup (Eventually.of_forall hstep)
    _ ≤ ((Real.log (Fintype.card B) : ℝ) : EReal) +
        limsup (fun j => logCard (M j) / (Nat.card (V j) : EReal)) atTop :=
        limsup_const_add_le _ _
    _ ≤ ((Real.log (Fintype.card B) : ℝ) : EReal) + (η : EReal) := add_le_add le_rfl hεlt.le
    _ = (η : EReal) + ((Real.log (Fintype.card B) : ℝ) : EReal) := add_comm _ _

end B0195
