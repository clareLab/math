module

public import B0135.Coinduction.MeasureUpper
public import B0135.PartitionEntropy.Names
public import Mathlib.MeasureTheory.Measure.Comap

@[expose] public section

namespace B0135

open MeasureTheory Finset

variable {G : Type*} [Group G] {H : Subgroup G} {Z : Type*} [MulAction H Z] [MeasurableSpace Z]

omit [MeasurableSpace Z] in
theorem coinducedSpace_smul_apply (g : G) (y : CoinducedSpace H Z) (x : G) :
    (g • y).1 x = y.1 (g⁻¹ * x) :=
  rfl

theorem cosetOffset_out (c : G ⧸ H) : cosetOffset H c.out = 1 := by
  apply Subtype.ext
  rw [coe_cosetOffset, QuotientGroup.out_eq', inv_mul_cancel, Subgroup.coe_one]

omit [MeasurableSpace Z] in
theorem coinducedSpace_apply_eq_smul (y : CoinducedSpace H Z) (g : G) :
    y.1 g = (cosetOffset H g)⁻¹ • y.1 ((g : G ⧸ H).out) := by
  have h := y.2 ((g : G ⧸ H).out) (cosetOffset H g)
  have e : (g : G ⧸ H).out * (cosetOffset H g : G) = g := by
    rw [coe_cosetOffset, mul_inv_cancel_left]
  rw [e] at h
  exact h

noncomputable def coinducedSpaceMk (z : G ⧸ H → Z) : CoinducedSpace H Z :=
  ⟨fun g => (cosetOffset H g)⁻¹ • z (g : G ⧸ H), fun g h => by
    simp only [mk_mul_of_mem, cosetOffset_mul, mul_inv_rev, mul_smul]⟩

theorem measurable_coinducedSpace_apply (x : G) : Measurable fun y : CoinducedSpace H Z => y.1 x :=
  (measurable_pi_apply x).comp measurable_subtype_coe

noncomputable def coinducedSpaceEquiv (hact : ∀ h : H, Measurable (h • · : Z → Z)) :
    CoinducedSpace H Z ≃ᵐ (G ⧸ H → Z) where
  toFun y c := y.1 c.out
  invFun := coinducedSpaceMk
  left_inv y := by
    apply Subtype.ext
    funext g
    show (cosetOffset H g)⁻¹ • y.1 ((g : G ⧸ H).out) = y.1 g
    rw [coinducedSpace_apply_eq_smul y g]
  right_inv z := by
    funext c
    show (cosetOffset H c.out)⁻¹ • z (c.out : G ⧸ H) = z c
    rw [cosetOffset_out, inv_one, one_smul, QuotientGroup.out_eq']
  measurable_toFun := measurable_pi_iff.2 fun c => measurable_coinducedSpace_apply c.out
  measurable_invFun := by
    show Measurable fun z : G ⧸ H → Z => coinducedSpaceMk z
    exact (measurable_pi_iff.2 fun g => (hact _).comp (measurable_pi_apply _)).subtype_mk

theorem coinducedSpaceMeasure_eq_map (hact : ∀ h : H, Measurable (h • · : Z → Z)) (μ : Measure Z)
    [IsProbabilityMeasure μ] :
    coinducedSpaceMeasure H μ =
      (Measure.infinitePi fun _ : G ⧸ H => μ).map (coinducedSpaceEquiv hact).symm := by
  rw [MeasurableEquiv.map_symm]
  rfl

theorem isProbabilityMeasure_coinducedSpaceMeasure (hact : ∀ h : H, Measurable (h • · : Z → Z))
    (μ : Measure Z) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (coinducedSpaceMeasure H μ) := by
  rw [coinducedSpaceMeasure_eq_map hact]
  infer_instance

theorem measurable_coinducedSpace_smul (g : G) :
    Measurable (g • · : CoinducedSpace H Z → CoinducedSpace H Z) := by
  show Measurable fun y : CoinducedSpace H Z => (⟨fun x => y.1 (g⁻¹ * x),
    fun x h => by simpa [mul_assoc] using y.2 (g⁻¹ * x) h⟩ : CoinducedSpace H Z)
  exact (measurable_pi_iff.2 fun x => measurable_coinducedSpace_apply (g⁻¹ * x)).subtype_mk

abbrev FinitePartition.join {X : Type*} [MeasurableSpace X] (α β : FinitePartition X) :
    FinitePartition X where
  ι := α.ι × β.ι
  cell x := (α.cell x, β.cell x)
  measurable i := by
    have e : (fun x => (α.cell x, β.cell x)) ⁻¹' {i} = α.cell ⁻¹' {i.1} ∩ β.cell ⁻¹' {i.2} := by
      ext x
      simp [Prod.ext_iff]
    rw [e]
    exact (α.measurable _).inter (β.measurable _)

def liftPartition (ζ : FinitePartition Z) : FinitePartition (CoinducedSpace H Z) where
  ι := ζ.ι
  cell y := ζ.cell (y.1 1)
  measurable i :=
    ((measurable_cell ζ).comp (measurable_coinducedSpace_apply 1)) (measurableSet_singleton i)

theorem partitionName_liftPartition (ζ : FinitePartition Z) (y : CoinducedSpace H Z) (g : G) :
    partitionName (Γ := G) (liftPartition ζ) y g = ζ.cell (y.1 g) := by
  show ζ.cell (y.1 (g⁻¹⁻¹ * 1)) = ζ.cell (y.1 g)
  rw [inv_inv, mul_one]

theorem map_partitionName_liftPartition (hact : ∀ h : H, Measurable (h • · : Z → Z))
    (μ : Measure Z) [IsProbabilityMeasure μ] (ζ : FinitePartition Z)
    [IsProbabilityMeasure (μ.map (partitionName (Γ := H) ζ))] :
    (coinducedSpaceMeasure H μ).map (partitionName (Γ := G) (liftPartition ζ)) =
      coinducedShiftMeasure H (μ.map (partitionName (Γ := H) ζ)) := by
  have hm : Measurable fun (z : G ⧸ H → Z) (c : G ⧸ H) => partitionName (Γ := H) ζ (z c) :=
    measurable_pi_iff.2 fun c => (measurable_partitionName hact ζ).comp (measurable_pi_apply c)
  have e : partitionName (Γ := G) (liftPartition ζ) ∘ (coinducedSpaceEquiv hact).symm =
      (fun (x : G ⧸ H → H → ζ.ι) (g : G) => x (g : G ⧸ H) (cosetOffset H g)) ∘
        (fun (z : G ⧸ H → Z) (c : G ⧸ H) => partitionName (Γ := H) ζ (z c)) := by
    funext z g
    simp only [Function.comp, partitionName_liftPartition]
    rfl
  have key : (coinducedSpaceMeasure H μ).map (partitionName (Γ := G) (liftPartition ζ)) =
      ((Measure.infinitePi fun _ : G ⧸ H => μ).map
        fun (z : G ⧸ H → Z) (c : G ⧸ H) => partitionName (Γ := H) ζ (z c)).map
          fun (x : G ⧸ H → H → ζ.ι) (g : G) => x (g : G ⧸ H) (cosetOffset H g) := by
    rw [Measure.map_map measurable_coinducedShiftMap hm, coinducedSpaceMeasure_eq_map hact,
      Measure.map_map (measurable_partitionName measurable_coinducedSpace_smul _)
        (coinducedSpaceEquiv hact).symm.measurable, e]
    rfl
  rw [key]
  exact congrArg
    (Measure.map fun (x : G ⧸ H → H → ζ.ι) (g : G) => x (g : G ⧸ H) (cosetOffset H g))
    (Measure.infinitePi_map_pi (fun _ : G ⧸ H => μ) fun _ => measurable_partitionName hact ζ)

theorem coinducedSpaceMeasure_map_smul (hact : ∀ h : H, Measurable (h • · : Z → Z)) (μ : Measure Z)
    [IsProbabilityMeasure μ] (hμ : ∀ h : H, μ.map (h • ·) = μ) (g : G) :
    (coinducedSpaceMeasure H μ).map (g • ·) = coinducedSpaceMeasure H μ := by
  set e := coinducedSpaceEquiv (G := G) hact
  set M := Measure.infinitePi fun _ : G ⧸ H => μ
  set T : (G ⧸ H → Z) → G ⧸ H → Z := e ∘ (g • · : CoinducedSpace H Z → CoinducedSpace H Z) ∘ e.symm
  have hT : Measurable T :=
    e.measurable.comp ((measurable_coinducedSpace_smul g).comp e.symm.measurable)
  have hTapp : ∀ (z : G ⧸ H → Z) (c : G ⧸ H), T z c =
      (cosetOffset H (g⁻¹ * c.out))⁻¹ • z (g⁻¹ • c) := by
    intro z c
    have hq : ((g⁻¹ * c.out : G) : G ⧸ H) = g⁻¹ • c := MulAction.Quotient.mk_smul_out H g⁻¹ c
    show (cosetOffset H (g⁻¹ * c.out))⁻¹ • z ((g⁻¹ * c.out : G) : G ⧸ H) = _
    rw [hq]
  have hMT : M.map T = M := by
    classical
    refine (Measure.eq_infinitePi _ fun s t ht => ?_)
    rw [Measure.map_apply hT (.pi s.countable_toSet fun _ _ => ht _)]
    set t' : G ⧸ H → Set Z := fun c' =>
      (fun w => (cosetOffset H (g⁻¹ * (g • c').out))⁻¹ • w) ⁻¹' t (g • c')
    have hpre : T ⁻¹' (s : Set (G ⧸ H)).pi t =
        ((s.image fun c => g⁻¹ • c : Finset (G ⧸ H)) : Set (G ⧸ H)).pi t' := by
      ext z
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_image, t',
        forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, smul_inv_smul, hTapp]
    have ht' : ∀ c', MeasurableSet (t' c') := fun c' => (hact _) (ht _)
    rw [hpre, Measure.infinitePi_pi (fun _ : G ⧸ H => μ) fun c' _ => ht' c',
      Finset.prod_image fun c _ c' _ h => by simpa using h]
    refine Finset.prod_congr rfl fun c _ => ?_
    simp only [t', smul_inv_smul]
    rw [← Measure.map_apply (hact _) (ht c), hμ]
  rw [coinducedSpaceMeasure_eq_map hact,
    Measure.map_map (measurable_coinducedSpace_smul g) e.symm.measurable]
  have e2 : (g • · : CoinducedSpace H Z → CoinducedSpace H Z) ∘ e.symm = e.symm ∘ T := by
    funext z
    simp only [Function.comp, T, MeasurableEquiv.symm_apply_apply]
  rw [e2, ← Measure.map_map e.symm.measurable hT, hMT]

end B0135
