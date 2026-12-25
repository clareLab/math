module

public import B0110.CommutatorRegularity
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.Order.LeftRightNhds

@[expose] public section

namespace B0110

open Matrix B0042 B0042.Statements Statements MeasureTheory Filter Topology
open scoped ComplexOrder

noncomputable section

section Continuity

variable {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℕ}

theorem continuous_hermitianCoordinates (x₀ : Idx d) :
    Continuous (hermitianCoordinates x₀) :=
  continuous_pi fun x => continuous_pi fun y => continuous_hermitianCoordinates_apply x₀ x y

theorem continuousOn_mixedModularCommutator (hd : ∀ i, 2 ≤ d i) (X Y : Finset κ) (x₀ : Idx d) :
    ContinuousOn (fun c => mixedModularCommutator X Y (hermitianCoordinates x₀ c))
      {c | (hermitianCoordinates x₀ c).PosDef} := by
  intro c₁ hc₁
  obtain ⟨N, G, hN, hmem, hG, heq, -⟩ := exists_mixedModularCommutator_formula hd X Y hc₁
  have hA := continuous_hermitianCoordinates x₀
  have hNc : hermitianCoordinates x₀ ⁻¹' N ∈ 𝓝 c₁ :=
    hA.continuousAt.preimage_mem_nhds (hN.mem_nhds hmem)
  have h1 : ContinuousAt (fun c => G (hermitianCoordinates x₀ c)) c₁ :=
    (hG.continuousAt (hN.mem_nhds hmem)).comp hA.continuousAt
  have h2 : (fun c => G (hermitianCoordinates x₀ c)) =ᶠ[𝓝 c₁]
      fun c => mixedModularCommutator X Y (hermitianCoordinates x₀ c) := by
    filter_upwards [hNc] with c hc
    exact (heq _ hc (isHermitian_hermitianCoordinates x₀ c)).symm
  exact (h1.congr h2).continuousWithinAt

theorem isOpen_setOf_mixedModularCommutator_ne_zero (hd : ∀ i, 2 ≤ d i) (X Y : Finset κ)
    (x₀ : Idx d) : IsOpen {c | (hermitianCoordinates x₀ c).PosDef ∧
      mixedModularCommutator X Y (hermitianCoordinates x₀ c) ≠ 0} :=
  (continuousOn_mixedModularCommutator hd X Y x₀).isOpen_inter_preimage
    (isOpen_setOf_posDef x₀) isOpen_compl_singleton

theorem analyticAt_mixedModularCommutator_line (hd : ∀ i, 2 ≤ d i) (X Y : Finset κ)
    (x₀ : Idx d) (p v : {q : Idx d × Idx d // q ≠ (x₀, x₀)} → ℝ) {s₀ : ℝ}
    (hs₀ : (hermitianCoordinates x₀ (p + s₀ • v)).PosDef) :
    AnalyticAt ℝ (fun s : ℝ => (mixedModularCommutator X Y
      (hermitianCoordinates x₀ (p + s • v))).re) s₀ := by
  obtain ⟨N, G, hN, hmem, -, heq, hdiff⟩ := exists_mixedModularCommutator_formula hd X Y hs₀
  have hline := hermitianCoordinates_add_smul x₀ p v
  have hopen : IsOpen {s : ℂ | hermitianCoordinates x₀ p + s • (hermitianCoordinates x₀ v -
      hermitianCoordinates x₀ 0) ∈ N} :=
    hN.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have hs₀' : (s₀ : ℂ) ∈ {s : ℂ | hermitianCoordinates x₀ p + s • (hermitianCoordinates x₀ v -
      hermitianCoordinates x₀ 0) ∈ N} := by
    show _ ∈ N
    rw [← hline]
    exact hmem
  have han := ((hdiff _ _).analyticAt (hopen.mem_nhds hs₀')).re_ofReal
  refine han.congr ?_
  have hev : {s : ℝ | hermitianCoordinates x₀ p + (s : ℂ) • (hermitianCoordinates x₀ v -
      hermitianCoordinates x₀ 0) ∈ N} ∈ 𝓝 s₀ :=
    (hopen.preimage Complex.continuous_ofReal).mem_nhds hs₀'
  filter_upwards [hev] with s hs
  have hH : (hermitianCoordinates x₀ p + (s : ℂ) • (hermitianCoordinates x₀ v -
      hermitianCoordinates x₀ 0)).IsHermitian := by
    rw [← hline]
    exact isHermitian_hermitianCoordinates x₀ _
  rw [hline s, heq _ hs hH]

theorem countable_zeros_line (hd : ∀ i, 2 ≤ d i) (X Y : Finset κ) (x₀ : Idx d)
    {p : {q : Idx d × Idx d // q ≠ (x₀, x₀)} → ℝ} (hp : (hermitianCoordinates x₀ p).PosDef)
    (hJ : mixedModularCommutator X Y (hermitianCoordinates x₀ p) ≠ 0)
    (v : {q : Idx d × Idx d // q ≠ (x₀, x₀)} → ℝ) :
    {s : ℝ | (hermitianCoordinates x₀ (p + s • v)).PosDef ∧
      mixedModularCommutator X Y (hermitianCoordinates x₀ (p + s • v)) = 0}.Countable := by
  set I := {s : ℝ | (hermitianCoordinates x₀ (p + s • v)).PosDef}
  set f := fun s : ℝ => (mixedModularCommutator X Y (hermitianCoordinates x₀ (p + s • v))).re
  set Z := {s : ℝ | (hermitianCoordinates x₀ (p + s • v)).PosDef ∧
      mixedModularCommutator X Y (hermitianCoordinates x₀ (p + s • v)) = 0}
  have hIc : IsPreconnected I := (ordConnected_setOf_posDef_line x₀ p v).isPreconnected
  have hf : AnalyticOnNhd ℝ f I := fun s hs =>
    analyticAt_mixedModularCommutator_line hd X Y x₀ p v hs
  have h0 : (0 : ℝ) ∈ I := by
    show (hermitianCoordinates x₀ (p + (0 : ℝ) • v)).PosDef
    rw [zero_smul, add_zero]
    exact hp
  have hf0 : f 0 ≠ 0 := by
    intro h
    apply hJ
    have him := mixedModularCommutator_im X Y (isHermitian_hermitianCoordinates x₀ p)
    have h' : (mixedModularCommutator X Y (hermitianCoordinates x₀ p)).re = 0 := by
      have : f 0 = (mixedModularCommutator X Y (hermitianCoordinates x₀ p)).re := by
        show (mixedModularCommutator X Y (hermitianCoordinates x₀ (p + (0 : ℝ) • v))).re = _
        rw [zero_smul, add_zero]
      rw [← this]
      exact h
    exact Complex.ext h' him
  have hiso : ∀ z ∈ Z, 𝓝[Z ∩ Set.Ioi z] z = ⊥ := by
    intro z hz
    have hev : ∀ᶠ w in 𝓝[≠] z, f w ≠ 0 := by
      by_contra hcon
      rw [not_eventually] at hcon
      have hfreq : ∃ᶠ w in 𝓝[≠] z, f w = 0 := hcon.mono fun w hw => not_not.1 hw
      exact hf0 (hf.eqOn_zero_of_preconnected_of_frequently_eq_zero hIc hz.1 hfreq h0)
    have hsub : Z ∩ Set.Ioi z ⊆ {z}ᶜ := fun w hw => Set.mem_compl_singleton_iff.2 hw.2.ne'
    have h1 : {w | f w ≠ 0} ∈ 𝓝[Z ∩ Set.Ioi z] z := nhdsWithin_mono z hsub hev
    have h2 : Z ∩ Set.Ioi z ∈ 𝓝[Z ∩ Set.Ioi z] z := self_mem_nhdsWithin
    have h3 : {w | f w ≠ 0} ∩ (Z ∩ Set.Ioi z) ⊆ ∅ := fun w hw =>
      (hw.1 (by simp only [f, hw.2.1.2, Complex.zero_re])).elim
    exact empty_mem_iff_bot.1 (mem_of_superset (inter_mem h1 h2) h3)
  refine (countable_setOfPred_isolated_right_within (s := Z)).mono ?_
  intro z hz
  exact Set.mem_sep hz (hiso z hz)

end Continuity

section NullSet

variable {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℕ}

theorem volume_hyperplane {ι : Type} [Fintype ι] [DecidableEq ι] (i₀ : ι) (a : ℝ) :
    volume {c : ι → ℝ | c i₀ = a} = 0 := by
  have hsub : {c : ι → ℝ | c i₀ = a} ⊆
      Set.univ.pi fun i => if i = i₀ then ({a} : Set ℝ) else Set.univ := by
    intro c hc i _
    by_cases h : i = i₀
    · subst h
      simpa using hc
    · simp [h]
  refine measure_mono_null hsub ?_
  rw [volume_pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp)

theorem volume_zero_of_countable_lines {ι : Type} [Fintype ι] [DecidableEq ι] (i₀ : ι)
    (p : ι → ℝ) {Z : Set (ι → ℝ)} (hZ : MeasurableSet Z)
    (hline : ∀ w : ι → ℝ, {s : ℝ | p + s • w ∈ Z}.Countable) : volume Z = 0 := by
  set Ψ : (ι → ℝ) → (ι → ℝ) := fun y => p + y i₀ • Function.update y i₀ 1 with hΨ
  have hupd : Differentiable ℝ (fun y : ι → ℝ => Function.update y i₀ (1 : ℝ)) := by
    rw [differentiable_pi]
    intro i
    by_cases h : i = i₀
    · subst h
      simp only [Function.update_self]
      exact differentiable_const _
    · simp only [Function.update_of_ne h]
      exact differentiable_apply i
  have hΨd : Differentiable ℝ Ψ :=
    (differentiable_const p).add ((differentiable_apply i₀).smul hupd)
  set Z'' := {y : ι → ℝ | y i₀ ≠ 0 ∧ Ψ y ∈ Z}
  have hZ''m : MeasurableSet Z'' :=
    (isOpen_ne_fun (continuous_apply i₀) continuous_const).measurableSet.inter
      (hZ.preimage hΨd.continuous.measurable)
  have hcover : Z ⊆ {c | c i₀ = p i₀} ∪ Ψ '' Z'' := by
    intro c hc
    by_cases h : c i₀ = p i₀
    · exact Or.inl h
    · right
      have ht : c i₀ - p i₀ ≠ 0 := sub_ne_zero.2 h
      have hval : Ψ (Function.update ((c i₀ - p i₀)⁻¹ • (c - p)) i₀ (c i₀ - p i₀)) = c := by
        funext i
        simp only [hΨ, Function.update_self, Function.update_idem, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        by_cases hi : i = i₀
        · subst hi
          simp only [Function.update_self]
          ring
        · simp only [Function.update_of_ne hi, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          rw [← mul_assoc, mul_inv_cancel₀ ht, one_mul]
          ring
      refine ⟨Function.update ((c i₀ - p i₀)⁻¹ • (c - p)) i₀ (c i₀ - p i₀), ⟨?_, ?_⟩, hval⟩
      · simp only [Function.update_self]
        exact ht
      · rw [hval]
        exact hc
  have hZ'' : volume Z'' = 0 := by
    set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) (fun i => i ≠ i₀)
    have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => (volume : Measure ℝ))
      (fun i => i ≠ i₀)
    have he : ∀ (y' : {i // i ≠ i₀} → ℝ) (f : {i // ¬ i ≠ i₀} → ℝ) (i : ι),
        e.symm (y', f) i = if h : i ≠ i₀ then y' ⟨i, h⟩ else f ⟨i, h⟩ := fun _ _ _ => rfl
    have hpre := hmp.symm.measure_preimage_equiv Z''
    change Measure.pi (fun _ : ι => (volume : Measure ℝ)) Z'' = 0
    rw [← hpre]
    refine (Measure.measure_prod_null (hZ''m.preimage e.symm.measurable)).2
      (Eventually.of_forall fun y' => ?_)
    have : Nonempty {i : ι // ¬ i ≠ i₀} := ⟨⟨i₀, fun h => h rfl⟩⟩
    set g : ({i : ι // ¬ i ≠ i₀} → ℝ) → ℝ := fun f => f ⟨i₀, fun h => h rfl⟩ with hg_def
    have hg : Function.Injective g := by
      intro f₁ f₂ h
      funext ⟨i, hi⟩
      have hii : i = i₀ := not_not.1 hi
      subst hii
      exact h
    set w := Function.update (e.symm (y', 0)) i₀ 1 with hw_def
    have hsub : Prod.mk y' ⁻¹' (e.symm ⁻¹' Z'') ⊆ g ⁻¹' {s : ℝ | p + s • w ∈ Z} := by
      intro f hf
      have hf' : e.symm (y', f) ∈ Z'' := hf
      have hw : Function.update (e.symm (y', f)) i₀ 1 = w := by
        funext i
        by_cases hi : i = i₀
        · subst hi
          simp [hw_def]
        · simp [hw_def, he, hi]
      have hs : e.symm (y', f) i₀ = g f := by
        simp [he, hg_def]
      show p + g f • w ∈ Z
      rw [← hs, ← hw]
      exact hf'.2
    exact measure_mono_null hsub (((hline w).preimage hg).measure_zero _)
  refine measure_mono_null hcover (measure_union_null (volume_hyperplane i₀ (p i₀)) ?_)
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero (μ := volume)
    hΨd.differentiableOn hZ''

end NullSet

section Generic

theorem exists_ne_idx {κ : Type} [DecidableEq κ] {d : κ → ℕ} (hd : ∀ i, 2 ≤ d i) (β : κ)
    (x₀ : Idx d) : ∃ x₁ : Idx d, x₁ ≠ x₀ := by
  refine ⟨Function.update x₀ β ⟨if (x₀ β).val = 0 then 1 else 0, by
    have := hd β
    split_ifs <;> omega⟩, fun h => ?_⟩
  have h' := congrFun h β
  rw [Function.update_self] at h'
  have h'' := congrArg Fin.val h'
  simp only at h''
  split_ifs at h'' with h0 <;> omega

variable {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℕ}

theorem measurableSet_mixedModularCommutator_eq_zero (hd : ∀ i, 2 ≤ d i) (X Y : Finset κ)
    (x₀ : Idx d) : MeasurableSet {c | (hermitianCoordinates x₀ c).PosDef ∧
      mixedModularCommutator X Y (hermitianCoordinates x₀ c) = 0} := by
  have h : {c | (hermitianCoordinates x₀ c).PosDef ∧
      mixedModularCommutator X Y (hermitianCoordinates x₀ c) = 0} =
      {c | (hermitianCoordinates x₀ c).PosDef} \ {c | (hermitianCoordinates x₀ c).PosDef ∧
        mixedModularCommutator X Y (hermitianCoordinates x₀ c) ≠ 0} :=
    Set.ext fun _ => ⟨fun h => ⟨h.1, fun h' => h'.2 h.2⟩,
      fun h => ⟨h.1, not_not.1 fun h' => h.2 ⟨h.1, h'⟩⟩⟩
  rw [h]
  exact (isOpen_setOf_posDef x₀).measurableSet.diff
    (isOpen_setOf_mixedModularCommutator_ne_zero hd X Y x₀).measurableSet

theorem subset_closure_mixedModularCommutator_ne_zero (X Y : Finset κ) (x₀ : Idx d)
    (hnull : volume {c | (hermitianCoordinates x₀ c).PosDef ∧
      mixedModularCommutator X Y (hermitianCoordinates x₀ c) = 0} = 0) :
    {c | (hermitianCoordinates x₀ c).PosDef} ⊆
      closure {c | (hermitianCoordinates x₀ c).PosDef ∧
        mixedModularCommutator X Y (hermitianCoordinates x₀ c) ≠ 0} := by
  intro c hc
  rw [mem_closure_iff_nhds]
  intro t ht
  by_contra hne
  have hWo : IsOpen (interior t ∩ {c | (hermitianCoordinates x₀ c).PosDef}) :=
    isOpen_interior.inter (isOpen_setOf_posDef x₀)
  have hcW : c ∈ interior t ∩ {c | (hermitianCoordinates x₀ c).PosDef} :=
    ⟨mem_interior_iff_mem_nhds.2 ht, hc⟩
  have hWsub : interior t ∩ {c | (hermitianCoordinates x₀ c).PosDef} ⊆
      {c | (hermitianCoordinates x₀ c).PosDef ∧
        mixedModularCommutator X Y (hermitianCoordinates x₀ c) = 0} := by
    intro w hw
    refine ⟨hw.2, not_not.1 fun hJw => hne ⟨w, interior_subset hw.1, hw.2, hJw⟩⟩
  have hpos := hWo.measure_pos volume ⟨c, hcW⟩
  rw [measure_mono_null hWsub hnull] at hpos
  exact lt_irrefl _ hpos

theorem generic_modular_commutator : GenericModularCommutator := by
  intro κ _ _ d X Y x₀ hd
  refine ⟨⟨fun h => nonempty_of_mixedModularCommutator_ne_zero h.choose_spec.2.2,
      fun h => exists_posDef_mixedModularCommutator_ne_zero hd h.1 h.2.1 h.2.2⟩,
    fun h1 h2 h3 => ?_⟩
  obtain ⟨ρ, hρ, htr, hJ⟩ := exists_posDef_mixedModularCommutator_ne_zero hd h1 h2 h3
  have hp : hermitianCoordinates x₀ (hermitianCoordinatesInv x₀ ρ) = ρ :=
    hermitianCoordinates_hermitianCoordinatesInv x₀ hρ.isHermitian htr
  have hpD : (hermitianCoordinates x₀ (hermitianCoordinatesInv x₀ ρ)).PosDef := by
    rw [hp]
    exact hρ
  have hpJ : mixedModularCommutator X Y
      (hermitianCoordinates x₀ (hermitianCoordinatesInv x₀ ρ)) ≠ 0 := by
    rw [hp]
    exact hJ
  obtain ⟨β, -⟩ := h1
  obtain ⟨x₁, hx₁⟩ := exists_ne_idx hd β x₀
  have hnull := volume_zero_of_countable_lines
    (⟨(x₁, x₀), fun h => hx₁ (Prod.ext_iff.1 h).1⟩ : {q : Idx d × Idx d // q ≠ (x₀, x₀)})
    (hermitianCoordinatesInv x₀ ρ) (measurableSet_mixedModularCommutator_eq_zero hd X Y x₀)
    fun w => countable_zeros_line hd X Y x₀ hpD hpJ w
  exact ⟨isOpen_setOf_mixedModularCommutator_ne_zero hd X Y x₀,
    subset_closure_mixedModularCommutator_ne_zero X Y x₀ hnull, hnull⟩

end Generic

end

end B0110
