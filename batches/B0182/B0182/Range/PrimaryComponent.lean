module

public import B0182.Range.Generation
public import B0182.Range.Density
public import B0182.Range.CountablyGenerated
public import B0182.HostKra.Seminorm
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.RingTheory.Coprime.Lemmas

@[expose] public section

namespace B0182

open Finset MeasureTheory Filter
open scoped BigOperators ComplexConjugate ENNReal

section Factor

variable {Γ Γ' X Z : Type*} [AddCommGroup Γ] [AddCommGroup Γ'] [MeasurableSpace X]
  [MeasurableSpace Z] [AddAction Γ X] [AddAction Γ' Z] {μ : Measure X} (ι : Γ' →+ Γ)
  {π : X → Z}

theorem cubeAverage_map_comp [MeasurableConstVAdd Γ' Z] (hι : Function.Injective ι)
    (hπ : Measurable π) (hequiv : ∀ a x, π (ι a +ᵥ x) = a +ᵥ π x) (H : AddSubgroup Γ')
    [Fintype H] [Fintype (H.map ι)] (s : ℕ) {f : Z → ℂ} (hf : Measurable f) :
    Statements.cubeAverage (Measure.map π μ) H s f =
      Statements.cubeAverage μ (H.map ι) s (f ∘ π) := by
  let e := AddSubgroup.equivMapOfInjective H ι hι
  unfold Statements.cubeAverage
  congr 1
  refine Fintype.expect_equiv (Equiv.piCongrRight fun _ => e.toEquiv) _ _ fun h => ?_
  change ∫ z, cubeProduct f (fun i => (h i : Γ')) z ∂(Measure.map π μ) =
    ∫ x, cubeProduct (f ∘ π)
      (fun i => (((Equiv.piCongrRight fun _ => e.toEquiv) h i : H.map ι) : Γ)) x ∂μ
  rw [integral_map hπ.aemeasurable (measurable_cubeProduct hf _).aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hsum : ∀ ω : Fin s → Bool, ι (∑ i, if ω i then (h i : Γ') else 0) =
      ∑ i, if ω i then (((Equiv.piCongrRight fun _ => e.toEquiv) h i : H.map ι) : Γ) else 0 := by
    intro ω
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · rfl
    · exact map_zero ι
  simp only [cubeProduct, Function.comp]
  refine Finset.prod_congr rfl fun ω _ => ?_
  rw [← hsum ω, hequiv]

variable [MeasurableConstVAdd Γ X] [VAddInvariantMeasure Γ X μ] (K : AddSubgroup Γ)

omit [MeasurableConstVAdd Γ X] in
theorem vaddInvariantMeasure_map_of_equiv [MeasurableConstVAdd Γ' Z] (hπ : Measurable π)
    (hequiv : ∀ a x, π (ι a +ᵥ x) = a +ᵥ π x) :
    VAddInvariantMeasure Γ' Z (Measure.map π μ) :=
  ⟨fun b E hE => by
    rw [Measure.map_apply hπ (measurable_const_vadd b hE), Measure.map_apply hπ hE]
    have e : π ⁻¹' ((b +ᵥ ·) ⁻¹' E) = (ι b +ᵥ ·) ⁻¹' (π ⁻¹' E) := by
      ext x
      simp only [Set.mem_preimage, hequiv]
    rw [e, measure_preimage_vadd]⟩

theorem isOfOrderAtMost_map [IsProbabilityMeasure μ] [MeasurableConstVAdd Γ' Z]
    (hι : Function.Injective ι) (hπ : Measurable π) (hequiv : ∀ a x, π (ι a +ᵥ x) = a +ᵥ π x)
    {k : ℕ} (hord : Statements.IsOfOrderAtMost Γ μ k) :
    Statements.IsOfOrderAtMost Γ' (Measure.map π μ) k := by
  intro f hf h0
  obtain ⟨g, C, hg, hC, hfg⟩ := exists_measurable_bound_ae_eq hf
  have := vaddInvariantMeasure_map_of_equiv ι hπ hequiv (μ := μ)
  rw [ghkPow_congr_ae (k + 1) hfg] at h0
  have hgπ : Measurable (g ∘ π) := hg.comp hπ
  have hCπ : ∀ x, ‖(g ∘ π) x‖ ≤ C := fun x => hC (π x)
  have hle : Statements.ghkPow (Γ := Γ) μ (k + 1) (g ∘ π) ≤
      Statements.ghkPow (Γ := Γ') (Measure.map π μ) (k + 1) g := by
    unfold Statements.ghkPow
    have : Nonempty {H : AddSubgroup Γ' // Finite H} := ⟨⟨⊥, inferInstance⟩⟩
    refine le_ciInf fun H => ?_
    have hfin : Finite (H.1.map ι) :=
      @Finite.of_equiv _ _ H.2 (AddSubgroup.equivMapOfInjective H.1 ι hι).toEquiv
    refine (ciInf_le (bddBelow_cubeAverage k hgπ hCπ) ⟨H.1.map ι, hfin⟩).trans_eq ?_
    exact (@cubeAverage_map_comp Γ Γ' X Z _ _ _ _ _ _ μ ι π _ hι hπ hequiv H.1
      (@Fintype.ofFinite _ H.2) (@Fintype.ofFinite _ hfin) (k + 1) g hg).symm
  have h1 : Statements.ghkPow (Γ := Γ) μ (k + 1) (g ∘ π) = 0 :=
    le_antisymm (hle.trans h0.le) (ghkPow_nonneg k hgπ hCπ)
  have h2 := hord (g ∘ π) (memLp_top_of_bound hgπ.aestronglyMeasurable C (ae_of_all _ hCπ)) h1
  have h3 : g =ᵐ[Measure.map π μ] 0 :=
    (ae_map_iff hπ.aemeasurable (measurableSet_eq_fun hg measurable_zero)).2 h2
  exact hfg.trans h3

omit [MeasurableSpace Z] in
theorem ae_apply_vadd_eq (hequiv : ∀ a x, π (ι a +ᵥ x) = a +ᵥ π x)
    (hK : ∀ δ ∈ K, ∀ᵐ x ∂μ, π (δ +ᵥ x) = π x) {γ : Γ} {a : Γ'} (h : γ - ι a ∈ K) :
    ∀ᵐ x ∂μ, π (γ +ᵥ x) = a +ᵥ π x := by
  have h1 : ∀ᵐ x ∂μ, π ((γ - ι a) +ᵥ (ι a +ᵥ x)) = π (ι a +ᵥ x) :=
    (measurePreserving_vadd (ι a) μ).quasiMeasurePreserving.ae (hK _ h)
  filter_upwards [h1] with x hx
  rw [← hequiv, ← hx, vadd_vadd, sub_add_cancel]

theorem isErgodicAction_map (hπ : Measurable π) (hequiv : ∀ a x, π (ι a +ᵥ x) = a +ᵥ π x)
    (hK : ∀ δ ∈ K, ∀ᵐ x ∂μ, π (δ +ᵥ x) = π x) (hcover : ∀ γ : Γ, ∃ a : Γ', γ - ι a ∈ K)
    (herg : Statements.IsErgodicAction Γ μ) :
    Statements.IsErgodicAction Γ' (Measure.map π μ) := by
  intro E hE hinv
  have hmp : MeasurePreserving π μ (Measure.map π μ) := ⟨hπ, rfl⟩
  have hS : ∀ γ : Γ, (γ +ᵥ ·) ⁻¹' (π ⁻¹' E) =ᵐ[μ] π ⁻¹' E := by
    intro γ
    obtain ⟨a, ha⟩ := hcover γ
    have h1 : (γ +ᵥ ·) ⁻¹' (π ⁻¹' E) =ᵐ[μ] π ⁻¹' ((a +ᵥ ·) ⁻¹' E) := by
      filter_upwards [ae_apply_vadd_eq ι K hequiv hK ha] with x hx
      change π (γ +ᵥ x) ∈ E ↔ a +ᵥ π x ∈ E
      rw [hx]
    exact h1.trans (hmp.quasiMeasurePreserving.preimage_ae_eq (hinv a))
  rcases herg _ (hπ hE) hS with h | h
  · left
    rw [Measure.map_apply hπ hE]
    exact h
  · right
    rw [Measure.map_apply hπ hE.compl]
    exact h

theorem isPolynomial_comp_of_cover (hπ : Measurable π) (hequiv : ∀ a x, π (ι a +ᵥ x) = a +ᵥ π x)
    (hK : ∀ δ ∈ K, ∀ᵐ x ∂μ, π (δ +ᵥ x) = π x) (hcover : ∀ γ : Γ, ∃ a : Γ', γ - ι a ∈ K) {k : ℕ}
    {Q : Z → UnitAddCircle} (hQ : Statements.IsPolynomial Γ' (Measure.map π μ) k Q) :
    Statements.IsPolynomial Γ μ k fun x => Q (π x) := by
  refine ⟨hQ.1.comp hπ, fun γ => ?_⟩
  choose a ha using fun i => hcover (γ i)
  have h1 : ∀ᵐ x ∂μ, ∀ S : Finset (Fin (k + 1)),
      π ((∑ j ∈ S, γ j) +ᵥ x) = (∑ j ∈ S, a j) +ᵥ π x :=
    ae_all_iff.2 fun S => ae_apply_vadd_eq ι K hequiv hK (by
      rw [map_sum, ← Finset.sum_sub_distrib]
      exact sum_mem fun j _ => ha j)
  have h2 : ∀ᵐ x ∂μ, ∑ S : Finset (Fin (k + 1)),
      ((-1 : ℤ) ^ (k + 1 - S.card)) • Q ((∑ j ∈ S, a j) +ᵥ π x) = 0 :=
    ae_of_ae_map hπ.aemeasurable (hQ.2 a)
  filter_upwards [h1, h2] with x hx1 hx2
  simp only [hx1]
  exact hx2

theorem exists_approx_comp [IsProbabilityMeasure μ] (hπ : Measurable π)
    (hequiv : ∀ a x, π (ι a +ᵥ x) = a +ᵥ π x) (hK : ∀ δ ∈ K, ∀ᵐ x ∂μ, π (δ +ᵥ x) = π x)
    (hcover : ∀ γ : Γ, ∃ a : Γ', γ - ι a ∈ K) {k : ℕ}
    (hZ : Statements.IsAbramov Γ' (Measure.map π μ) k) {g : Z → ℂ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ z, ‖g z‖ ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (c : Fin n → ℂ) (R : Fin n → X → UnitAddCircle),
      (∀ i, Statements.IsPolynomial Γ μ k (R i)) ∧
        eLpNorm (fun x => g (π x) - ∑ i, c i * (AddCircle.toCircle (R i x) : ℂ)) 2 μ <
          ENNReal.ofReal ε := by
  have : IsProbabilityMeasure (Measure.map π μ) :=
    (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).2 inferInstance
  obtain ⟨n, c, Q, hQ, hlt⟩ := hZ g (memLp_two_of_bound hg hC) ε hε
  refine ⟨n, c, fun i x => Q i (π x),
    fun i => isPolynomial_comp_of_cover ι K hπ hequiv hK hcover (hQ i), ?_⟩
  have hmeas : AEStronglyMeasurable (fun z => g z - ∑ i, c i * (AddCircle.toCircle (Q i z) : ℂ))
      (Measure.map π μ) :=
    (hg.sub (measurable_sum_mul_toCircle c fun i => (hQ i).1)).aestronglyMeasurable
  calc eLpNorm (fun x => g (π x) - ∑ i, c i * (AddCircle.toCircle (Q i (π x)) : ℂ)) 2 μ
      = eLpNorm ((fun z => g z - ∑ i, c i * (AddCircle.toCircle (Q i z) : ℂ)) ∘ π) 2 μ := rfl
    _ = eLpNorm (fun z => g z - ∑ i, c i * (AddCircle.toCircle (Q i z) : ℂ)) 2
          (Measure.map π μ) := (eLpNorm_map_measure hmeas hπ.aemeasurable).symm
    _ < ENNReal.ofReal ε := hlt

end Factor

section Coding

variable {Γ Γ' X : Type*} [AddCommGroup Γ] [AddCommGroup Γ'] [MeasurableSpace X] [AddAction Γ X]
  (ι : Γ' →+ Γ)

noncomputable def orbitIndicator (A : Set X) (x : X) : Γ' → ℝ := fun a =>
  A.indicator 1 (ι a +ᵥ x)

attribute [local instance] shiftAction

omit [MeasurableSpace X] in
theorem orbitIndicator_vadd (A : Set X) (b : Γ') (x : X) :
    orbitIndicator ι A (ι b +ᵥ x) = b +ᵥ orbitIndicator ι A x := by
  funext a
  change A.indicator 1 (ι a +ᵥ (ι b +ᵥ x)) = A.indicator 1 (ι (a + b) +ᵥ x)
  rw [vadd_vadd, map_add]

omit [MeasurableSpace X] in
theorem indicator_orbitIndicator (A : Set X) (x : X) :
    {z : Γ' → ℝ | z 0 = 1}.indicator (fun _ => (1 : ℂ)) (orbitIndicator ι A x) =
      A.indicator (fun _ => (1 : ℂ)) x := by
  by_cases hx : x ∈ A <;> simp [orbitIndicator, hx]

variable [MeasurableConstVAdd Γ X]

theorem measurable_orbitIndicator {A : Set X} (hA : MeasurableSet A) :
    Measurable (orbitIndicator ι A) :=
  measurable_pi_iff.2 fun a => (measurable_one.indicator hA).comp (measurable_const_vadd (ι a))

theorem orbitIndicator_ae_vadd {μ : Measure X} [VAddInvariantMeasure Γ X μ] [Countable Γ']
    {A : Set X} {δ : Γ} (hA : (δ +ᵥ ·) ⁻¹' A =ᵐ[μ] A) :
    ∀ᵐ x ∂μ, orbitIndicator ι A (δ +ᵥ x) = orbitIndicator ι A x := by
  have h : ∀ a : Γ', ∀ᵐ x ∂μ,
      A.indicator (1 : X → ℝ) (ι a +ᵥ (δ +ᵥ x)) = A.indicator 1 (ι a +ᵥ x) := by
    intro a
    have h1 : ∀ᵐ x ∂μ, (δ +ᵥ (ι a +ᵥ x) ∈ A ↔ ι a +ᵥ x ∈ A) :=
      (measurePreserving_vadd (ι a) μ).quasiMeasurePreserving.ae
        (p := fun y => (δ +ᵥ y ∈ A ↔ y ∈ A)) (Filter.eventuallyEqSet_iff.1 hA)
    filter_upwards [h1] with x hx
    rw [vadd_vadd, add_comm, ← vadd_vadd]
    by_cases h2 : ι a +ᵥ x ∈ A
    · rw [Set.indicator_of_mem h2, Set.indicator_of_mem (hx.2 h2), Pi.one_apply, Pi.one_apply]
    · rw [Set.indicator_of_notMem h2, Set.indicator_of_notMem fun h3 => h2 (hx.1 h3)]
  filter_upwards [ae_all_iff.2 h] with x hx
  funext a
  exact hx a

end Coding

section Approximation

attribute [local instance] shiftAction

variable {Γ Γ' X : Type*} [AddCommGroup Γ] [AddCommGroup Γ'] [Countable Γ'] [MeasurableSpace X]
  [AddAction Γ X] {μ : Measure X}

theorem exists_approx_indicator_of_invariant (ι : Γ' →+ Γ) (hι : Function.Injective ι)
    (K : AddSubgroup Γ) (hcover : ∀ γ : Γ, ∃ a : Γ', γ - ι a ∈ K)
    (hsys : Statements.IsSystem Γ μ) (herg : Statements.IsErgodicAction Γ μ) {k : ℕ}
    (hord : Statements.IsOfOrderAtMost Γ μ k)
    (hZ : ∀ ν : Measure (Γ' → ℝ), Statements.IsSystem Γ' ν → Statements.IsErgodicAction Γ' ν →
      Statements.IsOfOrderAtMost Γ' ν k → Statements.IsAbramov Γ' ν k)
    {A : Set X} (hA : MeasurableSet A) (hinv : ∀ δ ∈ K, (δ +ᵥ ·) ⁻¹' A =ᵐ[μ] A) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (n : ℕ) (c : Fin n → ℂ) (R : Fin n → X → UnitAddCircle),
      (∀ i, Statements.IsPolynomial Γ μ k (R i)) ∧
        eLpNorm (fun x => A.indicator (fun _ => (1 : ℂ)) x -
          ∑ i, c i * (AddCircle.toCircle (R i x) : ℂ)) 2 μ < ENNReal.ofReal ε := by
  have := hsys.isProbabilityMeasure
  have := hsys.measurableConstVAdd
  have := hsys.vaddInvariantMeasure
  have : MeasurableConstVAdd Γ' (Γ' → ℝ) := measurableConstVAdd_pi_shift ℝ
  have hπ := measurable_orbitIndicator ι hA
  have hequiv := orbitIndicator_vadd ι A
  have hK : ∀ δ ∈ K, ∀ᵐ x ∂μ, orbitIndicator ι A (δ +ᵥ x) = orbitIndicator ι A x :=
    fun δ hδ => orbitIndicator_ae_vadd ι (hinv δ hδ)
  have hinvν := vaddInvariantMeasure_map_of_equiv (μ := μ) ι hπ hequiv
  have hsysν : Statements.IsSystem Γ' (Measure.map (orbitIndicator ι A) μ) :=
    ⟨inferInstance, (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).2 inferInstance,
      inferInstance, hinvν⟩
  have hg : Measurable ({z : Γ' → ℝ | z 0 = 1}.indicator fun _ => (1 : ℂ)) :=
    measurable_const.indicator (measurable_pi_apply 0 (measurableSet_singleton 1))
  have hC : ∀ z, ‖({z : Γ' → ℝ | z 0 = 1}.indicator (fun _ => (1 : ℂ))) z‖ ≤ 1 := by
    intro z
    classical
    simp only [Set.indicator_apply]
    split_ifs <;> simp
  obtain ⟨n, c, R, hR, hlt⟩ := exists_approx_comp ι K hπ hequiv hK hcover
    (hZ _ hsysν (isErgodicAction_map ι K hπ hequiv hK hcover herg)
      (isOfOrderAtMost_map ι hι hπ hequiv hord)) hg hC hε
  refine ⟨n, c, R, hR, ?_⟩
  simpa only [indicator_orbitIndicator] using hlt

end Approximation

section Primary

noncomputable def primaryEmbedding (m p : ℕ) (hpm : p ∣ m) : ZMod p →+ ZMod m :=
  ZMod.lift p ⟨zmultiplesHom (ZMod m) ((m / p : ℕ) : ZMod m), by
    rw [zmultiplesHom_apply, zsmul_eq_mul, Int.cast_natCast, ← Nat.cast_mul,
      Nat.mul_div_cancel' hpm, ZMod.natCast_self]⟩

theorem primaryEmbedding_intCast (m p : ℕ) (hpm : p ∣ m) (n : ℤ) :
    primaryEmbedding m p hpm (n : ZMod p) = n * ((m / p : ℕ) : ZMod m) := by
  rw [primaryEmbedding, ZMod.lift_coe]
  exact zsmul_eq_mul _ _

theorem primaryEmbedding_injective (m p : ℕ) [NeZero m] [NeZero p] (hpm : p ∣ m) :
    Function.Injective (primaryEmbedding m p hpm) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  rw [← ZMod.intCast_zmod_cast x, primaryEmbedding_intCast] at hx
  rw [← ZMod.intCast_zmod_cast x, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h1 : (((ZMod.cast x : ℤ) * ((m / p : ℕ) : ℤ) : ℤ) : ZMod m) = 0 := by
    rw [Int.cast_mul, Int.cast_natCast]
    exact hx
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
  have hq : ((m / p : ℕ) : ℤ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne m)) hpm)
      (Nat.pos_of_ne_zero (NeZero.ne p))).ne'
  have hm : (m : ℤ) = (p : ℤ) * ((m / p : ℕ) : ℤ) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hpm]
  rw [hm] at h1
  exact (mul_dvd_mul_iff_right hq).1 h1

theorem coprime_div_of_squarefree {m p : ℕ} (hsq : Squarefree m) (hp : p.Prime) (hpm : p ∣ m) :
    Nat.Coprime p (m / p) := by
  rw [Nat.Prime.coprime_iff_not_dvd hp]
  intro h
  have h2 : p * p ∣ m := by
    have := mul_dvd_mul_left p h
    rwa [Nat.mul_div_cancel' hpm] at this
  exact hp.one_lt.ne' (Nat.isUnit_iff.1 (hsq p h2))

theorem nsmul_sub_primaryEmbedding_eq_zero {m p : ℕ} [NeZero m] (hpm : p ∣ m) {u v : ℤ}
    (huv : u * (p : ℤ) + v * ((m / p : ℕ) : ℤ) = 1) (y : ZMod m) :
    (m / p) • (y - primaryEmbedding m p hpm ((v * (ZMod.cast y : ℤ) : ℤ) : ZMod p)) = 0 := by
  rw [primaryEmbedding_intCast, nsmul_eq_mul, Int.cast_mul, ZMod.intCast_zmod_cast y]
  have hb : (u : ZMod m) * (p : ZMod m) + (v : ZMod m) * ((m / p : ℕ) : ZMod m) = 1 := by
    have h := congrArg (fun z : ℤ => (z : ZMod m)) huv
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one] at h
    exact h
  have hm : (p : ZMod m) * ((m / p : ℕ) : ZMod m) = 0 := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hpm, ZMod.natCast_self]
  linear_combination (-(((m / p : ℕ) : ZMod m) * y)) * hb + (y * (u : ZMod m)) * hm

noncomputable def finsuppPrimaryEmbedding (m p : ℕ) (hpm : p ∣ m) :
    (ℕ →₀ ZMod p) →+ (ℕ →₀ ZMod m) :=
  Finsupp.mapRange.addMonoidHom (primaryEmbedding m p hpm)

theorem finsuppPrimaryEmbedding_apply (m p : ℕ) (hpm : p ∣ m) (a : ℕ →₀ ZMod p) (n : ℕ) :
    finsuppPrimaryEmbedding m p hpm a n = primaryEmbedding m p hpm (a n) := by
  simp [finsuppPrimaryEmbedding]

theorem finsuppPrimaryEmbedding_injective (m p : ℕ) [NeZero m] [NeZero p] (hpm : p ∣ m) :
    Function.Injective (finsuppPrimaryEmbedding m p hpm) := by
  intro a b h
  ext n
  have := congrArg (fun c : ℕ →₀ ZMod m => c n) h
  simp only [finsuppPrimaryEmbedding_apply] at this
  exact primaryEmbedding_injective m p hpm this

theorem exists_nsmul_sub_finsuppPrimaryEmbedding_eq_zero {m p : ℕ} [NeZero m]
    (hsq : Squarefree m) (hp : p.Prime) (hpm : p ∣ m) (γ : ℕ →₀ ZMod m) :
    ∃ a : ℕ →₀ ZMod p, (m / p) • (γ - finsuppPrimaryEmbedding m p hpm a) = 0 := by
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 (coprime_div_of_squarefree hsq hp hpm)
  refine ⟨Finsupp.mapRange (fun y : ZMod m => ((v * (ZMod.cast y : ℤ) : ℤ) : ZMod p))
    (by simp) γ, ?_⟩
  ext n
  simp only [Finsupp.smul_apply, Finsupp.coe_sub, Pi.sub_apply, finsuppPrimaryEmbedding_apply,
    Finsupp.mapRange_apply, Finsupp.coe_zero, Pi.zero_apply]
  exact nsmul_sub_primaryEmbedding_eq_zero hpm huv (γ n)

end Primary

section Sylow

attribute [local instance] shiftAction

theorem mem_ker_nsmul_iff {A : Type*} [AddCommGroup A] (n : ℕ) (δ : A) :
    δ ∈ (DistribSMul.toAddMonoidHom A n).ker ↔ n • δ = 0 :=
  AddMonoidHom.mem_ker

def sylowInvariantSets (m : ℕ) {X : Type*} [MeasurableSpace X] [AddAction (ℕ →₀ ZMod m) X]
    (μ : Measure X) : Set (Set X) :=
  {A | MeasurableSet A ∧ ∃ p : ℕ, p.Prime ∧ p ∣ m ∧
    ∀ δ : ℕ →₀ ZMod m, (m / p) • δ = 0 → (δ +ᵥ ·) ⁻¹' A =ᵐ[μ] A}

theorem isAbramov_of_generateFrom_sylowInvariantSets {m k : ℕ} [NeZero m] (hsq : Squarefree m)
    {X : Type*} [MeasurableSpace X] [AddAction (ℕ →₀ ZMod m) X] {μ : Measure X}
    (hsys : Statements.IsSystem (ℕ →₀ ZMod m) μ)
    (herg : Statements.IsErgodicAction (ℕ →₀ ZMod m) μ)
    (hord : Statements.IsOfOrderAtMost (ℕ →₀ ZMod m) μ k)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ m → ∀ ν : Measure ((ℕ →₀ ZMod p) → ℝ),
      Statements.IsSystem (ℕ →₀ ZMod p) ν → Statements.IsErgodicAction (ℕ →₀ ZMod p) ν →
        Statements.IsOfOrderAtMost (ℕ →₀ ZMod p) ν k → Statements.IsAbramov (ℕ →₀ ZMod p) ν k)
    (hgen : ∀ B, MeasurableSet B → ∃ B',
      MeasurableSet[MeasurableSpace.generateFrom (sylowInvariantSets m μ)] B' ∧ B =ᵐ[μ] B') :
    Statements.IsAbramov (ℕ →₀ ZMod m) μ k := by
  have := hsys.standardBorelSpace
  have := hsys.isProbabilityMeasure
  refine isAbramov_of_forall_integral_mul_conj_eq_zero fun u hu C hC horth => ?_
  refine ae_eq_zero_of_generateFrom (P := {R | Statements.IsPolynomial (ℕ →₀ ZMod m) μ k R})
    (G := sylowInvariantSets m μ) (fun R hR => hR.1) (isPolynomial_zero k)
    (fun Q hQ R hR => ?_) hu hC horth (fun A hA => hA.1) (fun A hA ε hε => ?_) hgen
  · have e : Q - R = fun x => Q x + -R x := funext fun x => sub_eq_add_neg _ _
    show Statements.IsPolynomial (ℕ →₀ ZMod m) μ k (Q - R)
    rw [e]
    exact isPolynomial_add hQ (isPolynomial_neg hR)
  · obtain ⟨hAm, p, hp, hpm, hinv⟩ := hA
    have : NeZero p := ⟨hp.ne_zero⟩
    exact exists_approx_indicator_of_invariant (finsuppPrimaryEmbedding m p hpm)
      (finsuppPrimaryEmbedding_injective m p hpm)
      (DistribSMul.toAddMonoidHom (ℕ →₀ ZMod m) (m / p)).ker
      (fun γ => (exists_nsmul_sub_finsuppPrimaryEmbedding_eq_zero hsq hp hpm γ).imp
        fun _ ha => (mem_ker_nsmul_iff _ _).2 ha)
      hsys herg hord (hprime p hp hpm) hAm
      (fun δ hδ => hinv δ ((mem_ker_nsmul_iff _ _).1 hδ)) hε

end Sylow

end B0182
