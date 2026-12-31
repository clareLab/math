module

public import B0195.Criterion.FiniteWitness
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section

namespace B0195

open Finset B0135 MeasureTheory Filter ProbabilityTheory

section Independence

variable {ι B : Type*} [MeasurableSpace B] [Finite B] [MeasurableSingletonClass B]

theorem infinitePi_inter_eq_mul (P : Measure B) [IsProbabilityMeasure P] {S T : Finset ι}
    (hST : Disjoint S T) {E F : Set (ι → B)}
    (hE : ∀ b b' : ι → B, (∀ i ∈ S, b i = b' i) → b ∈ E → b' ∈ E)
    (hF : ∀ b b' : ι → B, (∀ i ∈ T, b i = b' i) → b ∈ F → b' ∈ F) :
    Measure.infinitePi (fun _ : ι => P) (E ∩ F) =
      Measure.infinitePi (fun _ : ι => P) E * Measure.infinitePi (fun _ : ι => P) F := by
  set fS : (ι → B) → S → B := fun b i => b i with hfS
  set fT : (ι → B) → T → B := fun b i => b i with hfT
  have eE : E = fS ⁻¹' (fS '' E) := by
    ext b
    constructor
    · intro hb
      exact ⟨b, hb, rfl⟩
    · rintro ⟨b', hb', hbb'⟩
      exact hE b' b (fun i hi => congrFun hbb' ⟨i, hi⟩) hb'
  have eF : F = fT ⁻¹' (fT '' F) := by
    ext b
    constructor
    · intro hb
      exact ⟨b, hb, rfl⟩
    · rintro ⟨b', hb', hbb'⟩
      exact hF b' b (fun i hi => congrFun hbb' ⟨i, hi⟩) hb'
  have hind := (iIndepFun_infinitePi (P := fun _ : ι => P) (X := fun _ (x : B) => x)
    (fun _ => measurable_id)).indepFun_finset S T hST (fun i => measurable_pi_apply i)
  rw [eE, eF]
  exact hind.measure_inter_preimage_eq_mul _ _ (Set.toFinite _).measurableSet
    (Set.toFinite _).measurableSet

theorem infinitePi_eq_coord [Fintype B] [Nonempty B] {x y : ι} (hxy : x ≠ y) :
    Measure.infinitePi (fun _ : ι => uniformOn (Set.univ : Set B)) {b | b x = b y} =
      (Fintype.card B : ENNReal)⁻¹ := by
  have h := Measure.infinitePi_map_eval_prod (P := fun _ : ι => uniformOn (Set.univ : Set B)) hxy
  have hmeas : MeasurableSet {p : B × B | p.1 = p.2} := (Set.toFinite _).measurableSet
  have e : {b : ι → B | b x = b y} = (fun b => (b x, b y)) ⁻¹' {p : B × B | p.1 = p.2} := rfl
  rw [e, ← Measure.map_apply (by fun_prop) hmeas, h, Measure.prod_apply hmeas]
  have e2 : ∀ a : B, Prod.mk a ⁻¹' {p : B × B | p.1 = p.2} = {a} := by
    intro a
    ext b
    simp [eq_comm]
  simp_rw [e2, uniformOn_singleton_univ]
  rw [lintegral_const, measure_univ, mul_one]

end Independence

section Shift

variable {H B : Type*} [Group H] [MeasurableSpace B] [Fintype B] [Nonempty B]

theorem infinitePi_map_shift (h : H) :
    (Measure.infinitePi fun _ : H => uniformOn (Set.univ : Set B)).map (shift h) =
      Measure.infinitePi fun _ : H => uniformOn (Set.univ : Set B) := by
  have := Measure.infinitePi_map_piCongrLeft (fun _ : H => uniformOn (Set.univ : Set B))
    (Equiv.mulLeft h)
  convert this using 2
  funext b x
  simp [shift, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]

theorem infinitePi_preimage_shift (h : H) {E : Set (H → B)} (hE : MeasurableSet E) :
    Measure.infinitePi (fun _ : H => uniformOn (Set.univ : Set B)) (shift h ⁻¹' E) =
      Measure.infinitePi (fun _ : H => uniformOn (Set.univ : Set B)) E := by
  rw [← Measure.map_apply (measurable_shift h) hE, infinitePi_map_shift]

end Shift

section Product

variable {H L B : Type*} [Group H] [MulAction H L]

theorem bernoulliProduct_smul_eq (h : H) (z : BernoulliProduct H L B) :
    h • z = ((h • z.1, shift h z.2) : L × (H → B)) :=
  rfl

theorem measurable_bernoulliProduct_smul [MeasurableSpace L] [Finite L]
    [MeasurableSingletonClass L] [MeasurableSpace B] (h : H) :
    Measurable (h • · : BernoulliProduct H L B → BernoulliProduct H L B) := by
  show Measurable fun z : L × (H → B) => (h • z.1, shift h z.2)
  exact (Measurable.of_discrete.comp measurable_fst).prodMk
    ((measurable_shift h).comp measurable_snd)

variable [MeasurableSpace L] [MeasurableSingletonClass L] [Fintype L] [Nonempty L]
  [MeasurableSpace B] [MeasurableSingletonClass B] [Fintype B] [Nonempty B]

omit [Nonempty L] [MeasurableSingletonClass B] in
theorem bernoulliProductMeasure_map_smul (h : H) :
    (bernoulliProductMeasure H L B).map (h • ·) = bernoulliProductMeasure H L B := by
  show ((uniformOn (Set.univ : Set L)).prod
    (Measure.infinitePi fun _ : H => uniformOn (Set.univ : Set B))).map
      (Prod.map (h • ·) (shift h)) = _
  rw [← Measure.map_prod_map _ _ Measurable.of_discrete (measurable_shift h),
    uniformOn_map_bijective (MulAction.bijective h), infinitePi_map_shift]
  rfl

omit [Group H] [MulAction H L] [MeasurableSingletonClass L] [MeasurableSingletonClass B] in
theorem bernoulliProductMeasure_prod (E : Set (H → B)) :
    bernoulliProductMeasure H L B (Set.univ ×ˢ E) =
      Measure.infinitePi (fun _ : H => uniformOn (Set.univ : Set B)) E := by
  show ((uniformOn (Set.univ : Set L)).prod
    (Measure.infinitePi fun _ : H => uniformOn (Set.univ : Set B))) (Set.univ ×ˢ E) = _
  rw [Measure.prod_prod, measure_univ, one_mul]

omit [MeasurableSingletonClass L] in
theorem isEssentiallyFree_bernoulliProduct [Infinite H] [Nontrivial B] :
    IsEssentiallyFree H (BernoulliProduct H L B) (bernoulliProductMeasure H L B) := by
  classical
  intro h hh
  set β := Measure.infinitePi fun _ : H => uniformOn (Set.univ : Set B) with hβ
  have hB : (Fintype.card B : ENNReal)⁻¹ ≤ 2⁻¹ :=
    ENNReal.inv_le_inv.2 (by exact_mod_cast Nat.succ_le_of_lt Fintype.one_lt_card)
  have key : ∀ N : ℕ, ∃ X : Finset H, β {b | ∀ x ∈ X, b (h⁻¹ * x) = b x} ≤ 2⁻¹ ^ N := by
    intro N
    induction N with
    | zero => exact ⟨∅, by simp⟩
    | succ N ih =>
      obtain ⟨X, hX⟩ := ih
      set S : Finset H := X ∪ X.image (h⁻¹ * ·) with hS
      obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (S ∪ S.image (h * ·))
      refine ⟨insert x X, ?_⟩
      have hxS : x ∉ S := fun h' => hx (mem_union_left _ h')
      have hxS' : h⁻¹ * x ∉ S := fun h' => hx (mem_union_right _ (mem_image.2
        ⟨_, h', by rw [mul_inv_cancel_left]⟩))
      have hxx : h⁻¹ * x ≠ x := fun e => hh (inv_eq_one.1 (mul_eq_right.1 e))
      have e : {b : H → B | ∀ y ∈ insert x X, b (h⁻¹ * y) = b y} =
          {b | ∀ y ∈ X, b (h⁻¹ * y) = b y} ∩ {b | b (h⁻¹ * x) = b x} := by
        ext b
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, forall_mem_insert]
        exact and_comm
      have hdisj : Disjoint S {h⁻¹ * x, x} := by
        rw [disjoint_insert_right, disjoint_singleton_right]
        exact ⟨hxS', hxS⟩
      rw [e, infinitePi_inter_eq_mul _ hdisj ?_ ?_, infinitePi_eq_coord hxx, pow_succ]
      · exact mul_le_mul' hX hB
      · intro b b' hbb' hb y hy
        rw [← hbb' _ (mem_union_right _ (mem_image_of_mem _ hy)),
          ← hbb' _ (mem_union_left _ hy)]
        exact hb y hy
      · intro b b' hbb' hb
        simp only [Set.mem_ofPred_eq] at hb ⊢
        rw [← hbb' _ (mem_insert_self _ _), ← hbb' _ (mem_insert_of_mem (mem_singleton_self _))]
        exact hb
  have hle : ∀ N : ℕ, bernoulliProductMeasure H L B {z | h • z = z} ≤ 2⁻¹ ^ N := by
    intro N
    obtain ⟨X, hX⟩ := key N
    refine le_trans (measure_mono ?_) ((bernoulliProductMeasure_prod _).le.trans hX)
    intro z hz
    refine ⟨trivial, fun x _ => ?_⟩
    exact congrArg (fun z : BernoulliProduct H L B => z.2 x) hz
  refine le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (2⁻¹ : ENNReal) < 1)) hle) bot_le

end Product

end B0195
