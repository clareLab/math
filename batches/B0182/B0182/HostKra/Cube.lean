module

public import B0182.HostKra.Average

@[expose] public section

namespace B0182

open Finset MeasureTheory
open scoped BigOperators ComplexConjugate

section Combinatorics

theorem card_filter_insertNth {s : ℕ} (i : Fin (s + 1)) (b : Bool) (ω : Fin s → Bool) :
    #{j | Fin.insertNth (α := fun _ => Bool) i b ω j} = #{j | ω j} + if b then 1 else 0 := by
  rw [card_filter, card_filter, Fin.sum_univ_succAbove _ i]
  simp [add_comm]

theorem sum_ite_insertNth {Γ : Type*} [AddCommGroup Γ] {s : ℕ} (i : Fin (s + 1)) (b : Bool)
    (ω : Fin s → Bool) (a : Γ) (h : Fin s → Γ) :
    (∑ j, if Fin.insertNth (α := fun _ => Bool) i b ω j then
        Fin.insertNth (α := fun _ => Γ) i a h j else 0) =
      (if b then a else 0) + ∑ j, if ω j then h j else 0 := by
  rw [Fin.sum_univ_succAbove _ i]
  simp

theorem expect_piFinset_insertNth {Γ : Type*} [DecidableEq Γ] {s : ℕ} (i : Fin (s + 1))
    (S : Fin (s + 1) → Finset Γ) (F : (Fin (s + 1) → Γ) → ℂ) :
    𝔼 h ∈ Fintype.piFinset S, F h =
      𝔼 a ∈ S i, 𝔼 h ∈ Fintype.piFinset (fun j => S (i.succAbove j)), F (Fin.insertNth i a h) := by
  rw [← expect_product' (S i) (Fintype.piFinset fun j => S (i.succAbove j))
    (fun a h => F (Fin.insertNth i a h))]
  refine expect_nbij' (fun h => (h i, Fin.removeNth i h)) (fun q => Fin.insertNth i q.1 q.2)
    ?_ ?_ ?_ ?_ ?_
  · intro h hh
    simp only [Fintype.mem_piFinset] at hh
    simp only [mem_product, Fintype.mem_piFinset, Fin.removeNth]
    exact ⟨hh i, fun j => hh _⟩
  · intro q hq
    simp only [mem_product, Fintype.mem_piFinset] at hq
    simp only [Fintype.mem_piFinset]
    rw [Fin.forall_iff_succAbove i]
    simpa using hq
  · intro h _
    exact Fin.insertNth_self_removeNth i h
  · intro q _
    simp
  · intro h _
    simp

theorem prod_insertNth {M : Type*} [CommMonoid M] {s : ℕ} (i : Fin (s + 1))
    (F : (Fin (s + 1) → Bool) → M) :
    ∏ ω, F ω = ∏ b : Bool, ∏ ω : Fin s → Bool, F (Fin.insertNth (α := fun _ => Bool) i b ω) := by
  rw [← Fintype.prod_prod_type']
  exact Fintype.prod_equiv (Fin.insertNthEquiv (fun _ => Bool) i).symm _ _ fun ω => by
    simp only [Fin.insertNthEquiv_symm_apply, Fin.insertNth_self_removeNth]

end Combinatorics

theorem iterate_conj_norm (n : ℕ) (z : ℂ) : ‖(starRingEnd ℂ)^[n] z‖ = ‖z‖ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Complex.norm_conj, ih]

variable {Γ X : Type*} [AddCommGroup Γ] [MeasurableSpace X] [AddAction Γ X]
  [MeasurableConstVAdd Γ X] {μ : Measure X} [VAddInvariantMeasure Γ X μ]

noncomputable def cubeProduct {s : ℕ} (f : X → ℂ) (h : Fin s → Γ) (x : X) : ℂ :=
  ∏ ω : Fin s → Bool, (starRingEnd ℂ)^[#{i | ω i}] (f ((∑ i, if ω i then h i else 0) +ᵥ x))

noncomputable def cubeAverageOn (μ : Measure X) {s : ℕ} (S : Fin s → Finset Γ) (f : X → ℂ) :
    ℂ :=
  𝔼 h ∈ Fintype.piFinset S, ∫ x, cubeProduct f h x ∂μ

theorem measurable_cubeProduct {s : ℕ} {f : X → ℂ} (hf : Measurable f) (h : Fin s → Γ) :
    Measurable (cubeProduct f h) := by
  unfold cubeProduct
  refine Finset.measurable_prod _ fun ω _ => ?_
  exact (Complex.continuous_conj.measurable.iterate _).comp (hf.comp (measurable_const_vadd _))

omit [MeasurableSpace X] [MeasurableConstVAdd Γ X] in
theorem norm_cubeProduct_le {s : ℕ} {f : X → ℂ} {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) (h : Fin s → Γ)
    (x : X) : ‖cubeProduct f h x‖ ≤ C ^ Fintype.card (Fin s → Bool) := by
  unfold cubeProduct
  refine (Finset.norm_prod_le _ _).trans ?_
  rw [← card_univ, ← prod_const]
  gcongr with ω
  rw [iterate_conj_norm]
  exact hC _

omit [MeasurableSpace X] [MeasurableConstVAdd Γ X] in
theorem cubeProduct_insertNth {s : ℕ} (f : X → ℂ) (i : Fin (s + 1)) (a : Γ) (h : Fin s → Γ)
    (x : X) :
    cubeProduct f (Fin.insertNth (α := fun _ => Γ) i a h) x =
      cubeProduct f h x * conj (cubeProduct f h (a +ᵥ x)) := by
  unfold cubeProduct
  rw [prod_insertNth i, Fintype.prod_bool, map_prod]
  refine (mul_comm _ _).trans ?_
  congr 1
  · refine Finset.prod_congr rfl fun ω _ => ?_
    simp only [card_filter_insertNth, sum_ite_insertNth]
    simp
  · refine Finset.prod_congr rfl fun ω _ => ?_
    simp only [card_filter_insertNth, sum_ite_insertNth, ite_true, Function.iterate_succ_apply',
      vadd_vadd]
    rw [add_comm a]

omit [MeasurableSpace X] [MeasurableConstVAdd Γ X] in
theorem expect_subgroup_eq_orbitAverage (H : AddSubgroup Γ) [Fintype H] (g : X → ℂ) (x : X) :
    𝔼 a ∈ (univ : Finset H).map (Function.Embedding.subtype _), g (a +ᵥ x) =
      orbitAverage H g x := by
  unfold orbitAverage
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, sum_map, card_map]
  rfl

variable [DecidableEq Γ]

theorem cubeAverageOn_eq_of_subgroup [IsFiniteMeasure μ] {s : ℕ} (S : Fin (s + 1) → Finset Γ)
    (i : Fin (s + 1)) (H : AddSubgroup Γ) [Fintype H]
    (hS : S i = (univ : Finset H).map (Function.Embedding.subtype _)) {f : X → ℂ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    cubeAverageOn μ S f = ((𝔼 h ∈ Fintype.piFinset (fun j => S (i.succAbove j)),
      ∫ x, ‖orbitAverage H (cubeProduct f h) x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  unfold cubeAverageOn
  rw [expect_piFinset_insertNth i, expect_comm]
  rw [Complex.ofReal_expect]
  refine Finset.expect_congr rfl fun h _ => ?_
  have hm : ∀ a : Γ, Measurable fun x => cubeProduct f h (a +ᵥ x) :=
    fun a => (measurable_cubeProduct hf h).comp (measurable_const_vadd a)
  have hb : ∀ a : Γ,
      Integrable (fun x => cubeProduct f h x * conj (cubeProduct f h (a +ᵥ x))) μ := by
    intro a
    refine integrable_of_bound ((measurable_cubeProduct hf h).mul
      (Complex.continuous_conj.measurable.comp (hm a))) (C := C ^ Fintype.card (Fin s → Bool) *
        C ^ Fintype.card (Fin s → Bool)) fun x => ?_
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (norm_cubeProduct_le hC _ _) (norm_cubeProduct_le hC _ _) (norm_nonneg _)
      ((norm_nonneg _).trans (norm_cubeProduct_le hC h x))
  simp_rw [cubeProduct_insertNth]
  rw [← integral_expect _ _ fun a _ => hb a]
  rw [← integral_mul_conj_orbitAverage_eq_norm_sq H (measurable_cubeProduct hf h)
    (norm_cubeProduct_le hC h)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [← expect_subgroup_eq_orbitAverage, ← hS, conj_expect, mul_expect]

end B0182
