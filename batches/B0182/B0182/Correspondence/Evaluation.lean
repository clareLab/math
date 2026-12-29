module

public import B0182.Correspondence.Seminorm
public import B0182.Correspondence.Pattern

@[expose] public section

namespace B0182

open Finset MeasureTheory Metric
open scoped BigOperators ENNReal

attribute [local instance] shiftAction measurableConstVAdd_closedBall

section Evaluation

variable {G : Type*} [AddCommGroup G]

def zmodSMulHom {m : ℕ} (hG : ∀ g : G, m • g = 0) (g : G) : ZMod m →+ G :=
  ZMod.lift m ⟨zmultiplesHom G g, by simp [hG g]⟩

theorem zmodSMulHom_apply {m : ℕ} [NeZero m] (hG : ∀ g : G, m • g = 0) (g : G) (a : ZMod m) :
    zmodSMulHom hG g a = a.val • g := by
  have e : a = ((a.val : ℤ) : ZMod m) := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  calc zmodSMulHom hG g a = zmodSMulHom hG g ((a.val : ℤ) : ZMod m) := congrArg _ e
    _ = (a.val : ℤ) • g := by
      rw [zmodSMulHom, ZMod.lift_coe]
      simp
    _ = a.val • g := natCast_zsmul _ _

noncomputable def spanHom (m : ℕ) (hG : ∀ g : G, m • g = 0) (h : ℕ → G) :
    (ℕ →₀ ZMod m) →+ G :=
  Finsupp.liftAddHom fun i => zmodSMulHom hG (h i)

theorem spanHom_single {m : ℕ} [NeZero m] (hG : ∀ g : G, m • g = 0) (h : ℕ → G) (i : ℕ)
    (a : ZMod m) : spanHom m hG h (Finsupp.single i a) = a.val • h i := by
  rw [spanHom, Finsupp.liftAddHom_apply_single, zmodSMulHom_apply]

theorem spanHom_coordinateEmbedding {m : ℕ} [NeZero m] (hG : ∀ g : G, m • g = 0)
    (h : ℕ → G) {t : ℕ} (a : Fin t → ZMod m) :
    spanHom m hG h (coordinateEmbedding m t a) = ∑ i : Fin t, (a i).val • h i := by
  change spanHom m hG h (∑ i : Fin t, Finsupp.single (i : ℕ) (a i)) = _
  rw [map_sum]
  exact sum_congr rfl fun i _ => spanHom_single hG h i (a i)

noncomputable def evalTuple (m t : ℕ) (ζ : (ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1) :
    (Fin t → ZMod m) → ℂ :=
  fun a => (ζ (coordinateEmbedding m t a) : ℂ)

theorem measurable_evalTuple (m t : ℕ) : Measurable (evalTuple m t) :=
  measurable_pi_iff.2 fun a =>
    measurable_subtype_coe.comp (measurable_pi_apply (coordinateEmbedding m t a))

theorem norm_evalTuple_le (m t : ℕ) (ζ : (ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1)
    (a : Fin t → ZMod m) : ‖evalTuple m t ζ a‖ ≤ 1 :=
  mem_closedBall_zero_iff.1 (ζ _).2

theorem evalTuple_orbitPoint {m : ℕ} [NeZero m] (hG : ∀ g : G, m • g = 0) (hseq : ℕ → G)
    (f : G → closedBall (0 : ℂ) 1) (t : ℕ) (z : G) :
    evalTuple m t (orbitPoint f (spanHom m hG hseq) z) =
      translatePattern (fun y => (f y : ℂ)) (fun j : Fin t => hseq j) z := by
  funext a
  change (f (z + spanHom m hG hseq (coordinateEmbedding m t a)) : ℂ) =
    (f (z + ∑ j : Fin t, (a j).val • hseq j) : ℂ)
  rw [spanHom_coordinateEmbedding]

theorem map_sum_ite {Λ : Type*} [AddCommGroup Λ] (L : Λ →+ G) {s : ℕ} (ω : Fin s → Bool)
    (h : Fin s → Λ) : L (∑ i, if ω i then h i else 0) = ∑ i, if ω i then L (h i) else 0 := by
  rw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

theorem cubeProduct_evalTuple_orbitPoint {m : ℕ} [NeZero m] (hG : ∀ g : G, m • g = 0)
    (hseq : ℕ → G) (f : G → closedBall (0 : ℂ) 1) {t s : ℕ} (F : ((Fin t → ZMod m) → ℂ) → ℂ)
    (h : Fin s → ℕ →₀ ZMod m) (x : G) :
    cubeProduct (F ∘ evalTuple m t) h (orbitPoint f (spanHom m hG hseq) x) =
      patternCubeProduct (fun y => (f y : ℂ)) F (fun j : Fin t => hseq j) x
        fun i => spanHom m hG hseq (h i) := by
  unfold cubeProduct patternCubeProduct
  refine prod_congr rfl fun ω _ => ?_
  rw [Function.comp_apply, vadd_orbitPoint, evalTuple_orbitPoint, map_sum_ite]

theorem finite_supportedBelow (m N : ℕ) [NeZero m] : Finite (supportedBelow m N) :=
  Finite.of_surjective (fun a : Fin N → ZMod m => (⟨coordinateEmbedding m N a,
    coordinateEmbedding_mem N a⟩ : supportedBelow m N))
    fun γ => ⟨coordinateProjection m N γ, Subtype.ext (coordinateEmbedding_projection γ.2)⟩

noncomputable def embeddingPi (m N s : ℕ) :
    (Fin s → Fin N → ZMod m) →+ (Fin s → supportedBelow m N) where
  toFun c i := ⟨coordinateEmbedding m N (c i), coordinateEmbedding_mem N (c i)⟩
  map_zero' := funext fun _ => Subtype.ext (by simp)
  map_add' _ _ := funext fun _ => Subtype.ext (by simp)

theorem embeddingPi_surjective (m N s : ℕ) : Function.Surjective (embeddingPi m N s) :=
  fun γ => ⟨fun i => coordinateProjection m N (γ i),
    funext fun i => Subtype.ext (coordinateEmbedding_projection (γ i).2)⟩

variable [Fintype G]

theorem cubeAverage_evalTuple {m : ℕ} [NeZero m] (hG : ∀ g : G, m • g = 0) (hseq : ℕ → G)
    (f : G → closedBall (0 : ℂ) 1) {t : ℕ} (N s : ℕ) [Fintype (supportedBelow m N)]
    {F : ((Fin t → ZMod m) → ℂ) → ℂ} (hFc : Continuous F)
    (hF : ∀ v, (∀ a, ‖v a‖ ≤ 1) → ‖F v‖ ≤ 1) :
    Statements.cubeAverage (empiricalMeasure f (spanHom m hG hseq)) (supportedBelow m N) s
        (F ∘ evalTuple m t) =
      (𝔼 c : Fin s → Fin N → ZMod m, 𝔼 x : G, patternCubeProduct (fun y => (f y : ℂ)) F
        (fun j : Fin t => hseq j) x (combinationHom c fun j : Fin N => hseq j)).re := by
  have hm : Measurable (F ∘ evalTuple m t) := hFc.measurable.comp (measurable_evalTuple m t)
  have hb : ∀ ζ, ‖(F ∘ evalTuple m t) ζ‖ ≤ 1 := fun ζ => hF _ (norm_evalTuple_le m t ζ)
  rw [cubeAverage_eq_integral_cubeProduct]
  congr 1
  have e1 : ∀ γ : Fin s → supportedBelow m N,
      ∫ ζ, cubeProduct (F ∘ evalTuple m t) (fun i => (γ i : ℕ →₀ ZMod m)) ζ
        ∂empiricalMeasure f (spanHom m hG hseq) =
      𝔼 x : G, patternCubeProduct (fun y => (f y : ℂ)) F (fun j : Fin t => hseq j) x
        fun i => spanHom m hG hseq (γ i) := fun γ => by
    rw [integral_empiricalMeasure f _ (measurable_cubeProduct hm _)
      fun ζ => (norm_cubeProduct_le hb _ ζ).trans_eq (one_pow _)]
    exact expect_congr rfl fun x _ => cubeProduct_evalTuple_orbitPoint hG hseq f F _ x
  simp only [e1]
  refine (expect_comp_surjective (embeddingPi m N s) (embeddingPi_surjective m N s)
    fun γ => 𝔼 x : G, patternCubeProduct (fun y => (f y : ℂ)) F (fun j : Fin t => hseq j) x
      fun i => spanHom m hG hseq (γ i)).symm.trans ?_
  refine expect_congr rfl fun c _ => expect_congr rfl fun x _ => ?_
  congr 1
  funext i
  exact spanHom_coordinateEmbedding hG hseq (c i)

theorem integral_evalTuple {m : ℕ} [NeZero m] (hG : ∀ g : G, m • g = 0) (hseq : ℕ → G)
    (f : G → closedBall (0 : ℂ) 1) {t : ℕ} {F : ((Fin t → ZMod m) → ℂ) → ℂ} (hFc : Continuous F)
    (hF : ∀ v, (∀ a, ‖v a‖ ≤ 1) → ‖F v‖ ≤ 1) :
    ∫ ζ, (F ∘ evalTuple m t) ζ ∂empiricalMeasure f (spanHom m hG hseq) =
      𝔼 x : G, F (translatePattern (fun y => (f y : ℂ)) (fun j : Fin t => hseq j) x) := by
  rw [integral_empiricalMeasure f _ (hFc.measurable.comp (measurable_evalTuple m t))
    fun ζ => hF _ (norm_evalTuple_le m t ζ)]
  exact expect_congr rfl fun x _ => congrArg F (evalTuple_orbitPoint hG hseq f t x)

end Evaluation

end B0182
