module

public import B0182.Correspondence.Evaluation

@[expose] public section

namespace B0182

open Finset MeasureTheory Metric
open scoped BigOperators ENNReal

attribute [local instance] shiftAction measurableConstVAdd_closedBall

section Splitting

variable {G : Type*} [AddCommGroup G]

def appendCoefficients (m s t n : ℕ) :
    (Fin s → Fin t → ZMod m) × (Fin s → Fin n → ZMod m) ≃ (Fin s → Fin (t + n) → ZMod m) where
  toFun z i := Fin.append (z.1 i) (z.2 i)
  invFun c := (fun i j => c i (Fin.castAdd n j), fun i j => c i (Fin.natAdd t j))
  left_inv z := by
    refine Prod.ext (funext fun i => funext fun j => ?_) (funext fun i => funext fun j => ?_) <;>
      simp
  right_inv c := funext fun i => Fin.append_castAdd_natAdd

theorem combinationHom_appendCoefficients {m s t n : ℕ}
    (z : (Fin s → Fin t → ZMod m) × (Fin s → Fin n → ZMod m)) (h : Fin t → G)
    (h' : Fin n → G) :
    combinationHom (appendCoefficients m s t n z) (Fin.append h h') =
      combinationHom z.1 h + combinationHom z.2 h' := by
  funext i
  simp [appendCoefficients, combinationHom_apply, Fin.sum_univ_add]

theorem expect_combinationHom_append {m : ℕ} [NeZero m] {s t n : ℕ} (h : Fin t → G)
    (h' : Fin n → G) (Φ : (Fin s → G) → ℂ) :
    𝔼 c : Fin s → Fin (t + n) → ZMod m, Φ (combinationHom c (Fin.append h h')) =
      𝔼 c : Fin s → Fin t → ZMod m, 𝔼 c' : Fin s → Fin n → ZMod m,
        Φ (combinationHom c h + combinationHom c' h') :=
  ((Fintype.expect_equiv (appendCoefficients m s t n)
    (fun z => Φ (combinationHom z.1 h + combinationHom z.2 h')) _ fun z => by
      rw [combinationHom_appendCoefficients]).symm).trans
    (B0057.expect_prod_type
      fun z : (Fin s → Fin t → ZMod m) × (Fin s → Fin n → ZMod m) =>
        Φ (combinationHom z.1 h + combinationHom z.2 h'))

omit [AddCommGroup G] in
theorem append_seq (hseq : ℕ → G) (t n : ℕ) :
    (Fin.append (fun j : Fin t => hseq j) fun j : Fin n => hseq (t + j)) =
      fun j : Fin (t + n) => hseq j := by
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp
  · simp

variable [Fintype G]

theorem cubeAverage_evalTuple_add {m : ℕ} [NeZero m] (hG : ∀ g : G, m • g = 0)
    (hseq : ℕ → G) (f : G → closedBall (0 : ℂ) 1) {t : ℕ} (n s : ℕ)
    [Fintype (supportedBelow m (t + n))] {F : ((Fin t → ZMod m) → ℂ) → ℂ} (hFc : Continuous F)
    (hF : ∀ v, (∀ a, ‖v a‖ ≤ 1) → ‖F v‖ ≤ 1) :
    Statements.cubeAverage (empiricalMeasure f (spanHom m hG hseq)) (supportedBelow m (t + n))
        s (F ∘ evalTuple m t) =
      (sampledCubeAverage s (fun y => (f y : ℂ)) F (fun j : Fin t => hseq j)
        fun j : Fin n => hseq (t + j)).re := by
  rw [cubeAverage_evalTuple hG hseq f (t + n) s hFc hF, ← append_seq hseq t n, expect_comm]
  congr 1
  exact expect_congr rfl fun x _ => expect_combinationHom_append (m := m) _ _
    fun y => patternCubeProduct (fun y => (f y : ℂ)) F (fun j : Fin t => hseq j) x y

theorem patternCubeAverage_eq_gowersAvg {m : ℕ} (s : ℕ) {t : ℕ} (f : G → ℂ)
    (F : ((Fin t → ZMod m) → ℂ) → ℂ) (h : Fin t → G) :
    patternCubeAverage s f F h =
      B0057.gowersAvg s fun x => F (translatePattern f h x) := rfl

theorem patternCubeAverage_one {m : ℕ} {t : ℕ} (f : G → ℂ) (F : ((Fin t → ZMod m) → ℂ) → ℂ)
    (h : Fin t → G) :
    patternCubeAverage 1 f F h = ((‖𝔼 x, F (translatePattern f h x)‖ ^ 2 : ℝ) : ℂ) := by
  rw [patternCubeAverage_eq_gowersAvg, gowersAvg_one]

end Splitting

end B0182
