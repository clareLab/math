module

public import B0155.Prism.Graph
public import B0155.Chain.GraphIsomorphism

@[expose] public section

namespace B0155

open Matrix Finset SimpleGraph

noncomputable section

theorem generator_interchange_unitRates_mulVec_int_eq {n k : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (f g : (Fin k ↪ Fin n) → ℤ)
    (h : ∀ x, ∑ a, ∑ b, (if a < b ∧ G.Adj a b then
      f x - f (x.trans (Equiv.swap a b).toEmbedding) else 0) = g x) :
    generator (interchangeRates k (unitRates G)) *ᵥ (fun x => (f x : ℝ)) =
      fun x => (g x : ℝ) := by
  funext x
  rw [generator_interchangeRates_mulVec]
  have h' := congrArg (fun z : ℤ => (z : ℝ)) (h x)
  push_cast at h'
  rw [← h']
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [unitRates_apply]
  by_cases hab : a < b <;> by_cases hG : G.Adj a b <;> simp [hab, hG]

def layerClassValue (f₁ f₂ f₃ : ℤ) (p q r : Fin 6) : ℤ :=
  let c := (if p.val % 2 = 0 then 1 else 0) + (if q.val % 2 = 0 then 1 else 0) +
    (if r.val % 2 = 0 then 1 else 0)
  let e := if p.val / 2 ≠ q.val / 2 ∧ p.val / 2 ≠ r.val / 2 ∧ q.val / 2 ≠ r.val / 2 then f₂
    else f₃
  if c = 3 then f₁ else if c = 0 then -f₁ else if c = 2 then e else -e

def layerFunction (f₁ f₂ f₃ : ℤ) (x : Fin 6 ↪ Fin 6) : ℤ :=
  layerClassValue f₁ f₂ f₃ (x 0) (x 2) (x 4)

def layerGeneratorValue (f₁ f₂ f₃ : ℤ) (p q r : Fin 6) : ℤ :=
  ∑ a : Fin 6, ∑ b : Fin 6, if a < b ∧ triangularPrism.Adj a b then
    layerClassValue f₁ f₂ f₃ p q r -
      layerClassValue f₁ f₂ f₃ (Equiv.swap a b p) (Equiv.swap a b q) (Equiv.swap a b r) else 0

theorem layerGeneratorValue_first : ∀ p q r : Fin 6, p ≠ q → p ≠ r → q ≠ r →
    layerGeneratorValue 3 1 1 p q r = 2 * layerClassValue 3 1 1 p q r := by
  decide +kernel

theorem layerGeneratorValue_second : ∀ p q r : Fin 6, p ≠ q → p ≠ r → q ≠ r →
    layerGeneratorValue (-1) 1 0 p q r =
      10 * layerClassValue (-1) 1 0 p q r - 2 * layerClassValue (-2) 0 1 p q r := by
  decide +kernel

theorem layerGeneratorValue_third : ∀ p q r : Fin 6, p ≠ q → p ≠ r → q ≠ r →
    layerGeneratorValue (-2) 0 1 p q r =
      -2 * layerClassValue (-1) 1 0 p q r + 4 * layerClassValue (-2) 0 1 p q r := by
  decide +kernel

theorem layerClassValue_test : ∀ p q r : Fin 6,
    3 * layerClassValue 1 1 1 p q r = 2 * layerClassValue 3 1 1 p q r +
      layerClassValue (-1) 1 0 p q r + layerClassValue (-2) 0 1 p q r := by
  decide +kernel

def layerSwap : Equiv.Perm (Fin 6) :=
  Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 4 5

theorem layerClassValue_layerSwap : ∀ p q r : Fin 6,
    layerClassValue 1 1 1 (layerSwap p) (layerSwap q) (layerSwap r) =
      -layerClassValue 1 1 1 p q r := by
  decide +kernel

theorem layer_ne {x : Fin 6 ↪ Fin 6} {i j : Fin 6} (h : i ≠ j) : x i ≠ x j :=
  x.injective.ne h

theorem layerFunction_mulVec (f₁ f₂ f₃ : ℤ) (g : Fin 6 → Fin 6 → Fin 6 → ℤ)
    (h : ∀ p q r : Fin 6, p ≠ q → p ≠ r → q ≠ r → layerGeneratorValue f₁ f₂ f₃ p q r = g p q r) :
    generator (interchangeRates 6 prismRates) *ᵥ (fun x => (layerFunction f₁ f₂ f₃ x : ℝ)) =
      fun x => (g (x 0) (x 2) (x 4) : ℝ) := by
  refine generator_interchange_unitRates_mulVec_int_eq triangularPrism _
    (fun x => g (x 0) (x 2) (x 4)) fun x => ?_
  rw [← h (x 0) (x 2) (x 4) (layer_ne (by decide)) (layer_ne (by decide))
    (layer_ne (by decide))]
  rfl

def prismLayerTest (x : Fin 6 ↪ Fin 6) : ℝ := (layerFunction 1 1 1 x : ℝ)

def prismLayerFirst (x : Fin 6 ↪ Fin 6) : ℝ := (layerFunction 3 1 1 x : ℝ)

def prismLayerSecond (x : Fin 6 ↪ Fin 6) : ℝ := (layerFunction (-1) 1 0 x : ℝ)

def prismLayerThird (x : Fin 6 ↪ Fin 6) : ℝ := (layerFunction (-2) 0 1 x : ℝ)

theorem prismLayerFirst_eigen :
    generator (interchangeRates 6 prismRates) *ᵥ prismLayerFirst = (2 : ℝ) • prismLayerFirst := by
  have h := layerFunction_mulVec 3 1 1 (fun p q r => 2 * layerClassValue 3 1 1 p q r)
    layerGeneratorValue_first
  unfold prismLayerFirst
  rw [h]
  funext x
  simp [layerFunction]

theorem prismLayerSecond_mulVec :
    generator (interchangeRates 6 prismRates) *ᵥ prismLayerSecond =
      (10 : ℝ) • prismLayerSecond - (2 : ℝ) • prismLayerThird := by
  have h := layerFunction_mulVec (-1) 1 0
    (fun p q r => 10 * layerClassValue (-1) 1 0 p q r - 2 * layerClassValue (-2) 0 1 p q r)
    layerGeneratorValue_second
  unfold prismLayerSecond
  rw [h]
  funext x
  simp [layerFunction, prismLayerThird]

theorem prismLayerThird_mulVec :
    generator (interchangeRates 6 prismRates) *ᵥ prismLayerThird =
      (-2 : ℝ) • prismLayerSecond + (4 : ℝ) • prismLayerThird := by
  have h := layerFunction_mulVec (-2) 0 1
    (fun p q r => -2 * layerClassValue (-1) 1 0 p q r + 4 * layerClassValue (-2) 0 1 p q r)
    layerGeneratorValue_third
  unfold prismLayerThird
  rw [h]
  funext x
  simp [layerFunction, prismLayerSecond]

theorem prismLayerPlane_eigen {μ : ℝ} (hμ : μ ^ 2 = 3 * μ + 1) :
    generator (interchangeRates 6 prismRates) *ᵥ (prismLayerSecond + μ • prismLayerThird) =
      (10 - 2 * μ) • (prismLayerSecond + μ • prismLayerThird) := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, prismLayerSecond_mulVec, prismLayerThird_mulVec]
  funext x
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (2 * prismLayerThird x) * hμ

theorem prismLayerTest_decomposition {s α β : ℝ} (hαβ : α + β = 1)
    (hμ : α * ((3 + s) / 2) + β * ((3 - s) / 2) = 1) :
    (3 : ℝ) • prismLayerTest = (2 : ℝ) • prismLayerFirst +
      (α • (prismLayerSecond + ((3 + s) / 2) • prismLayerThird) +
        β • (prismLayerSecond + ((3 - s) / 2) • prismLayerThird)) := by
  funext x
  have h := congrArg (fun z : ℤ => (z : ℝ)) (layerClassValue_test (x 0) (x 2) (x 4))
  push_cast at h
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, prismLayerTest, prismLayerFirst,
    prismLayerSecond, prismLayerThird, layerFunction]
  linear_combination h - (layerClassValue (-1) 1 0 (x 0) (x 2) (x 4) : ℝ) * hαβ -
    (layerClassValue (-2) 0 1 (x 0) (x 2) (x 4) : ℝ) * hμ

theorem prismLayer_refl :
    layerFunction 3 1 1 (Function.Embedding.refl _) = 3 ∧
      layerFunction (-1) 1 0 (Function.Embedding.refl _) = -1 ∧
        layerFunction (-2) 0 1 (Function.Embedding.refl _) = -2 := by
  decide +kernel

theorem prismLayerTest_sum : ∑ x : Fin 6 ↪ Fin 6, prismLayerTest x = 0 := by
  have h : ∑ x : Fin 6 ↪ Fin 6, prismLayerTest x =
      ∑ x : Fin 6 ↪ Fin 6, prismLayerTest (relabelEmbedding layerSwap x) :=
    (Equiv.sum_comp (relabelEmbedding layerSwap) prismLayerTest).symm
  have h2 : ∀ x : Fin 6 ↪ Fin 6, prismLayerTest (relabelEmbedding layerSwap x) =
      -prismLayerTest x := by
    intro x
    have := congrArg (fun z : ℤ => (z : ℝ)) (layerClassValue_layerSwap (x 0) (x 2) (x 4))
    push_cast at this
    exact this
  rw [Finset.sum_congr rfl fun x _ => h2 x, Finset.sum_neg_distrib] at h
  linarith

theorem abs_prismLayerTest_le (x : Fin 6 ↪ Fin 6) : |prismLayerTest x| ≤ 1 := by
  have h : ∀ p q r : Fin 6, |layerClassValue 1 1 1 p q r| ≤ 1 := by decide +kernel
  have h' := h (x 0) (x 2) (x 4)
  unfold prismLayerTest layerFunction
  exact_mod_cast h'

theorem prism_interchange_test_ge {t : ℝ} (ht : 0 ≤ t) :
    2 * Real.exp (-2 * t) - Real.exp (-(7 - Real.sqrt 13) * t) ≤
      (transitionMatrix (generator (interchangeRates 6 prismRates)) t *ᵥ prismLayerTest)
        (Function.Embedding.refl _) := by
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt 13 := ⟨_, rfl⟩
  rw [← hs]
  have hs0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg 13
  have hs2 : s ^ 2 = 13 := by rw [hs]; exact Real.sq_sqrt (by norm_num)
  have hs3 : 3 < s := by nlinarith
  have hs4 : s < 4 := by nlinarith
  have hsne : s ≠ 0 := by linarith
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = (s - 1) / (2 * s) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = (s + 1) / (2 * s) := ⟨_, rfl⟩
  have hαβ : α + β = 1 := by rw [hα, hβ]; field_simp; ring
  have hμ : α * ((3 + s) / 2) + β * ((3 - s) / 2) = 1 := by
    rw [hα, hβ]; field_simp; ring
  have hp : ((3 + s) / 2) ^ 2 = 3 * ((3 + s) / 2) + 1 := by linear_combination hs2 / 4
  have hm : ((3 - s) / 2) ^ 2 = 3 * ((3 - s) / 2) + 1 := by linear_combination hs2 / 4
  have ep := prismLayerPlane_eigen hp
  have em := prismLayerPlane_eigen hm
  rw [show (10 : ℝ) - 2 * ((3 + s) / 2) = 7 - s by ring] at ep
  rw [show (10 : ℝ) - 2 * ((3 - s) / 2) = 7 + s by ring] at em
  have h3 : transitionMatrix (generator (interchangeRates 6 prismRates)) t *ᵥ
      ((3 : ℝ) • prismLayerTest) = (2 : ℝ) • (Real.exp (-2 * t) • prismLayerFirst) +
      (α • (Real.exp (-(7 - s) * t) • (prismLayerSecond + ((3 + s) / 2) • prismLayerThird)) +
        β • (Real.exp (-(7 + s) * t) •
          (prismLayerSecond + ((3 - s) / 2) • prismLayerThird))) := by
    rw [prismLayerTest_decomposition hαβ hμ, Matrix.mulVec_add, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
      transitionMatrix_mulVec prismLayerFirst_eigen, transitionMatrix_mulVec ep,
      transitionMatrix_mulVec em]
  have hv := congrFun h3 (Function.Embedding.refl _)
  rw [Matrix.mulVec_smul] at hv
  obtain ⟨r1, r2, r3⟩ := prismLayer_refl
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, prismLayerFirst, prismLayerSecond,
    prismLayerThird, r1, r2, r3] at hv
  push_cast at hv
  have hA : α * (-1 + (3 + s) / 2 * -2) + β * (-1 + (3 - s) / 2 * -2) = -3 := by
    rw [hα, hβ]; field_simp; ring
  have hB : β * (-1 + (3 - s) / 2 * -2) ≤ 0 := by
    rw [hβ, show (-1 + (3 - s) / 2 * -2) = s - 4 by ring]
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by linarith) (by linarith))
      (by linarith)
  have hexp : Real.exp (-(7 + s) * t) ≤ Real.exp (-(7 - s) * t) :=
    Real.exp_le_exp.2 (by nlinarith [mul_nonneg hs0 ht])
  have k1 : (α * (-1 + (3 + s) / 2 * -2) + β * (-1 + (3 - s) / 2 * -2)) *
      Real.exp (-(7 - s) * t) = -3 * Real.exp (-(7 - s) * t) := by rw [hA]
  have k2 := mul_le_mul_of_nonpos_left hexp hB
  nlinarith [k1, k2, hv]

theorem prism_interchange_ge {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-2 * t) - 1 / 2 * Real.exp (-(7 - Real.sqrt 13) * t) ≤
      worstCaseDistance (generator (interchangeRates 6 prismRates)) t := by
  rw [worstCaseDistance_interchange]
  refine le_trans ?_ (totalVariation_ge_of_abs_le_one _ _ prismLayerTest abs_prismLayerTest_le)
  have hsum : ∑ s, (transitionMatrix (generator (interchangeRates 6 prismRates)) t
      (Function.Embedding.refl _) s - 1 / (Fintype.card (Fin 6 ↪ Fin 6) : ℝ)) *
        prismLayerTest s =
      (transitionMatrix (generator (interchangeRates 6 prismRates)) t *ᵥ prismLayerTest)
        (Function.Embedding.refl _) := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, prismLayerTest_sum, mul_zero,
      sub_zero]
    rfl
  rw [hsum]
  have := prism_interchange_test_ge ht
  linarith

end

end B0155
