module

public import B0155.Prism.Certificate
public import B0155.Chain.Decay
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

namespace B0155

open Matrix Finset

noncomputable section

def IsClassFunction (f : (Fin 6 ↪ Fin 6) → ℝ) : Prop :=
  ∀ x y, prismClass x = prismClass y → f x = f y

theorem isClassFunction_iff (f : (Fin 6 ↪ Fin 6) → ℝ) :
    IsClassFunction f ↔ ∃ c : Fin 84 → ℝ, f = fun x => c (prismClass x) := by
  classical
  constructor
  · intro hf
    refine ⟨fun i => if h : ∃ x, prismClass x = i then f h.choose else 0, ?_⟩
    funext x
    have h : ∃ y, prismClass y = prismClass x := ⟨x, rfl⟩
    simp only [dite_eq_left h]
    exact (hf _ _ h.choose_spec).symm
  · rintro ⟨c, rfl⟩ x y hxy
    simp only [hxy]

theorem isClassFunction_generator {f : (Fin 6 ↪ Fin 6) → ℝ} (hf : IsClassFunction f) :
    IsClassFunction (generator (interchangeRates 6 prismRates) *ᵥ f) := by
  obtain ⟨c, rfl⟩ := (isClassFunction_iff f).1 hf
  intro x y hxy
  rw [generator_mulVec_classFunction, generator_mulVec_classFunction, hxy]

theorem isClassFunction_exp {A : Matrix (Fin 6 ↪ Fin 6) (Fin 6 ↪ Fin 6) ℝ}
    (hA : ∀ f, IsClassFunction f → IsClassFunction (A *ᵥ f)) {f : (Fin 6 ↪ Fin 6) → ℝ}
    (hf : IsClassFunction f) : IsClassFunction (NormedSpace.exp A *ᵥ f) := by
  have hpow : ∀ m : ℕ, ∀ f, IsClassFunction f → IsClassFunction (A ^ m *ᵥ f) := by
    intro m
    induction m with
    | zero =>
      intro f hf
      simpa using hf
    | succ m ih =>
      intro f hf
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      exact hA _ (ih f hf)
  intro x y hxy
  have hs : ∀ z, HasSum (fun m : ℕ => ((((m.factorial : ℝ)⁻¹) • A ^ m) *ᵥ f) z)
      ((NormedSpace.exp A *ᵥ f) z) := fun z => by
    simp only [Matrix.mulVec, dotProduct]
    exact hasSum_sum fun j _ => (exp_hasSum_apply A z j).mul_right (f j)
  refine (hs x).unique ((hs y).congr_fun fun m => ?_)
  rw [Matrix.smul_mulVec, Pi.smul_apply, Pi.smul_apply, hpow m f hf x y hxy]

theorem isClassFunction_transitionMatrix (t : ℝ) {f : (Fin 6 ↪ Fin 6) → ℝ}
    (hf : IsClassFunction f) :
    IsClassFunction (transitionMatrix (generator (interchangeRates 6 prismRates)) t *ᵥ f) := by
  refine isClassFunction_exp (fun g hg => ?_) hf
  rw [Matrix.smul_mulVec]
  intro x y hxy
  simp only [Pi.smul_apply]
  rw [isClassFunction_generator hg x y hxy]

theorem prismLayerFirst_class (x : Fin 6 ↪ Fin 6) :
    prismLayerFirst x = (classLayer (prismClass x) : ℝ) := by
  rw [prismLayerFirst, layerFunction_eq_classLayer]

theorem classSize_sums :
    ∑ i : Fin 84, (classSize i : ℤ) = 720 ∧ ∑ i : Fin 84, (classSize i : ℤ) * classLayer i = 0 ∧
      ∑ i : Fin 84, (classSize i : ℤ) * classLayer i ^ 2 = 1296 ∧
        ∑ i : Fin 84, (classSize i : ℤ) * |classLayer i| = 864 := by
  decide +kernel

theorem sum_prismLayerFirst : ∑ x : Fin 6 ↪ Fin 6, prismLayerFirst x = 0 := by
  have h := sum_classFunction fun i => (classLayer i : ℝ)
  simp only [← prismLayerFirst_class] at h
  rw [h]
  exact_mod_cast classSize_sums.2.1

theorem sum_sq_prismLayerFirst : ∑ x : Fin 6 ↪ Fin 6, prismLayerFirst x ^ 2 = 1296 := by
  have h := sum_classFunction fun i => (classLayer i : ℝ) ^ 2
  simp only [← prismLayerFirst_class] at h
  rw [h]
  exact_mod_cast classSize_sums.2.2.1

theorem sum_abs_prismLayerFirst : ∑ x : Fin 6 ↪ Fin 6, |prismLayerFirst x| = 864 := by
  have h := sum_classFunction fun i => |(classLayer i : ℝ)|
  simp only [← prismLayerFirst_class] at h
  rw [h]
  exact_mod_cast classSize_sums.2.2.2

theorem prismLayerFirst_refl : prismLayerFirst (Function.Embedding.refl _) = 3 := by
  rw [prismLayerFirst, prismLayer_refl.1]
  norm_num

theorem card_embedding_six : Fintype.card (Fin 6 ↪ Fin 6) = 720 := by
  rw [Fintype.card_embedding_eq]
  decide

theorem sum_classFunction_generator (c : Fin 84 → ℝ) :
    ∑ x : Fin 6 ↪ Fin 6, c (prismClass x) *
        (generator (interchangeRates 6 prismRates) *ᵥ fun y => c (prismClass y)) x =
      ∑ i, (classSize i : ℝ) * c i *
        (9 * c i - ∑ j, ((neighbourClasses i).count j.val : ℝ) * c j) := by
  simp only [generator_mulVec_classFunction]
  rw [sum_classFunction (fun i => c i * (9 * c i - ((neighbourClasses i).map (liftClass c)).sum))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_map_liftClass _ (neighbourClasses_lt i)]
  ring

theorem prism_quadratic_ge (c : Fin 84 → ℝ) (h1 : ∑ x : Fin 6 ↪ Fin 6, c (prismClass x) = 0)
    (hG : ∑ x : Fin 6 ↪ Fin 6, c (prismClass x) * prismLayerFirst x = 0) :
    5 / 2 * ∑ x : Fin 6 ↪ Fin 6, c (prismClass x) ^ 2 ≤
      ∑ x : Fin 6 ↪ Fin 6, c (prismClass x) *
        (generator (interchangeRates 6 prismRates) *ᵥ fun y => c (prismClass y)) x := by
  have hc := certificate_nonneg c
  rw [certificate_identity] at hc
  have e1 : ∑ i, (classSize i : ℝ) * c i = 0 := by
    rw [← sum_classFunction]
    exact h1
  have eG : ∑ i, (classSize i : ℝ) * (classLayer i : ℝ) * c i = 0 := by
    have := sum_classFunction fun i => c i * (classLayer i : ℝ)
    simp only [← prismLayerFirst_class] at this
    calc ∑ i, (classSize i : ℝ) * (classLayer i : ℝ) * c i =
        ∑ i, (classSize i : ℝ) * (c i * (classLayer i : ℝ)) :=
          Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [← this, hG]
  rw [sum_classFunction_generator, sum_classFunction (fun i => c i ^ 2)]
  rw [e1, eG] at hc
  linarith

def prismResidual (x : Fin 6 ↪ Fin 6) : ℝ :=
  (if x = Function.Embedding.refl _ then 720 else 0) - 1 - 5 / 3 * prismLayerFirst x

theorem isClassFunction_prismResidual : IsClassFunction prismResidual := by
  refine (isClassFunction_iff _).2 ⟨fun i => (if i = 0 then 720 else 0) - 1 -
    5 / 3 * (classLayer i : ℝ), ?_⟩
  funext x
  simp only [prismResidual, prismLayerFirst_class]
  congr 2
  exact if_congr (prismClass_eq_zero_iff x).symm rfl rfl

theorem sum_prismResidual : ∑ x : Fin 6 ↪ Fin 6, prismResidual x = 0 := by
  simp only [prismResidual, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_prismLayerFirst,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    card_embedding_six]
  norm_num

theorem sum_prismResidual_mul_layer :
    ∑ x : Fin 6 ↪ Fin 6, prismResidual x * prismLayerFirst x = 0 := by
  have e : ∀ x, prismResidual x * prismLayerFirst x = (if x = Function.Embedding.refl _ then
      720 * prismLayerFirst x else 0) - prismLayerFirst x - 5 / 3 * prismLayerFirst x ^ 2 := by
    intro x
    simp only [prismResidual]
    split_ifs <;> ring
  simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_prismLayerFirst,
    sum_sq_prismLayerFirst, Finset.sum_ite_eq', Finset.mem_univ, ite_true, prismLayerFirst_refl]
  norm_num

theorem sum_sq_prismResidual : ∑ x : Fin 6 ↪ Fin 6, prismResidual x ^ 2 = 514080 := by
  have e : ∀ x, prismResidual x ^ 2 = (if x = Function.Embedding.refl _ then
      720 ^ 2 - 2 * 720 - 2 * 720 * 5 / 3 * prismLayerFirst x else 0) + 1 +
        2 * 5 / 3 * prismLayerFirst x + 25 / 9 * prismLayerFirst x ^ 2 := by
    intro x
    simp only [prismResidual]
    split_ifs <;> ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, sum_prismLayerFirst,
    sum_sq_prismLayerFirst, Finset.sum_ite_eq', Finset.mem_univ, ite_true, prismLayerFirst_refl,
    Finset.sum_const, Finset.card_univ, card_embedding_six]
  norm_num

theorem prism_residual_decay {t : ℝ} (ht : 0 ≤ t) :
    ∑ x, (transitionMatrix (generator (interchangeRates 6 prismRates)) t *ᵥ prismResidual) x ^ 2
      ≤ Real.exp (-5 * t) * 514080 := by
  have hsymm := fun s => transitionMatrix_isSymm (generator_isSymm
    (isReversibleRates_interchange_unitRates 6 triangularPrism).1) s
  have h := sum_sq_transitionMatrix_mulVec_le (generator (interchangeRates 6 prismRates))
    prismResidual (c := 5 / 2) (fun s => ?_) ht
  · rw [sum_sq_prismResidual] at h
    convert h using 3
    ring
  obtain ⟨c, hc⟩ := (isClassFunction_iff _).1
    (isClassFunction_transitionMatrix s isClassFunction_prismResidual)
  have h1 : ∑ x : Fin 6 ↪ Fin 6, c (prismClass x) = 0 := by
    have := sum_mulVec_mul_of_isSymm (hsymm s) prismResidual fun _ => 1
    rw [transitionMatrix_mulVec_one] at this
    simp only [mul_one, hc] at this
    rw [this, sum_prismResidual]
  have hG : ∑ x : Fin 6 ↪ Fin 6, c (prismClass x) * prismLayerFirst x = 0 := by
    have := sum_mulVec_mul_of_isSymm (hsymm s) prismResidual prismLayerFirst
    rw [transitionMatrix_mulVec prismLayerFirst_eigen, hc] at this
    rw [this]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [show ∑ x, prismResidual x * (Real.exp (-2 * s) * prismLayerFirst x) =
      Real.exp (-2 * s) * ∑ x, prismResidual x * prismLayerFirst x by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring,
      sum_prismResidual_mul_layer, mul_zero]
  have hq := prism_quadratic_ge c h1 hG
  rw [hc]
  exact hq

theorem prism_interchange_le {t : ℝ} (ht : 0 ≤ t) :
    worstCaseDistance (generator (interchangeRates 6 prismRates)) t ≤
      Real.exp (-2 * t) + 14 * Real.exp (-5 / 2 * t) := by
  set L := generator (interchangeRates 6 prismRates)
  set P := transitionMatrix L t
  have hsymm : P.IsSymm := transitionMatrix_isSymm (generator_isSymm
    (isReversibleRates_interchange_unitRates 6 triangularPrism).1) t
  rw [worstCaseDistance_interchange, card_embedding_six]
  set ρ := Function.Embedding.refl (Fin 6)
  have hrow : ∀ y, 720 * P ρ y - 1 = 5 / 3 * Real.exp (-2 * t) * prismLayerFirst y +
      (P *ᵥ prismResidual) y := by
    intro y
    have hdec : prismResidual = (fun z => (if z = ρ then (720 : ℝ) else 0)) - (fun _ => 1) -
        (5 / 3 : ℝ) • prismLayerFirst := by
      funext z
      simp [prismResidual, ρ]
    have h1 : (P *ᵥ fun z => if z = ρ then (720 : ℝ) else 0) y = 720 * P ρ y := by
      simp only [Matrix.mulVec, dotProduct, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      rw [hsymm.apply ρ y]
      ring
    have h2 : (P *ᵥ fun _ => (1 : ℝ)) y = 1 := by
      rw [transitionMatrix_mulVec_one]
    have h3 : (P *ᵥ prismLayerFirst) y = Real.exp (-2 * t) * prismLayerFirst y := by
      rw [transitionMatrix_mulVec prismLayerFirst_eigen]
      simp
    rw [hdec, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [h1, h2, h3]
    ring
  unfold totalVariation
  have hterm : ∀ y, |P ρ y - 1 / ((720 : ℕ) : ℝ)| ≤ (5 / 3 * Real.exp (-2 * t) *
      |prismLayerFirst y| + |(P *ᵥ prismResidual) y|) / 720 := by
    intro y
    have e : P ρ y - 1 / ((720 : ℕ) : ℝ) = (720 * P ρ y - 1) / 720 := by
      push_cast
      ring
    rw [e, hrow, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 720)]
    refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans ?_) (by norm_num)
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 5 / 3 * Real.exp (-2 * t))]
  have hsum := Finset.sum_le_sum fun y (_ : y ∈ univ) => hterm y
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, sum_abs_prismLayerFirst] at hsum
  have hcs : ∑ y, |(P *ᵥ prismResidual) y| ≤ 20160 * Real.exp (-5 / 2 * t) := by
    have h1 : (∑ y, |(P *ᵥ prismResidual) y|) ^ 2 ≤ 720 * (Real.exp (-5 * t) * 514080) := by
      refine (sq_sum_le_card_mul_sum_sq (s := Finset.univ)).trans ?_
      simp only [sq_abs, Finset.card_univ, card_embedding_six]
      push_cast
      exact mul_le_mul_of_nonneg_left (prism_residual_decay ht) (by norm_num)
    have h2 : 720 * (Real.exp (-5 * t) * 514080) ≤ (20160 * Real.exp (-5 / 2 * t)) ^ 2 := by
      have e : Real.exp (-5 * t) = Real.exp (-5 / 2 * t) ^ 2 := by
        rw [← Real.exp_nat_mul]
        ring_nf
      rw [e]
      nlinarith [sq_nonneg (Real.exp (-5 / 2 * t))]
    exact (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
      two_ne_zero).1 (h1.trans h2)
  calc (∑ y, |P ρ y - 1 / ((720 : ℕ) : ℝ)|) / 2
      ≤ ((5 / 3 * Real.exp (-2 * t) * 864 + ∑ y, |(P *ᵥ prismResidual) y|) / 720) / 2 :=
        div_le_div_of_nonneg_right hsum (by norm_num)
    _ ≤ ((5 / 3 * Real.exp (-2 * t) * 864 + 20160 * Real.exp (-5 / 2 * t)) / 720) / 2 := by
        gcongr
    _ = Real.exp (-2 * t) + 14 * Real.exp (-5 / 2 * t) := by ring

end

end B0155
