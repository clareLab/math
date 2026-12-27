module

public import B0144.CrossBounds
public import B0144.ProductWeights

@[expose] public noncomputable section

open Finset

namespace B0144

open Statements

variable {V : Type*} [Fintype V]

def candidatePerm (π : Equiv.Perm V) (z : V → Bool) : Fin 4 → Equiv.Perm V :=
  ![1, π, runRotationPerm π z, runRotationPerm π (fun x => !z x)]

def labelWeight (β : V → ℝ) (v : V) : Fin 4 → ℝ :=
  ![(1 - β v) / 2, (1 - β v) / 2, β v / 2, β v / 2]

def candidateCost (π : Equiv.Perm V) (A B : V → V → ℝ) (z : V → Bool) (i j : Fin 4)
    (v v' : V) : ℝ :=
  |A v v' - B (candidatePerm π z i v) (candidatePerm π z j v')|

def crossTerm (π : Equiv.Perm V) (A B : V → V → ℝ) (z : V → Bool) (β : V → ℝ) (v v' : V) : ℝ :=
  ∑ i, ∑ j, labelWeight β v i * labelWeight β v' j * candidateCost π A B z i j v v'

open scoped Classical in
def crossWeight (π : Equiv.Perm V) (x y : ℝ → ℝ) (β : V → ℝ) (v v' : V) : ℝ :=
  (if π.SameCycle v v' then 0 else 1) * (x (β v) * y (β v')) / 4

theorem sameCycle_candidatePerm (π : Equiv.Perm V) (z : V → Bool) (i : Fin 4) (v : V) :
    π.SameCycle v (candidatePerm π z i v) := by
  fin_cases i
  · exact Equiv.Perm.SameCycle.refl _ _
  · exact sameCycle_self_apply π v
  · exact sameCycle_runRotation π z v
  · exact sameCycle_runRotation π (fun x => !z x) v

omit [Fintype V] in
theorem sum_labelWeight (β : V → ℝ) (v : V) : ∑ i, labelWeight β v i = 1 := by
  simp [Fin.sum_univ_four, labelWeight]
  ring

omit [Fintype V] in
theorem labelWeight_nonneg (β : V → ℝ) (hβ : ∀ v, 0 ≤ β v ∧ β v ≤ 1) (v : V) (i : Fin 4) :
    0 ≤ labelWeight β v i := by
  have := hβ v
  fin_cases i <;> simp [labelWeight] <;> linarith

omit [Fintype V] in
theorem crossWeight_invariant (π : Equiv.Perm V) (x y : ℝ → ℝ) (β : V → ℝ)
    (hβπ : ∀ v, β (π v) = β v) (hx : ∀ v, 0 ≤ x (β v)) (hy : ∀ v, 0 ≤ y (β v)) :
    IsCycleInvariant π (crossWeight π x y β) := by
  classical
  refine ⟨fun v v' => ?_, fun v v' => ?_, fun v v' => ?_⟩
  · unfold crossWeight
    have := mul_nonneg (hx v) (hy v')
    split_ifs <;> positivity
  · simp only [crossWeight, hβπ, Equiv.Perm.sameCycle_apply_left]
  · simp only [crossWeight, hβπ, Equiv.Perm.sameCycle_apply_right]

open scoped Classical in
theorem cross_le (π : Equiv.Perm V) (A B : V → V → ℝ) (z : V → Bool) (β : V → ℝ)
    (hβ : ∀ v, 0 ≤ β v ∧ β v ≤ 1) (hβπ : ∀ v, β (π v) = β v) :
    ∑ v, ∑ v', (if π.SameCycle v v' then 0 else crossTerm π A B z β v v') ≤
      ∑ v, ∑ v', (if π.SameCycle v v' then 0 else
        (1 + β v + β v') * meanPairCost π A B v v') := by
  have h1 : ∀ v, 0 ≤ 1 - β v := fun v => by linarith [hβ v]
  have h0 : ∀ v, 0 ≤ β v := fun v => (hβ v).1
  have hN := selectiveShift_add π z
  have hR := sameCycle_runRotation π z
  have hR' := sameCycle_runRotation π (fun x => !z x)
  have iFF := crossWeight_invariant π (fun t => 1 - t) (fun t => 1 - t) β hβπ h1 h1
  have iAF := crossWeight_invariant π (fun t => t) (fun t => 1 - t) β hβπ h0 h1
  have iFA := crossWeight_invariant π (fun t => 1 - t) (fun t => t) β hβπ h1 h0
  have iAA := crossWeight_invariant π (fun t => t) (fun t => t) β hβπ h0 h0
  have mAF := sum_rotation_left_le π A B _ _ _ hN (runRotationPerm π z)
    (runRotationPerm π (fun x => !z x)) iAF (rowJump_le π A B _ z iAF)
  have mFA := sum_rotation_right_le π A B _ _ _ hN (runRotationPerm π z)
    (runRotationPerm π (fun x => !z x)) iFA (colJump_le π A B _ z iFA)
  have mAA := sum_rotation_both_le π A B _ _ _ hN (runRotationPerm π z)
    (runRotationPerm π (fun x => !z x)) hR hR' iAA (rowJump_le π A B _ z iAA)
    (colJump_le π A B _ z iAA)
  simp only [runRotationPerm_apply] at mAF mFA mAA
  have e1 : ∑ v, ∑ v', (if π.SameCycle v v' then 0 else crossTerm π A B z β v v') =
      4 * ∑ v, ∑ v', crossWeight π (fun t => 1 - t) (fun t => 1 - t) β v v' *
        meanPairCost π A B v v' +
      ∑ v, ∑ v', crossWeight π (fun t => t) (fun t => 1 - t) β v v' *
        (|A v v' - B (runRotation π z v) v'| + |A v v' - B (runRotation π z v) (π v')| +
          (|A v v' - B (runRotation π (fun x => !z x) v) v'| +
            |A v v' - B (runRotation π (fun x => !z x) v) (π v')|)) +
      ∑ v, ∑ v', crossWeight π (fun t => 1 - t) (fun t => t) β v v' *
        (|A v v' - B v (runRotation π z v')| + |A v v' - B (π v) (runRotation π z v')| +
          (|A v v' - B v (runRotation π (fun x => !z x) v')| +
            |A v v' - B (π v) (runRotation π (fun x => !z x) v')|)) +
      ∑ v, ∑ v', crossWeight π (fun t => t) (fun t => t) β v v' *
        (|A v v' - B (runRotation π z v) (runRotation π z v')| +
          |A v v' - B (runRotation π z v) (runRotation π (fun x => !z x) v')| +
          (|A v v' - B (runRotation π (fun x => !z x) v) (runRotation π z v')| +
            |A v v' - B (runRotation π (fun x => !z x) v)
              (runRotation π (fun x => !z x) v')|)) := by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => sum_congr rfl fun v' _ => ?_
    simp only [crossTerm, crossWeight, meanPairCost, candidateCost, Fin.sum_univ_four,
      labelWeight, candidatePerm, Matrix.cons_val,
      Equiv.Perm.one_apply,
      runRotationPerm_apply]
    split_ifs <;> ring
  have e2 : 4 * ∑ v, ∑ v', crossWeight π (fun t => 1 - t) (fun t => 1 - t) β v v' *
        meanPairCost π A B v v' +
      8 * ∑ v, ∑ v', crossWeight π (fun t => t) (fun t => 1 - t) β v v' *
        meanPairCost π A B v v' +
      8 * ∑ v, ∑ v', crossWeight π (fun t => 1 - t) (fun t => t) β v v' *
        meanPairCost π A B v v' +
      12 * ∑ v, ∑ v', crossWeight π (fun t => t) (fun t => t) β v v' *
        meanPairCost π A B v v' =
      ∑ v, ∑ v', (if π.SameCycle v v' then 0 else
        (1 + β v + β v') * meanPairCost π A B v v') := by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => sum_congr rfl fun v' _ => ?_
    simp only [crossWeight]
    split_ifs <;> ring
  linarith

open scoped Classical in
theorem decoupling (π : Equiv.Perm V) (A B : V → V → ℝ) (D : ℝ)
    (hD : ∀ ρ : Equiv.Perm V, D ≤ editCost A B ρ) (z : V → Bool) (β : V → ℝ)
    (hβ : ∀ v, 0 ≤ β v ∧ β v ≤ 1) (hβπ : ∀ v, β (π v) = β v) :
    D ≤ ∑ v, ∑ v', if π.SameCycle v v' then
        ((1 - β v) * (|A v v' - B v v'| + |A v v' - B (π v) (π v')|) +
          β v * (|A v v' - B (runRotation π z v) (runRotation π z v')| +
            |A v v' - B (runRotation π (fun x => !z x) v)
              (runRotation π (fun x => !z x) v')|)) / 2
      else (1 + β v + β v') * meanPairCost π A B v v' := by
  set S := Equiv.Perm.SameCycle.setoid π
  set cc : V → Quotient S := fun v => Quotient.mk S v
  have hcc : ∀ v v', cc v = cc v' ↔ π.SameCycle v v' := fun v v' => Quotient.eq
  have hβc : ∀ {x y}, π.SameCycle x y → β y = β x := fun {x _} h =>
    weight_left_of_sameCycle (a := fun v (_ : V) => β v) (fun v _ => hβπ v) h x
  set w : Quotient S → Fin 4 → ℝ := fun c => labelWeight β (Quotient.out c)
  have hwc : ∀ v, w (cc v) = labelWeight β v := by
    intro v
    have : π.SameCycle (Quotient.out (cc v)) v := Quotient.exact (Quotient.out_eq (cc v))
    simp only [w, labelWeight, hβc this]
  have hw : ∀ c, ∑ j, w c j = 1 := fun c => sum_labelWeight β _
  have hw0 : ∀ c j, 0 ≤ w c j := fun c j => labelWeight_nonneg β hβ _ j
  have hinj : ∀ f : Quotient S → Fin 4,
      Function.Injective (fun v => candidatePerm π z (f (cc v)) v) := by
    intro f v v' h
    simp only at h
    have h1 := sameCycle_candidatePerm π z (f (cc v)) v
    have h2 := sameCycle_candidatePerm π z (f (cc v')) v'
    have hvv : π.SameCycle v v' := h1.trans (h ▸ h2.symm)
    have : cc v = cc v' := (hcc v v').mpr hvv
    rw [this] at h
    exact (candidatePerm π z (f (cc v'))).injective h
  have hρ : ∀ f : Quotient S → Fin 4, D ≤ ∑ v, ∑ v',
      candidateCost π A B z (f (cc v)) (f (cc v')) v v' := fun f =>
    hD (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (hinj f)))
  calc D ≤ ∑ f : Quotient S → Fin 4, (∏ c, w c (f c)) *
        ∑ v, ∑ v', candidateCost π A B z (f (cc v)) (f (cc v')) v v' :=
        le_sum_prod_mul w hw hw0 _ D hρ
    _ = ∑ v, ∑ v', ∑ f : Quotient S → Fin 4, (∏ c, w c (f c)) *
        candidateCost π A B z (f (cc v)) (f (cc v')) v v' := by
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun v _ => sum_comm
    _ = ∑ v, ∑ v', if π.SameCycle v v' then
          ((1 - β v) * (|A v v' - B v v'| + |A v v' - B (π v) (π v')|) +
            β v * (|A v v' - B (runRotation π z v) (runRotation π z v')| +
              |A v v' - B (runRotation π (fun x => !z x) v)
                (runRotation π (fun x => !z x) v')|)) / 2
        else crossTerm π A B z β v v' := by
        refine sum_congr rfl fun v _ => sum_congr rfl fun v' _ => ?_
        split_ifs with h
        · have hc : cc v' = cc v := (hcc v' v).mpr h.symm
          simp only [hc]
          rw [sum_prod_mul_apply w hw (cc v) (fun j => candidateCost π A B z j j v v'), hwc]
          simp only [candidateCost, Fin.sum_univ_four, labelWeight, candidatePerm,
            Matrix.cons_val,
            Equiv.Perm.one_apply,
            runRotationPerm_apply]
          ring
        · have hc : cc v ≠ cc v' := fun e => h ((hcc v v').mp e)
          rw [sum_prod_mul_apply₂ w hw hc (fun i j => candidateCost π A B z i j v v'),
            hwc, hwc]
          rfl
    _ ≤ _ := by
        have hsplit : ∀ (X Y : V → V → ℝ), (∑ v, ∑ v', if π.SameCycle v v' then X v v'
            else Y v v') = ∑ v, ∑ v', (if π.SameCycle v v' then X v v' else 0) +
            ∑ v, ∑ v', (if π.SameCycle v v' then 0 else Y v v') := by
          intro X Y
          rw [← sum_add_distrib]
          refine sum_congr rfl fun v _ => ?_
          rw [← sum_add_distrib]
          refine sum_congr rfl fun v' _ => ?_
          split_ifs <;> ring
        rw [hsplit _ (fun v v' => crossTerm π A B z β v v'),
          hsplit _ (fun v v' => (1 + β v + β v') * meanPairCost π A B v v')]
        have := cross_le π A B z β hβ hβπ
        linarith

open scoped Classical in
def CycleDecoupling : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] (σ τ : V ≃ W) (z : V → Bool)
    (β : V → ℝ), (∀ v, 0 ≤ β v ∧ β v ≤ 1) → (∀ v, β ((τ.trans σ.symm) v) = β v) →
    (Fintype.card V : ℝ) ^ 2 * deltaEd G H ≤
      ∑ v, ∑ v', if Equiv.Perm.SameCycle (τ.trans σ.symm) v v' then
          ((1 - β v) * (pairCost G H σ v v' + pairCost G H τ v v') +
            β v * (pairCost G H (σ ∘ runRotation (τ.trans σ.symm) z) v v' +
              pairCost G H (σ ∘ runRotation (τ.trans σ.symm) (fun x => !z x)) v v')) / 2
        else (1 + β v + β v') * halfIntegralPairCost G H σ τ v v'

theorem cycleDecoupling : CycleDecoupling := by
  intro V W _ _ G H _ _ σ τ z β hβ hβπ
  refine (decoupling (τ.trans σ.symm) (G.adjMatrix ℝ) (fun v v' => H.adjMatrix ℝ (σ v) (σ v'))
    _ (fun ρ => card_sq_mul_deltaEd_le_editCost G H σ ρ) z β hβ hβπ).trans (le_of_eq ?_)
  refine sum_congr rfl fun v _ => sum_congr rfl fun v' _ => ?_
  split_ifs with h
  · simp [pairCost]
  · rw [halfIntegralPairCost_eq]

end B0144
