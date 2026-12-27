module

public import B0144.CycleCoordinates

@[expose] public noncomputable section

open Finset Function

namespace B0144

open Statements

def IsAdjacencyMatrix {α : Type*} (A : α → α → ℝ) : Prop :=
  (∀ i j, A i j = 0 ∨ A i j = 1) ∧ (∀ i j, A i j = A j i) ∧ ∀ i, A i i = 0

theorem isAdjacencyMatrix_adjMatrix {α : Type*} (G : SimpleGraph α) [DecidableRel G.Adj] :
    IsAdjacencyMatrix (G.adjMatrix ℝ) := by
  refine ⟨fun i j => ?_, fun i j => ?_, fun i => ?_⟩
  · by_cases h : G.Adj i j <;> simp [SimpleGraph.adjMatrix_apply, h]
  · simp [SimpleGraph.adjMatrix_apply, G.adj_comm]
  · simp [SimpleGraph.adjMatrix_apply]

theorem IsAdjacencyMatrix.comp {α β : Type*} {A : α → α → ℝ} (hA : IsAdjacencyMatrix A)
    (f : β → α) : IsAdjacencyMatrix (fun i j => A (f i) (f j)) :=
  ⟨fun _ _ => hA.1 _ _, fun _ _ => hA.2.1 _ _, fun _ => hA.2.2 _⟩

theorem IsAdjacencyMatrix.nonneg {α : Type*} {A : α → α → ℝ} (hA : IsAdjacencyMatrix A)
    (i j : α) : 0 ≤ A i j := by
  rcases hA.1 i j with h | h <;> norm_num [h]

theorem IsAdjacencyMatrix.le_one {α : Type*} {A : α → α → ℝ} (hA : IsAdjacencyMatrix A)
    (i j : α) : A i j ≤ 1 := by
  rcases hA.1 i j with h | h <;> norm_num [h]

section Configuration

variable {ℓ : ℕ} [NeZero ℓ]

def shiftCost (A B : ZMod ℓ → ZMod ℓ → ℝ) (x y : ZMod ℓ) : ℝ :=
  ∑ i, ∑ j, |A i j - B (i + x) (j + y)|

def meanShiftCost (A B : ZMod ℓ → ZMod ℓ → ℝ) : ℝ :=
  (shiftCost A B 0 0 + shiftCost A B 1 1) / 2

def rotationCost (A B : ZMod ℓ → ZMod ℓ → ℝ) (ρ : ZMod ℓ → ZMod ℓ) : ℝ :=
  ∑ i, ∑ j, |A i j - B (ρ i) (ρ j)|

def meanRotationCost (A B : ZMod ℓ → ZMod ℓ → ℝ) (ζ : ZMod ℓ → Bool) : ℝ :=
  (rotationCost A B (runRotation (Equiv.addRight 1) ζ) +
    rotationCost A B (runRotation (Equiv.addRight 1) (fun i => !ζ i))) / 2

def CycleBound (κ b : ℝ) (A B : ZMod ℓ → ZMod ℓ → ℝ) : Prop :=
  ∃ β : ℝ, ∃ ζ : ZMod ℓ → Bool, 0 ≤ β ∧ β ≤ b ∧ β ≤ 1 ∧
    (1 - β) * meanShiftCost A B + β * meanRotationCost A B ζ ≤
      κ / 2 * (meanShiftCost A B + shiftCost A B 0 1)

theorem shiftCost_one_zero {A B : ZMod ℓ → ZMod ℓ → ℝ} (hA : ∀ i j, A i j = A j i)
    (hB : ∀ i j, B i j = B j i) : shiftCost A B 1 0 = shiftCost A B 0 1 := by
  unfold shiftCost
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [hA j i, hB (j + 1) (i + 0)]

end Configuration

variable {V : Type*} [Fintype V] (π : Equiv.Perm V)

def cycleRestriction (r : V) (A : V → V → ℝ) :
    ZMod (minimalPeriod π r) → ZMod (minimalPeriod π r) → ℝ :=
  fun i j => A (cycleCoord π r i) (cycleCoord π r j)

open scoped Classical in
def cycleIndex (r v : V) : ZMod (minimalPeriod π r) :=
  if h : ∃ i, cycleCoord π r i = v then h.choose else 0

theorem cycleIndex_cycleCoord (r : V) (i : ZMod (minimalPeriod π r)) :
    cycleIndex π r (cycleCoord π r i) = i := by
  have h : ∃ j, cycleCoord π r j = cycleCoord π r i := ⟨i, rfl⟩
  unfold cycleIndex
  rw [dite_eq_left h]
  exact cycleCoord_injective π r h.choose_spec

def withinCost (A B : V → V → ℝ) (z : V → Bool) (β : V → ℝ) (v v' : V) : ℝ :=
  ((1 - β v) * (|A v v' - B v v'| + |A v v' - B (π v) (π v')|) +
    β v * (|A v v' - B (runRotation π z v) (runRotation π z v')| +
      |A v v' - B (runRotation π (fun x => !z x) v) (runRotation π (fun x => !z x) v')|)) / 2

theorem runRotation_cycleCoord (r : V) (z : V → Bool) (ζ : ZMod (minimalPeriod π r) → Bool)
    (hz : ∀ i, z (cycleCoord π r i) = ζ i) (i : ZMod (minimalPeriod π r)) :
    runRotation π z (cycleCoord π r i) =
      cycleCoord π r (runRotation (Equiv.addRight 1) ζ i) := by
  rw [runRotation_semiconj π (Equiv.addRight 1) (cycleCoord π r) (cycleCoord_injective π r)
    (fun u => apply_cycleCoord π r u) z i]
  have hze : z ∘ cycleCoord π r = ζ := funext hz
  rw [hze]

theorem sum_withinCost_cycleCoord (A B : V → V → ℝ) (r : V) (z : V → Bool) (β : V → ℝ)
    (β₀ : ℝ) (ζ : ZMod (minimalPeriod π r) → Bool) (hz : ∀ i, z (cycleCoord π r i) = ζ i)
    (hβ : ∀ i, β (cycleCoord π r i) = β₀) :
    ∑ i, ∑ j, withinCost π A B z β (cycleCoord π r i) (cycleCoord π r j) =
      (1 - β₀) * meanShiftCost (cycleRestriction π r A) (cycleRestriction π r B) +
        β₀ * meanRotationCost (cycleRestriction π r A) (cycleRestriction π r B) ζ := by
  have hR := runRotation_cycleCoord π r z ζ hz
  have hR' := runRotation_cycleCoord π r (fun x => !z x) (fun i => !ζ i)
    (fun i => by simp only [hz])
  simp only [withinCost, hβ, apply_cycleCoord, hR, hR', meanShiftCost, meanRotationCost,
    shiftCost, rotationCost, cycleRestriction, add_zero]
  simp only [← sum_add_distrib, mul_sum, sum_div]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem sum_meanPairCost_cycleCoord (A B : V → V → ℝ) (hA : ∀ v v', A v v' = A v' v)
    (hB : ∀ v v', B v v' = B v' v) (r : V) :
    ∑ i, ∑ j, meanPairCost π A B (cycleCoord π r i) (cycleCoord π r j) =
      (meanShiftCost (cycleRestriction π r A) (cycleRestriction π r B) +
        shiftCost (cycleRestriction π r A) (cycleRestriction π r B) 0 1) / 2 := by
  have h10 := shiftCost_one_zero (A := cycleRestriction π r A) (B := cycleRestriction π r B)
    (fun i j => hA _ _) (fun i j => hB _ _)
  have e1 : ∑ i, ∑ j, meanPairCost π A B (cycleCoord π r i) (cycleCoord π r j) =
      (shiftCost (cycleRestriction π r A) (cycleRestriction π r B) 0 0 +
        shiftCost (cycleRestriction π r A) (cycleRestriction π r B) 0 1 +
        shiftCost (cycleRestriction π r A) (cycleRestriction π r B) 1 0 +
        shiftCost (cycleRestriction π r A) (cycleRestriction π r B) 1 1) / 4 := by
    simp only [meanPairCost, shiftCost, cycleRestriction, apply_cycleCoord, add_zero, add_div,
      sum_div, sum_add_distrib]
  rw [e1, h10, meanShiftCost]
  ring

omit [Fintype V] in
theorem meanPairCost_nonneg (A B : V → V → ℝ) (v v' : V) : 0 ≤ meanPairCost π A B v v' := by
  unfold meanPairCost
  positivity

open scoped Classical in
theorem le_of_cycleBound (A B : V → V → ℝ) (hA : IsAdjacencyMatrix A) (hB : IsAdjacencyMatrix B)
    (D κ : ℝ) (b : ℕ → ℝ) (hD : ∀ ρ : Equiv.Perm V, D ≤ editCost A B ρ)
    (hcyc : ∀ r : V, CycleBound κ (b (minimalPeriod π r)) (cycleRestriction π r A)
      (cycleRestriction π r B))
    (hcross : ∀ v v', ¬ π.SameCycle v v' → meanPairCost π A B v v' ≠ 0 →
      1 + b (minimalPeriod π v) + b (minimalPeriod π v') ≤ κ) :
    D ≤ κ * ∑ v, ∑ v', meanPairCost π A B v v' := by
  unfold CycleBound at hcyc
  choose β ζ hβ0 hβb hβ1 hβ using hcyc
  set z : V → Bool := fun v => ζ (cycleRep π v) (cycleIndex π (cycleRep π v) v) with hzdef
  set βg : V → ℝ := fun v => β (cycleRep π v) with hβgdef
  have hdec := decoupling π A B D hD z βg (fun v => ⟨hβ0 _, hβ1 _⟩)
    (fun v => by simp only [hβgdef, cycleRep_apply])
  refine hdec.trans ?_
  show (∑ v, ∑ v', if π.SameCycle v v' then withinCost π A B z βg v v'
    else (1 + βg v + βg v') * meanPairCost π A B v v') ≤ _
  have hsplit : ∀ X Y : V → V → ℝ, (∑ v, ∑ v', if π.SameCycle v v' then X v v' else Y v v') =
      ∑ v, ∑ v', (if π.SameCycle v v' then X v v' else 0) +
        ∑ v, ∑ v', (if π.SameCycle v v' then 0 else Y v v') := by
    intro X Y
    rw [← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun v' _ => ?_
    split_ifs <;> ring
  have hm := hsplit (meanPairCost π A B) (meanPairCost π A B)
  simp only [ite_self] at hm
  rw [hsplit (withinCost π A B z βg) (fun v v' => (1 + βg v + βg v') * meanPairCost π A B v v'),
    hm, mul_add]
  apply add_le_add
  · rw [sum_sameCycle_eq π, sum_sameCycle_eq π, mul_sum]
    refine sum_le_sum fun r _ => ?_
    rw [mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    set r' := cycleRep π r with hr'
    have hrep : ∀ i, cycleRep π (cycleCoord π r' i) = r' := by
      intro i
      rw [← cycleRep_eq π (sameCycle_cycleCoord π r' i), hr', cycleRep_cycleRep]
    have hz : ∀ i, z (cycleCoord π r' i) = ζ r' i := by
      intro i
      simp only [hzdef]
      rw [hrep i, cycleIndex_cycleCoord]
    have hβr : ∀ i, βg (cycleCoord π r' i) = β r' := by
      intro i
      simp only [hβgdef, hrep i]
    rw [sum_withinCost_cycleCoord π A B r' z βg (β r') (ζ r') hz hβr,
      sum_meanPairCost_cycleCoord π A B hA.2.1 hB.2.1 r']
    have := hβ r'
    linarith
  · rw [mul_sum]
    refine sum_le_sum fun v _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun v' _ => ?_
    by_cases hs : π.SameCycle v v'
    · simp [hs]
    · rw [ite_eq_right hs, ite_eq_right hs]
      by_cases h0 : meanPairCost π A B v v' = 0
      · rw [h0]
        simp
      · have hc := hcross v v' hs h0
        have hv := hβb (cycleRep π v)
        have hv' := hβb (cycleRep π v')
        rw [minimalPeriod_eq_of_sameCycle π (sameCycle_cycleRep π v)] at hc
        rw [minimalPeriod_eq_of_sameCycle π (sameCycle_cycleRep π v')] at hc
        refine mul_le_mul_of_nonneg_right ?_ (meanPairCost_nonneg π A B v v')
        simp only [hβgdef]
        linarith

theorem deltaEd_le_of_cycleBound {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph V)
    (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] (σ τ : V ≃ W) (κ : ℝ)
    (b : ℕ → ℝ) (L : ℕ) (hL : ∀ v, minimalPeriod (τ.trans σ.symm) v ≤ L)
    (hcyc : ∀ (ℓ : ℕ) [NeZero ℓ], ℓ ≤ L → ∀ A B : ZMod ℓ → ZMod ℓ → ℝ,
      IsAdjacencyMatrix A → IsAdjacencyMatrix B → CycleBound κ (b ℓ) A B)
    (hcross : ∀ v v', ¬ Equiv.Perm.SameCycle (τ.trans σ.symm) v v' →
      halfIntegralPairCost G H σ τ v v' ≠ 0 →
      1 + b (minimalPeriod (τ.trans σ.symm) v) + b (minimalPeriod (τ.trans σ.symm) v') ≤ κ) :
    deltaEd G H ≤ κ * costOT G H (halfIntegralCoupling σ τ) := by
  have hA := isAdjacencyMatrix_adjMatrix G
  have hB := (isAdjacencyMatrix_adjMatrix H).comp σ
  refine deltaEd_le_of_le G H σ τ κ ?_
  simp only [halfIntegralPairCost_eq]
  refine le_of_cycleBound (τ.trans σ.symm) _ _ hA hB _ κ b
    (fun ρ => card_sq_mul_deltaEd_le_editCost G H σ ρ) (fun r => ?_) (fun v v' hs h0 => ?_)
  · exact hcyc _ (hL r) _ _ (hA.comp (cycleCoord _ r)) (hB.comp (cycleCoord _ r))
  · exact hcross v v' hs (by rwa [halfIntegralPairCost_eq])

end B0144
