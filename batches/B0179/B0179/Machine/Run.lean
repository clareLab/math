module

public import B0179.Machine.Secondary
public import B0179.Machine.Estimate

@[expose] public noncomputable section

namespace B0179.Machine

open B0177

open PPFormula Matrix RingExpr

universe u

variable {M : Machine} {R : Type u} [Ring R] {r : SylvesterRank R} {n : ℕ}
  {v : Letter M.states M.counters → RM R n n} {δ : ℝ}

def initial (M : Machine) (m : ℕ) (j : Fin M.counters) : ℕ := if j.val = 0 then m else 0

structure Computes (M : Machine) (m T : ℕ) (β : ℝ) : Prop where
  run : M.Run (M.initial m) (T + T + 1)
  last : M.config (M.initial m) (T + T + 1) = (M.final, M.initial m)
  value : M.output 32 (M.initial m) T = 32 ^ T * β
  countdown : ∀ j ≤ T, ∀ i, (M.config (M.initial m) (T + (T - j))).2 i ≤ m + j
  divide : ∀ j < T, (M.edgeAt (M.initial m) (T + (T - (j + 1)))).label = Label.divide
  exit : (M.edgeAt (M.initial m) (T + T)).label = Label.plain

theorem stepError_nonneg (hδ : 0 ≤ δ) (k t : ℕ) : 0 ≤ stepError k δ t := by
  unfold stepError guardCost
  positivity

theorem stepError_succ (hδ : 0 ≤ δ) (k t : ℕ) :
    stepError k δ (t + 1) ≤ 4 * stepError k δ t := by
  unfold stepError guardCost
  rw [pow_succ]
  push_cast
  have h₁ : 0 ≤ (2 : ℝ) ^ t * δ := by positivity
  have h₂ : 0 ≤ (t : ℝ) * 2 ^ t * δ := by positivity
  have h₃ : 0 ≤ (t : ℝ) * δ := by positivity
  have h₄ : 0 ≤ (k : ℝ) * δ := by positivity
  have h₅ : 0 ≤ (k : ℝ) * t * δ := by positivity
  linarith

variable (r v) in
def stateDim (side : Fin 2) (c : M.Config) : ℝ := (stateLayer v side c.1 c.2).dim r

variable (hres : ∀ e, M.residual r v e ≤ δ) (hδ : 0 ≤ δ) (hw : M.WellFormed)

include hres hδ hw

theorem step_bounds {a : Fin M.counters → ℕ} {j t : ℕ}
    (hj : (M.test (M.config a j).1).isSome)
    (ht : ∀ i, (M.config a j).2 i ≤ t) :
    32 * stateDim r v 0 (M.config a j) ≤
      stateDim r v 0 (M.config a (j + 1)) + stepError M.counters δ t ∧
    (M.edgeAt a j).label.factor 32 * stateDim r v 1 (M.config a j) +
      (M.edgeAt a j).label.increment * 32 * stateDim r v 0 (M.config a j) ≤
        stateDim r v 1 (M.config a (j + 1)) + stepError M.counters δ t := by
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hj
  rw [M.config_succ_of_test hi, edgeAt, hi]
  exact ⟨primary_le hres hδ hw hi ht, secondary_le hres hδ hw hi ht⟩

theorem computation_le {m T : ℕ} {β : ℝ} (hc : M.Computes m T β) (hb : β ≤ 1) :
    β * (stateLayer v 0 M.start (M.initial m)).dim r ≤
      (stateLayer v 1 M.final (M.initial m)).dim r / 32 + 11 * stepError M.counters δ m := by
  let a := M.initial m
  let x (j : ℕ) := stateDim r v 0 (M.config a j)
  let y (j : ℕ) := stateDim r v 1 (M.config a j)
  let z (j : ℕ) := y (T + (T - j))
  let E (j : ℕ) := stepError M.counters δ (m + j)
  let l (j : ℕ) := (M.edgeAt a j).label
  have hs (j : ℕ) (hj : j < T) := step_bounds hres hδ hw
    (hc.run.running j (by omega)) (t := m + j) (fun i =>
      (M.counter_le (M.initial m) j i).trans (Nat.add_le_add_right
        (by unfold initial; split <;> omega) j))
  have hz (j : ℕ) (hj : j < T) : z (j + 1) / 32 ≤ z j + E (j + 1) := by
    have h := (step_bounds hres hδ hw
      (hc.run.running (T + (T - (j + 1))) (by omega)) (hc.countdown (j + 1) hj)).2
    rw [hc.divide j hj, show T + (T - (j + 1)) + 1 = T + (T - j) by omega] at h
    simp only [Label.factor, Label.increment, zero_mul, add_zero] at h
    dsimp only [z, y, a, E]
    linarith only [h]
  have hy : 32 * z 0 ≤ (stateLayer v 1 M.final (M.initial m)).dim r + E 0 := by
    have h := (step_bounds hres hδ hw (hc.run.running (T + T) (by omega))
      (hc.countdown 0 (Nat.zero_le T))).2
    rw [hc.exit, hc.last] at h
    simpa only [z, y, a, E, stateDim, Nat.sub_zero, Label.factor, Label.increment,
      zero_mul, add_zero] using h
  exact output_bound x y (M.output 32 a) E z l
    (fun _ => stepError_nonneg hδ _ _)
    (fun j => by simpa only [E, Nat.add_assoc] using stepError_succ hδ M.counters (m + j))
    rfl (dim_nonneg r _) (fun _ _ => rfl) (fun j hj => (hs j hj).1)
    (fun j hj => (hs j hj).2) (by simp [z]) hz hb hc.value hy

end B0179.Machine
