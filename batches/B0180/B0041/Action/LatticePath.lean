module

public import B0041.Basic.QVec
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0041

open Finset

variable {d : ℕ} {ι : Type*} [Fintype ι]

def pathPoint (p : Fin d → ℤ) (v : ι → Fin d → ℤ) (n : ι → ℤ) (c : ι → ℕ) : Fin d → ℤ :=
  p + ∑ j, ((c j : ℤ) * Int.sign (n j)) • v j

def ProportionalSteps (n : ι → ℤ) (c : ι → ℕ) : Prop :=
  (∀ j, c j ≤ (n j).natAbs) ∧ ∃ τ : ℚ, 0 ≤ τ ∧ τ ≤ 1 ∧
    ∀ j, (c j : ℚ) ≤ τ * (n j).natAbs ∧ τ * (n j).natAbs ≤ c j + 1

theorem pathPoint_nrm_le (p : Fin d → ℤ) (v : ι → Fin d → ℤ) (n : ι → ℤ) (c : ι → ℕ) {ρ : ℕ}
    (hv : ∀ j, nrm (v j) ≤ ρ) (hc : ProportionalSteps n c) :
    nrm (pathPoint p v n c) ≤ max (nrm p) (nrm (p + ∑ j, n j • v j)) + Fintype.card ι * ρ := by
  obtain ⟨-, τ, hτ0, hτ1, hτ⟩ := hc
  rw [nrm_le_iff]
  intro t
  apply natAbs_le_of_abs_le
  set q := p + ∑ j, n j • v j with hq
  set M : ℕ := max (nrm p) (nrm q) with hM
  have hpt : ((pathPoint p v n c t : ℤ) : ℚ) =
      p t + ∑ j, ((c j : ℚ) * Int.sign (n j)) * v j t := by
    simp [pathPoint, Finset.sum_apply]
  have hqt : ((q t : ℤ) : ℚ) = p t + ∑ j, (n j : ℚ) * v j t := by
    simp [hq, Finset.sum_apply]
  have hp' : |(p t : ℚ)| ≤ M := abs_le_of_natAbs_le ((natAbs_le_nrm p t).trans (le_max_left _ _))
  have hq' : |(q t : ℚ)| ≤ M := abs_le_of_natAbs_le ((natAbs_le_nrm q t).trans (le_max_right _ _))
  have hL : |(1 - τ) * p t + τ * q t| ≤ M := by
    calc |(1 - τ) * p t + τ * q t| ≤ |(1 - τ) * p t| + |τ * q t| := abs_add_le _ _
      _ = (1 - τ) * |(p t : ℚ)| + τ * |(q t : ℚ)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hτ0]
      _ ≤ (1 - τ) * M + τ * M := by
          have h1 : 0 ≤ 1 - τ := by linarith
          have h2 := mul_le_mul_of_nonneg_left hp' h1
          have h3 := mul_le_mul_of_nonneg_left hq' hτ0
          linarith
      _ = M := by ring
  have hterm : ∀ j, |((c j : ℚ) * Int.sign (n j) - τ * n j) * v j t| ≤ ρ := by
    intro j
    have e : (c j : ℚ) * Int.sign (n j) - τ * n j =
        Int.sign (n j) * ((c j : ℚ) - τ * (n j).natAbs) := by
      rw [← cast_sign_mul_natAbs (n j)]
      ring
    have h1 : |(c j : ℚ) - τ * (n j).natAbs| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [(hτ j).1, (hτ j).2]
    have h2 : |((c j : ℚ) * Int.sign (n j) - τ * n j)| ≤ 1 := by
      rw [e, abs_mul]
      calc |(Int.sign (n j) : ℚ)| * |(c j : ℚ) - τ * (n j).natAbs| ≤ 1 * 1 :=
            mul_le_mul (abs_sign_le_one _) h1 (abs_nonneg _) zero_le_one
        _ = 1 := by ring
    have h3 : |(v j t : ℚ)| ≤ ρ := (abs_le_nrm (v j) t).trans (by exact_mod_cast hv j)
    rw [abs_mul]
    calc |((c j : ℚ) * Int.sign (n j) - τ * n j)| * |(v j t : ℚ)| ≤ 1 * ρ :=
          mul_le_mul h2 h3 (abs_nonneg _) zero_le_one
      _ = ρ := one_mul _
  have key : |((pathPoint p v n c t : ℤ) : ℚ) - ((1 - τ) * p t + τ * q t)| ≤
      Fintype.card ι * ρ := by
    rw [hpt, hqt]
    have e : (p t : ℚ) + ∑ j, (c j : ℚ) * Int.sign (n j) * v j t -
        ((1 - τ) * p t + τ * (p t + ∑ j, (n j : ℚ) * v j t)) =
        ∑ j, (c j : ℚ) * Int.sign (n j) * v j t - τ * ∑ j, (n j : ℚ) * v j t := by ring
    rw [e, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc |∑ j, ((c j : ℚ) * Int.sign (n j) * v j t - τ * ((n j : ℚ) * v j t))|
        ≤ ∑ j, |(c j : ℚ) * Int.sign (n j) * v j t - τ * ((n j : ℚ) * v j t)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : ι, (ρ : ℚ) := Finset.sum_le_sum fun j _ => by
          have := hterm j
          rwa [sub_mul, mul_assoc τ] at this
      _ = Fintype.card ι * ρ := by simp
  have := abs_sub_abs_le_abs_sub ((pathPoint p v n c t : ℤ) : ℚ) ((1 - τ) * p t + τ * q t)
  push_cast
  linarith

theorem exists_proportional_pathPoint [DecidableEq ι] (P : (Fin d → ℤ) → Prop) (p : Fin d → ℤ)
    (v : ι → Fin d → ℤ) (n : ι → ℤ) {ρ R : ℕ} (hv : ∀ j, nrm (v j) ≤ ρ)
    (hR : max (nrm p) (nrm (p + ∑ j, n j • v j)) + Fintype.card ι * ρ ≤ R) (hp : P p)
    (hstep : ∀ x j, P x → nrm (x + Int.sign (n j) • v j) ≤ R → P (x + Int.sign (n j) • v j)) :
    ∀ m ≤ ∑ j, (n j).natAbs, ∃ c, ProportionalSteps n c ∧ ∑ j, c j = m ∧ P (pathPoint p v n c) := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨0, ⟨fun j => Nat.zero_le _, 0, le_rfl, zero_le_one, fun j => by simp⟩, by simp, ?_⟩
    simpa [pathPoint] using hp
  | succ m ih =>
    intro hm
    obtain ⟨c, ⟨hcle, τ, hτ0, hτ1, hτ⟩, hcs, hPc⟩ := ih (by omega)
    have hex : ∃ j, c j < (n j).natAbs := by
      by_contra hno
      push Not at hno
      have : ∑ j, (n j).natAbs ≤ ∑ j, c j := Finset.sum_le_sum fun j _ => hno j
      omega
    set U := univ.filter fun j => c j < (n j).natAbs with hUdef
    have hU : U.Nonempty := by
      obtain ⟨j, hj⟩ := hex
      exact ⟨j, mem_filter.2 ⟨mem_univ _, hj⟩⟩
    obtain ⟨js, hjs, hmin⟩ := U.exists_min_image (fun j => ((c j : ℚ) + 1) / (n j).natAbs) hU
    have hjs' : c js < (n js).natAbs := (mem_filter.1 hjs).2
    have hpos : (0 : ℚ) < (n js).natAbs := by exact_mod_cast (by omega : 0 < (n js).natAbs)
    set τ' : ℚ := ((c js : ℚ) + 1) / (n js).natAbs with hτ'def
    have hτ'm : τ' * (n js).natAbs = c js + 1 := div_mul_cancel₀ _ hpos.ne'
    have hττ' : τ ≤ τ' := by
      rw [hτ'def, le_div_iff₀ hpos]
      exact (hτ js).2
    have hτ'1 : τ' ≤ 1 := by
      rw [hτ'def, div_le_one hpos]
      exact_mod_cast hjs'
    have hτ'0 : 0 ≤ τ' := le_trans hτ0 hττ'
    set c' := Function.update c js (c js + 1) with hc'def
    have hinv : ProportionalSteps n c' := by
      refine ⟨fun j => ?_, τ', hτ'0, hτ'1, fun j => ?_⟩
      · by_cases h : j = js
        · rw [h, hc'def, Function.update_self]
          omega
        · rw [hc'def, Function.update_of_ne h]
          exact hcle j
      · by_cases h : j = js
        · rw [h, hc'def, Function.update_self, hτ'm]
          push_cast
          constructor <;> linarith
        · rw [hc'def, Function.update_of_ne h]
          have hn0 : (0 : ℚ) ≤ (n j).natAbs := Nat.cast_nonneg _
          constructor
          · exact (hτ j).1.trans (mul_le_mul_of_nonneg_right hττ' hn0)
          · by_cases hj : c j < (n j).natAbs
            · have hjU : j ∈ U := mem_filter.2 ⟨mem_univ _, hj⟩
              have hposj : (0 : ℚ) < (n j).natAbs := by exact_mod_cast (by omega : 0 < (n j).natAbs)
              have := hmin j hjU
              rw [← le_div_iff₀ hposj]
              exact this
            · have hcj : c j = (n j).natAbs := le_antisymm (hcle j) (not_lt.1 hj)
              rw [hcj]
              have : τ' * (n j).natAbs ≤ 1 * (n j).natAbs :=
                mul_le_mul_of_nonneg_right hτ'1 hn0
              linarith
    have hupdN : ∀ j, c' j = c j + if j = js then 1 else 0 := by
      intro j
      by_cases h : j = js
      · rw [h, hc'def, Function.update_self, ite_eq_left rfl]
      · rw [hc'def, Function.update_of_ne h, ite_eq_right h, add_zero]
    have hsum : ∑ j, c' j = m + 1 := by
      simp only [hupdN, Finset.sum_add_distrib, hcs, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hpt : pathPoint p v n c' = pathPoint p v n c + Int.sign (n js) • v js := by
      unfold pathPoint
      rw [add_assoc]
      congr 1
      have : ∀ j, ((c' j : ℤ) * Int.sign (n j)) • v j =
          ((c j : ℤ) * Int.sign (n j)) • v j + if j = js then Int.sign (n j) • v j else 0 := by
        intro j
        rw [hupdN j]
        by_cases h : j = js
        · rw [ite_eq_left h, ite_eq_left h]
          push_cast
          rw [add_mul, one_mul, add_smul]
        · rw [ite_eq_right h, ite_eq_right h, add_zero, add_zero]
      simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    refine ⟨c', hinv, hsum, ?_⟩
    rw [hpt]
    apply hstep _ js hPc
    rw [← hpt]
    exact (pathPoint_nrm_le p v n c' hv hinv).trans hR

theorem mem_of_steps (P : (Fin d → ℤ) → Prop) (p : Fin d → ℤ) (v : ι → Fin d → ℤ) (n : ι → ℤ)
    {ρ R : ℕ} (hv : ∀ j, nrm (v j) ≤ ρ)
    (hR : max (nrm p) (nrm (p + ∑ j, n j • v j)) + Fintype.card ι * ρ ≤ R) (hp : P p)
    (hstep : ∀ x j, P x → nrm (x + Int.sign (n j) • v j) ≤ R → P (x + Int.sign (n j) • v j)) :
    P (p + ∑ j, n j • v j) := by
  classical
  obtain ⟨c, ⟨hcle, -⟩, hcs, hPc⟩ := exists_proportional_pathPoint P p v n hv hR hp hstep _ le_rfl
  have hc : ∀ j, c j = (n j).natAbs := by
    have := (Finset.sum_eq_sum_iff_of_le (fun j _ => hcle j)).1 hcs
    exact fun j => this j (mem_univ j)
  have e : pathPoint p v n c = p + ∑ j, n j • v j := by
    unfold pathPoint
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hc j, mul_comm, Int.sign_mul_natAbs]
  rwa [e] at hPc

end B0041
