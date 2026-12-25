module

public import B0059.Basic.Chars

@[expose] public section

namespace B0059

open Matrix Statements

noncomputable section

def toZ4 (j : Fin 4) : ZMod 4 := j

def ofZ4 (a : ZMod 4) : Fin 4 := a

def coef (j : Fin 4) (t : Fin 3) : ZMod 4 := if j = t.succ then 1 else 0

theorem toZ4_cons (w : Target) (j : Fin 4) :
    toZ4 ((Fin.cons (0 : Fin 4) w : Fin 4 → Fin 4) j) = ∑ t, toZ4 (w t) * coef j t := by
  refine Fin.cases ?_ (fun s => ?_) j
  · rw [Fin.cons_zero, Finset.sum_eq_zero fun t _ => by
      rw [coef, ite_eq_right (Fin.succ_ne_zero t).symm, mul_zero]]
    rfl
  · rw [Fin.cons_succ, Finset.sum_eq_single s, coef, ite_eq_left rfl, mul_one]
    · intro b _ hb
      rw [coef, ite_eq_right (fun h => hb (Fin.succ_injective _ h).symm), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ s) h

theorem phase_eq (w : Target) (j : Fin 4) :
    phase w j = ZMod.stdAddChar (∑ t, toZ4 (w t) * coef j t) := by
  rw [← toZ4_cons]
  exact I_pow_val _

theorem norm_phase (w : Target) (j : Fin 4) : ‖phase w j‖ = 1 := by
  rw [phase_eq]
  exact norm_stdAddChar _

theorem star_phase_mul_self (w : Target) (j : Fin 4) : star (phase w j) * phase w j = 1 := by
  rw [star_mul_self_eq, norm_phase, one_pow, Complex.ofReal_one]

theorem controlledPhase_apply (a b : Fin 4 × Target) :
    controlledPhase a b = if a = b then phase a.2 a.1 else 0 := by
  rw [controlledPhase, Matrix.diagonal_apply]

theorem target_char_sum (n : Fin 3 → ZMod 4) :
    ∑ w : Target, ZMod.stdAddChar (∑ t, toZ4 (w t) * n t) = if ∀ t, n t = 0 then 64 else 0 := by
  calc ∑ w : Target, ZMod.stdAddChar (∑ t, toZ4 (w t) * n t)
      = ∏ t, ∑ a : Fin 4, ZMod.stdAddChar (toZ4 a * n t) := by
        rw [Fintype.prod_sum]
        exact Finset.sum_congr rfl fun w _ => stdAddChar_sum _ _
    _ = ∏ t, (if n t = 0 then ((4 : ℕ) : ℂ) else 0) :=
        Finset.prod_congr rfl fun t _ => sum_stdAddChar_mul 4 (n t)
    _ = if ∀ t, n t = 0 then 64 else 0 := by
        rw [Fintype.prod_ite_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        norm_num

theorem sum_phase2 (j k : Fin 4) :
    ∑ w : Target, star (phase w j) * phase w k = if j = k then 64 else 0 := by
  have e : ∀ w : Target, star (phase w j) * phase w k =
      ZMod.stdAddChar (∑ t, toZ4 (w t) * (coef k t - coef j t)) := by
    intro w
    rw [phase_eq, phase_eq, star_stdAddChar, ← AddChar.map_add_eq_mul]
    congr 1
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have hc : ∀ j k : Fin 4, (∀ t, coef k t - coef j t = 0) ↔ j = k := by
    decide
  rw [Finset.sum_congr rfl fun w _ => e w, target_char_sum]
  by_cases h : j = k
  · rw [ite_eq_left ((hc j k).mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h ((hc j k).mp h')), ite_eq_right h]

theorem sum_phase4 (j k l m : Fin 4) :
    ∑ w : Target, star (phase w j) * phase w k * star (phase w l) * phase w m =
      if (j = k ∧ l = m) ∨ (j = m ∧ l = k) then 64 else 0 := by
  have e : ∀ w : Target, star (phase w j) * phase w k * star (phase w l) * phase w m =
      ZMod.stdAddChar (∑ t, toZ4 (w t) * (coef k t + coef m t - coef j t - coef l t)) := by
    intro w
    rw [phase_eq, phase_eq, phase_eq, phase_eq, star_stdAddChar, star_stdAddChar,
      ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  have hc : ∀ j k l m : Fin 4, (∀ t, coef k t + coef m t - coef j t - coef l t = 0) ↔
      (j = k ∧ l = m) ∨ (j = m ∧ l = k) := by
    decide
  rw [Finset.sum_congr rfl fun w _ => e w, target_char_sum]
  by_cases h : (j = k ∧ l = m) ∨ (j = m ∧ l = k)
  · rw [ite_eq_left ((hc j k l m).mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h ((hc j k l m).mp h')), ite_eq_right h]

theorem exists_phase_rep (a : Fin 4 → ZMod 4) : ∃ (w : Target) (e : ZMod 4),
    ∀ j, (ZMod.stdAddChar (a j) : ℂ) = ZMod.stdAddChar e * phase w j := by
  refine ⟨fun t => ofZ4 (a t.succ - a 0), a 0, fun j => ?_⟩
  rw [phase_eq, ← toZ4_cons, ← AddChar.map_add_eq_mul]
  congr 1
  refine Fin.cases ?_ (fun s => ?_) j
  · rw [Fin.cons_zero]
    exact (add_zero _).symm
  · rw [Fin.cons_succ]
    exact (add_sub_cancel _ _).symm

end

end B0059
