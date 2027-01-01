module

public import B0198.Cohomology.Defs
public import Nyll.JannsenWingberg.Tame.StageOrder
import Mathlib.Tactic.Ring

public section

namespace B0198.Cohomology

open JannsenWingberg.TamePresentation

theorem double_inertia_period {q : ℕ} (h : Odd q) (m : ℕ) :
    2 * inertiaPeriod q 1 m ∣ inertiaPeriod q 2 m := by
  simp only [inertiaPeriod, frobeniusPeriod, one_mul, mul_comm 2 m.factorial, pow_mul]
  obtain ⟨k, hk⟩ := h.pow (n := m.factorial)
  refine ⟨k + 1, ?_⟩
  rw [hk, Nat.add_sub_cancel]
  have e : (2 * k + 1) ^ 2 = 2 * (2 * k) * (k + 1) + 1 := by ring
  rw [e, Nat.add_sub_cancel]

theorem reduce_period {G : Type} [Group G] {g : G} {m : ℕ} (h : g ^ m = 1) (a : ℕ) :
    g ^ (a % m) = g ^ a := by
  calc
    _ = g ^ (a % m + m * (a / m)) := by rw [pow_add, pow_mul, h, one_pow, mul_one]
    _ = g ^ a := by rw [Nat.mod_add_div]

theorem stage_residues {q : ℕ} (hq : 1 < q) (m : ℕ) :
    ∃ i j : Carrier q → ℕ, IsLocallyConstant i ∧ IsLocallyConstant j ∧
      ∀ a b : ℕ, i (tau q ^ a * sigma q ^ b) = a % inertiaPeriod q 2 m ∧
        j (tau q ^ a * sigma q ^ b) = b % frobeniusPeriod 2 m := by
  let r := stageProjection q 2 m
  let e := Equiv.ofBijective _ (stage_powers_bijective hq zero_lt_two m)
  have : Finite (Stage q 2 m) := stage_finite hq zero_lt_two m
  have lc : IsLocallyConstant r := (IsLocallyConstant.iff_continuous _).mpr r.continuous_toFun
  refine ⟨_, _, lc.comp (fun z => (e.symm z).1.val),
    lc.comp (fun z => (e.symm z).2.val), fun a b => ?_⟩
  let i : Fin (inertiaPeriod q 2 m) :=
    ⟨_, Nat.mod_lt a (inertiaPeriod_pos hq zero_lt_two m)⟩
  let j : Fin (frobeniusPeriod 2 m) := ⟨_, Nat.mod_lt b (frobeniusPeriod_pos zero_lt_two m)⟩
  have eq : e.symm (r (tau q ^ a * sigma q ^ b)) = (i, j) := by
    apply e.symm_apply_eq.mpr
    change r (tau q ^ a * sigma q ^ b) =
      r (tau q) ^ (a % inertiaPeriod q 2 m) * r (sigma q) ^ (b % frobeniusPeriod 2 m)
    rw [map_mul, map_pow, map_pow]
    exact (congrArg₂ (· * ·) (reduce_period (stage_tau_pow q 2 m) a)
      (reduce_period (stage_sigma_pow q 2 m) b)).symm
  change (e.symm (r (tau q ^ a * sigma q ^ b))).1.val = i.val ∧
    (e.symm (r (tau q ^ a * sigma q ^ b))).2.val = j.val
  rw [eq]
  exact ⟨rfl, rfl⟩

end B0198.Cohomology
