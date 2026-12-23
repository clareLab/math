module

public import B0074.Graph.Incidence
public import B0074.Shift
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0074

open Statements

variable {Q : Type*} [Group Q]

def leftPerm (m : ℕ) : Q →* Equiv.Perm (Q × ZMod m) :=
  MonoidHom.mk' (fun g =>
    { toFun := fun p => (g * p.1, p.2)
      invFun := fun p => (g⁻¹ * p.1, p.2)
      left_inv := fun p => Prod.ext (inv_mul_cancel_left g p.1) rfl
      right_inv := fun p => Prod.ext (mul_inv_cancel_left g p.1) rfl })
    fun g h => Equiv.ext fun p => Prod.ext (mul_assoc g h p.1) rfl

def rightPerm (m : ℕ) (l : Q → ZMod m) : Q →* Equiv.Perm (Q × ZMod m) :=
  MonoidHom.mk' (fun g =>
    { toFun := fun p => (g * p.1, p.2 + l p.1 - l (g * p.1))
      invFun := fun p => (g⁻¹ * p.1, p.2 + l p.1 - l (g⁻¹ * p.1))
      left_inv := fun p => Prod.ext (inv_mul_cancel_left g p.1) (by
        simp only [inv_mul_cancel_left]
        ring)
      right_inv := fun p => Prod.ext (mul_inv_cancel_left g p.1) (by
        simp only [mul_inv_cancel_left]
        ring) })
    fun g h => Equiv.ext fun p => Prod.ext (mul_assoc g h p.1) (by
      simp only [Equiv.Perm.mul_apply, Equiv.coe_fn_mk, mul_assoc]
      ring)

theorem leftPerm_apply (m : ℕ) (g : Q) (p : Q × ZMod m) : leftPerm m g p = (g * p.1, p.2) :=
  rfl

theorem rightPerm_apply (m : ℕ) (l : Q → ZMod m) (g : Q) (p : Q × ZMod m) :
    rightPerm m l g p = (g * p.1, p.2 + l p.1 - l (g * p.1)) :=
  rfl

theorem commute_rightPerm_shiftHom (m : ℕ) (l : Q → ZMod m) (g : Q)
    (a : Multiplicative (ZMod m)) : Commute (rightPerm m l g) (shiftHom Q m a) :=
  Equiv.ext fun p => Prod.ext rfl (by
    simp only [Equiv.Perm.mul_apply, rightPerm_apply, shiftHom_apply]
    ring)

theorem leftPerm_eq_rightPerm_mul (m : ℕ) (l : Q → ZMod m) (g : Q) (a : ZMod m)
    (hl : ∀ q, l (g * q) = a + l q) :
    leftPerm m g = rightPerm m l g * shiftHom Q m (Multiplicative.ofAdd a) :=
  Equiv.ext fun p => Prod.ext rfl (by
    simp only [Equiv.Perm.mul_apply, rightPerm_apply, shiftHom_apply, leftPerm_apply,
      toAdd_ofAdd, hl]
    ring)

variable {n k : ℕ}

def rowProduct (t h : Fin k → Fin n) (A : Fin k → Q) (v : Fin n) : Q :=
  ((List.finRange k).map fun e => A e ^ incidence t h v e).prod

theorem prism_isGroupSolution_of_orbitCocycle {m : ℕ} {t h : Fin k → Fin n} (l : Q → ZMod m)
    (A : Fin k → Q) (hA : ∀ e, A e ^ m = 1)
    (hAA : ∀ v e f, IsIncident t h v e → IsIncident t h v f → Commute (A e) (A f))
    (b : Fin (n + n) → ℤ)
    (hl : ∀ v q, l (rowProduct t h A v * q) =
      ((b (Fin.castAdd n v) + b (Fin.natAdd n v) : ℤ) : ZMod m) + l q) :
    IsGroupSolution m (prismIncidence t h fun _ => false) b
      (Fin.append (Fin.append (fun e => leftPerm m (A e)) fun e => rightPerm m l (A e)⁻¹)
        fun v => leftPerm m (rowProduct t h A v) * shift Q m ^ (-b (Fin.castAdd n v)))
      (shift Q m) := by
  have hcomm : ∀ v e f, Commute (A e ^ incidence t h v e) (A f ^ incidence t h v f) := by
    intro v e f
    by_cases he : IsIncident t h v e
    · by_cases hf : IsIncident t h v f
      · exact (hAA v e f he hf).zpow_zpow _ _
      · rw [incidence_eq_zero hf, zpow_zero]
        exact Commute.one_right _
    · rw [incidence_eq_zero he, zpow_zero]
      exact Commute.one_left _
  have hpow : ∀ v e, (A e ^ incidence t h v e) ^ m = 1 := fun v e => by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hA, one_zpow]
  have hsm : ∀ v, rowProduct t h A v ^ m = 1 := fun v =>
    prod_map_pow_eq_one _ (hcomm v) (hpow v) _
  have hAs : ∀ v e, IsIncident t h v e → Commute (A e) (rowProduct t h A v) := fun v e he =>
    commute_list_prod_of_forall _ _ _ fun f => by
      by_cases hf : IsIncident t h v f
      · exact (hAA v e f he hf).zpow_right _
      · rw [incidence_eq_zero hf, zpow_zero]
        exact Commute.one_right _
  have hLT : ∀ g : Q, Commute (leftPerm m g) (shift Q m) := fun _ => Equiv.ext fun _ => rfl
  have hLR : ∀ v, leftPerm m (rowProduct t h A v) = rightPerm m l (rowProduct t h A v) *
      shiftHom Q m (Multiplicative.ofAdd
        ((b (Fin.castAdd n v) + b (Fin.natAdd n v) : ℤ) : ZMod m)) := fun v =>
    leftPerm_eq_rightPerm_mul m l _ _ (hl v)
  have hTpow : ∀ z : ℤ, (shift Q m ^ z) ^ m = 1 := by
    intro z
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, shift_pow_self, one_zpow]
  refine prism_isGroupSolution b (shift Q m) _ _ _ ?_ ?_ ?_ (fun e => hLT _)
    (fun _ => commute_rightPerm_shiftHom m l _ (Multiplicative.ofAdd 1)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro e
    rw [← map_pow, hA, map_one]
  · intro e
    rw [← map_pow, inv_pow, hA, inv_one, map_one]
  · intro v
    rw [((hLT _).zpow_right _).mul_pow, ← map_pow, hsm, map_one, one_mul, hTpow]
  · intro v
    exact (hLT _).mul_left (Commute.zpow_left (Commute.refl _) _)
  · intro v e f he hf
    exact (hAA v e f he hf).map _
  · intro v e f he hf
    exact (hAA v e f he hf).inv_inv.map _
  · intro v e he
    exact ((hAs v e he).map _).mul_right ((hLT _).zpow_right _)
  · intro v e he
    rw [hLR v, mul_assoc]
    exact ((hAs v e he).inv_left.map _).mul_right ((commute_rightPerm_shiftHom m l _ _).mul_right
      ((commute_rightPerm_shiftHom m l _ (Multiplicative.ofAdd 1)).zpow_right _))
  · intro v
    rw [map_list_prod_zpow, ← rowProduct, mul_inv_rev, zpow_neg, inv_inv, ← mul_assoc,
      ((hLT _).zpow_right _).eq, mul_assoc, mul_inv_cancel, mul_one]
  · intro v
    rw [map_list_prod_zpow, prod_map_inv_zpow A (incidence t h v) (hcomm v), ← rowProduct, hLR v,
      ← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul, ← shift_zpow,
      ← zpow_add]
    congr 1
    ring

end B0074
