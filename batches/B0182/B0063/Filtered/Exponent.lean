module

public import B0057.BinomialValuation

@[expose] public section

namespace B0063

open Finset Function B0057 B0057.Statements

def ceilExponent (p ℓ j : ℕ) : ℕ :=
  (j - ℓ + (p - 2)) / (p - 1)

variable {p : ℕ}

theorem ceilExponent_le_iff (hp : 2 ≤ p) {ℓ j d : ℕ} :
    ceilExponent p ℓ j ≤ d ↔ j ≤ ℓ + d * (p - 1) := by
  unfold ceilExponent
  rw [← Nat.lt_add_one_iff, Nat.div_lt_iff_lt_mul (by omega), add_one_mul]
  generalize d * (p - 1) = M
  omega

theorem ceilExponent_eq_zero (hp : 2 ≤ p) {ℓ j : ℕ} (h : j ≤ ℓ) : ceilExponent p ℓ j = 0 :=
  Nat.le_zero.1 ((ceilExponent_le_iff hp).2 (by omega))

theorem le_add_ceilExponent_mul (hp : 2 ≤ p) (ℓ j : ℕ) :
    j ≤ ℓ + ceilExponent p ℓ j * (p - 1) :=
  (ceilExponent_le_iff hp).1 le_rfl

theorem ceilExponent_mono (hp : 2 ≤ p) (ℓ : ℕ) {j j' : ℕ} (h : j ≤ j') :
    ceilExponent p ℓ j ≤ ceilExponent p ℓ j' :=
  (ceilExponent_le_iff hp).2 ((le_add_ceilExponent_mul hp ℓ j').trans' h)

theorem lt_of_lt_ceilExponent (hp : 2 ≤ p) {ℓ j d : ℕ} (h : d < ceilExponent p ℓ j) :
    ℓ + d * (p - 1) < j := by
  by_contra h'
  have h2 : ceilExponent p ℓ j ≤ d := (ceilExponent_le_iff hp).2 (by omega)
  omega

theorem pow_ceilExponent_dvd [hp : Fact p.Prime] {V : Type*} [AddCommGroup V] {s : ℕ}
    {R : V → ℤ} (hR : HasPadicDegree p s R) {t : ℕ} (h : Fin t → V) (x : V) :
    (p : ℤ) ^ ceilExponent p s t ∣ cubeDiff R h x := by
  by_cases h0 : ceilExponent p s t = 0
  · rw [h0, pow_zero]
    exact one_dvd _
  · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h0
    rw [hj]
    exact hR j t h x (lt_of_lt_ceilExponent hp.out.two_le (by omega))

theorem hasPadicDegree_prod_val [Fact p.Prime] {n : ℕ} (S : Finset (Fin n)) :
    HasPadicDegree p S.card (fun x : Fin n → ZMod p => ∏ j ∈ S, ((x j).val : ℤ)) := by
  have h := hasPadicDegree_prod_choose (L := S.card) (p := p)
    (R := fun i (x : Fin n → ZMod p) =>
      ((Pi.evalAddMonoidHom (fun _ => ZMod p) (S.equivFin.symm i : Fin n) x).val : ℤ))
    (s := fun _ => 1) (m := fun _ => 1)
    (fun i => hasPadicDegree_val_comp _) (fun _ => le_rfl)
  have e1 : ∑ i : Fin S.card, (fun _ => 1) i * (fun _ => 1) i = S.card := by simp
  have e2 : (fun y : Fin n → ZMod p => ∏ i : Fin S.card,
      Ring.choose (((Pi.evalAddMonoidHom (fun _ => ZMod p) (S.equivFin.symm i : Fin n) y).val :
        ℤ)) ((fun _ => 1) i)) = fun x => ∏ j ∈ S, ((x j).val : ℤ) := by
    funext y
    simp only [Ring.choose_one_right, Pi.evalAddMonoidHom_apply]
    rw [← Finset.prod_coe_sort S]
    exact Equiv.prod_comp S.equivFin.symm (fun j : S => ((y j).val : ℤ))
  rw [e1, e2] at h
  exact h

end B0063
