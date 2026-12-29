module

public import B0182.Range.OrbitPolynomial

@[expose] public section

namespace B0182

open Finset Function B0057 B0057.Statements

variable {V X : Type} [AddCommGroup V] [TopologicalSpace X] [AddAction V X]
  {P Q : X → UnitAddCircle} {d j k p : ℕ}

theorem iterate_phase {Y : Type*} {T : Y → Y} {Q : Y → UnitAddCircle}
    {c : UnitAddCircle} (h : ∀ x, Q (T x) = Q x + c) (n : ℕ) (x : Y) :
    Q (T^[n] x) = Q x + n • c := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply', h, ih, succ_nsmul, add_assoc]

theorem exists_nonzero_smul_of_pow {c : UnitAddCircle} (hc : c ≠ 0) {r : ℕ}
    (h : p ^ r • c = 0) : ∃ a : ℕ, a • c ≠ 0 ∧ p • a • c = 0 := by
  classical
  have he : ∃ i : ℕ, p ^ i • c = 0 := ⟨r, h⟩
  have hs := Nat.find_spec he
  cases e : Nat.find he with
  | zero => simp [e, hc] at hs
  | succ i =>
    refine ⟨p ^ i, Nat.find_min he (by omega), ?_⟩
    rwa [← mul_smul, ← pow_succ', ← e]

theorem dvd_of_phase_zero (hp : p.Prime) {c : UnitAddCircle} (hc : c ≠ 0)
    {r : ℕ} (h : p ^ r • c = 0) {a : ℕ} (ha : a • c = 0) : p ∣ a := by
  by_contra hn
  have hcop := ((hp.coprime_iff_not_dvd).2 hn).pow_left r
  have hd := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero h)
    (addOrderOf_dvd_of_nsmul_eq_zero ha)
  rw [hcop, Nat.dvd_one] at hd
  exact hc (AddMonoid.addOrderOf_eq_one_iff.1 hd)

variable {T : X → X} {z : X} (hc : ∀ v : V, Continuous fun x : X => v +ᵥ x)
  (hd : DenseRange (fun v : V => v +ᵥ z)) (ht : ∀ v : V, p • v = 0)
  (hT : Continuous T) (hv : ∀ (v : V) x, T (v +ᵥ x) = v +ᵥ T x)
  (hsep : ∀ x y : X, x ≠ y → ∃ Q, IsOrbitPolynomial V k Q ∧ Q x ≠ Q y)

include hc hd hT hv hsep in
theorem exists_minimum_degree_phase {r : ℕ} (hper : ∀ x, T^[p ^ r] x = x)
    (hne : ¬ ∀ x, T x = x) :
    ∃ j ≤ k, (∀ e < j, ∀ R, IsOrbitPolynomial V e R → ∀ x, R (T x) = R x) ∧
      ∃ (Q : X → UnitAddCircle) (c : UnitAddCircle), IsOrbitPolynomial V j Q ∧
        c ≠ 0 ∧ p • c = 0 ∧ ∀ x, Q (T x) - Q x = c := by
  classical
  obtain ⟨y, hy⟩ := not_forall.1 hne
  obtain ⟨R, hR, hne'⟩ := hsep _ _ hy
  have he : ∃ j, ∃ Q, IsOrbitPolynomial V j Q ∧ ∃ x, Q (T x) ≠ Q x := ⟨k, R, hR, y, hne'⟩
  let j := Nat.find he
  have hj : j ≤ k := Nat.find_min' he ⟨R, hR, y, hne'⟩
  have hfix : ∀ e < j, ∀ Q, IsOrbitPolynomial V e Q → ∀ x, Q (T x) = Q x :=
    fun e h Q hQ x => by
      by_contra hn
      exact Nat.find_min he h ⟨Q, hQ, x, hn⟩
  obtain ⟨Q, hQ, x, hx⟩ := Nat.find_spec he
  have hg := isOrbitPolynomial_sub_of_fixed hc hT hv hfix hQ
  rw [Nat.sub_self] at hg
  let b := Q (T z) - Q z
  have hconst (y) : Q (T y) - Q y = b := hg.eq_of_zero hd y
  have hb : b ≠ 0 := fun h => hx (sub_eq_zero.1 ((hconst x).trans h))
  have hper' : p ^ r • b = 0 := by
    have e := iterate_phase (fun y => (sub_eq_iff_eq_add'.1 (hconst y))) (p ^ r) z
    rwa [hper, eq_comm, add_eq_left] at e
  obtain ⟨a, ha, ha0⟩ := exists_nonzero_smul_of_pow hb hper'
  refine ⟨j, hj, hfix, _, _, hQ.nsmul a, ha, ha0, fun y => ?_⟩
  exact (smul_sub a _ _).symm.trans (congrArg (a • ·) (hconst y))

end B0182
