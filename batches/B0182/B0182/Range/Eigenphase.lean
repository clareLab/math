module

public import B0182.Range.PhaseLifting
public import B0182.Range.MinimumDegree

@[expose] public section

namespace B0182

open Finset Function B0057 B0057.Statements B0058

variable {V X : Type} [AddCommGroup V] [TopologicalSpace X] [AddAction V X]
  {P Q : X → UnitAddCircle} {d j k p : ℕ}

variable {T : X → X} {z : X} (hc : ∀ v : V, Continuous fun x : X => v +ᵥ x)
  (hd : DenseRange (fun v : V => v +ᵥ z)) (ht : ∀ v : V, p • v = 0)
  (hT : Continuous T) (hv : ∀ (v : V) x, T (v +ᵥ x) = v +ᵥ T x)
  (hsep : ∀ x y : X, x ≠ y → ∃ Q, IsOrbitPolynomial V k Q ∧ Q x ≠ Q y)

variable [hp : Fact p.Prime]

include hc hd ht hT hv in
theorem exists_eigenphase_of_prime_iterate (hk : k ≤ p + 2)
    (hj : j ≤ k) (hfix : ∀ e < j, ∀ R, IsOrbitPolynomial V e R → ∀ x, R (T x) = R x)
    (hQ : IsOrbitPolynomial V j Q) {c : UnitAddCircle} (hne : c ≠ 0)
    (h0 : p • c = 0) (h : ∀ x, Q (T x) - Q x = c)
    (hP : IsOrbitPolynomial V k P)
    {t : UnitAddCircle} (ht0 : t ≠ 0) (hP' : ∀ x, P (T^[p] x) = P x + t) :
    ∃ b R, p • b = t ∧ IsOrbitPolynomial V k R ∧ ∀ x, R (T x) = R x + b := by
  by_cases hjp : j ≤ p
  · obtain ⟨q, hl, he, hq⟩ := exists_classical_coordinate hQ ht hd hjp hne h0 h
    obtain ⟨b, hb⟩ := exists_phase_root hp.out.pos t
    have hu (x) : P (T^[p] x) = P x + p • b := by rw [hb, hP']
    exact ⟨b, _, hb, isOrbitPolynomial_iterate_sub hc hT hv hfix hj hP hu hl hq,
      iterate_sub_vadd hu he⟩
  have hp2 := hp.out.two_le
  by_cases hkj : k + 1 - p < j
  · let g := fun x => P (T x) - P x
    have hg : IsOrbitPolynomial V (k - j) g := isOrbitPolynomial_sub_of_fixed hc hT hv hfix hP
    have hgT := hfix _ (by omega : k - j < j) g hg
    have hpP := hfix _ hkj _ (hP.prime_smul hp.out ht)
    have hpg : p • g z = 0 := by
      unfold g
      rw [smul_sub, hpP, sub_self]
    have hgz (i : ℕ) : g (T^[i] z) = g z := by
      induction i with
      | zero => rfl
      | succ i ih => rw [iterate_succ_apply', hgT, ih]
    have he (i : ℕ) : P (T^[i] z) = P z + i • g z := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [iterate_succ_apply', sub_eq_iff_eq_add'.1 (hgz i), ih, succ_nsmul, add_assoc]
    have hbad := he p
    rw [hP', hpg, add_zero, add_eq_left] at hbad
    exact (ht0 hbad).elim
  obtain rfl : p = 2 := by omega
  obtain rfl : j = 3 := by omega
  obtain rfl : k = 4 := by omega
  exact exists_binary_eigenphase hc hd hT hv ht hQ hne h0 h hP hfix hP'

include hc hd ht hsep in
theorem exists_eigenphase (hk : k ≤ p + 2) (r : ℕ) :
    ∀ T : X → X, Continuous T → (∀ (v : V) x, T (v +ᵥ x) = v +ᵥ T x) →
      (∀ x, T^[p ^ r] x = x) →
      ∃ (R : X → UnitAddCircle) (b : UnitAddCircle), IsOrbitPolynomial V k R ∧
        (∀ x, R (T x) = R x + b) ∧ ∀ n : ℕ, n • b = 0 → ∀ x, T^[n] x = x := by
  induction r with
  | zero =>
    intro T _ _ h
    have hT : T = id := funext fun x => by simpa using h x
    subst T
    exact ⟨_, 0, IsOrbitPolynomial.const V k 0, by simp, by simp⟩
  | succ r ih =>
    intro T hT hv hper
    by_cases h : ∀ x, T x = x
    · obtain rfl : T = id := funext h
      exact ⟨_, 0, IsOrbitPolynomial.const V k 0, by simp, by simp⟩
    obtain ⟨j, hj, hfix, Q, c, hQ, hne, h0, hQ'⟩ :=
      exists_minimum_degree_phase hc hd hT hv hsep hper h
    have hv' (v : V) : ∀ x, T^[p] (v +ᵥ x) = v +ᵥ T^[p] x :=
      (show Function.Commute T (v +ᵥ ·) from hv v).iterate_left p
    have hper' (x) : (T^[p])^[p ^ r] x = x := by
      rw [← iterate_mul, ← pow_succ', hper]
    obtain ⟨P, t, hP, hP', ht'⟩ := ih _ (hT.iterate p) hv' hper'
    by_cases he : t = 0
    · have hpT (x) : T^[p] x = x := ht' 1 (by simp [he]) x
      refine ⟨Q, c, hQ.mono hj, fun x => sub_eq_iff_eq_add'.1 (hQ' x), fun n hn x => ?_⟩
      obtain ⟨a, rfl⟩ := dvd_of_phase_zero hp.out hne (r := 1) (by simpa using h0) hn
      rw [iterate_mul]
      exact iterate_fixed (hpT x) a
    obtain ⟨b, R, hb, hR, hR'⟩ :=
      exists_eigenphase_of_prime_iterate hc hd ht hT hv hk hj hfix hQ hne h0 hQ' hP he hP'
    have hb0 : b ≠ 0 := fun h => he (by rw [← hb, h, smul_zero])
    have hpow : p ^ (r + 1) • b = 0 := by
      have e := iterate_phase hR' (p ^ (r + 1)) z
      rwa [hper, eq_comm, add_eq_left] at e
    refine ⟨R, b, hR, hR', fun n hn x => ?_⟩
    obtain ⟨a, rfl⟩ := dvd_of_phase_zero hp.out hb0 hpow hn
    rw [iterate_mul]
    exact ht' a (by rw [← hb, ← mul_smul, mul_comm, hn]) x

end B0182
