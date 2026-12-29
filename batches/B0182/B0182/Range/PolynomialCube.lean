module

public import B0182.Range.OrbitPolynomial
public import B0182.Nilspace.Abramov

@[expose] public section

namespace B0182

open Finset Function B0057 B0057.Statements B0058

variable {V X : Type} [AddCommGroup V] [TopologicalSpace X] [AddAction V X]
  {P Q : X → UnitAddCircle} {d j k p : ℕ}

def orbitCube (x : X) {n : ℕ} (a : Fin n → V) (w : Fin n → Fin 2) : X :=
  (∑ i, if w i = 1 then a i else 0) +ᵥ x

omit [TopologicalSpace X] in
theorem isDegreeLT_orbitCube {A : Type} [AddCommGroup A] {f : X → A}
    (h : ∀ x : X, IsNonclassicalPoly k fun v : V => f (v +ᵥ x))
    {n : ℕ} (a : Fin n → V) (x : X) :
    IsDegreeLT (Fin n) (k + 1) (fun w => f (orbitCube x a w)) := by
  refine isDegreeLT_iff.2 fun S hS => ?_
  have he := (h x).mixedDiff_eq_zero hS a 0
  simpa only [mobius, mixedDiff, orbitCube, sum_ite_indicatorVertex, zero_add] using he

theorem isOrbitPolynomial_of_isDegreeLT (hP : IsLocallyConstant P)
    (h : ∀ (a : Fin (k + 1) → V) x,
      IsDegreeLT (Fin (k + 1)) (k + 1) (fun w => P (orbitCube x a w))) :
    IsOrbitPolynomial V k P := by
  refine ⟨hP, fun x a y => ?_⟩
  have he := mobius_univ_eq_zero (h a (y +ᵥ x)) (by simp)
  simp only [mobius, Finset.powerset_univ, card_univ, Fintype.card_fin,
    orbitCube, sum_ite_indicatorVertex, ← add_vadd, add_comm _ y] at he
  exact he

theorem IsOrbitPolynomial.of_continuousPolynomialMaps {Q : C(X, UnitAddCircle)}
    (hl : IsLocallyConstant Q) (h : Q ∈ continuousPolynomialMaps V X k) :
    IsOrbitPolynomial V k Q := by
  refine ⟨hl, fun x a y => ?_⟩
  have he := h a (y +ᵥ x)
  simp only [← add_vadd, add_comm _ y] at he
  exact he

theorem IsOrbitPolynomial.mem (h : IsOrbitPolynomial V k P) :
    (⟨P, h.1.continuous⟩ : C(X, UnitAddCircle)) ∈ continuousPolynomialMaps V X k := by
  intro a x
  simpa only [B0057.Statements.cubeDiff, zero_add] using! h.2 x a 0

def monomialValue {n : ℕ} (S : Finset (Fin n)) (m : ℕ) (v : Fin n → Fin 2) : ℕ :=
  if ∀ i ∈ S, v i = 1 then m else 0

variable (hc : ∀ v : V, Continuous fun x : X => v +ᵥ x)
  {T : X → X} (hT : Continuous T) (hv : ∀ (v : V) x, T (v +ᵥ x) = v +ᵥ T x)
  (hfix : ∀ e < j, ∀ R, IsOrbitPolynomial V e R → ∀ x, R (T x) = R x)

include hc hT hv hfix in
theorem isDegreeLT_iterate_monomials {n : ℕ} (a : Fin n → V) (x : X)
    (b : Finset (Fin n) → ℕ) (hb : ∀ S, j < S.card → b S = 0)
    (s : Finset (Finset (Fin n))) :
    ∀ {d : ℕ} {R}, IsOrbitPolynomial V d R →
      IsDegreeLT (Fin n) (d + 1)
        (fun v => R (T^[∑ S ∈ s, monomialValue S (b S) v] (orbitCube x a v))) := by
  induction s using Finset.induction_on with
  | empty =>
    intro d R hR
    simpa using isDegreeLT_orbitCube hR.2 a x
  | @insert S s hs ih =>
    intro d R hR
    let y := fun v => T^[∑ U ∈ s, monomialValue U (b U) v] (orbitCube x a v)
    have h₀ : IsDegreeLT (Fin n) (d + 1) (fun v => R (y v)) := ih hR
    have hfix' : ∀ e < j, ∀ Q, IsOrbitPolynomial V e Q → ∀ z, Q (T^[b S] z) = Q z := by
      intro e he Q hQ z
      exact (show Semiconj Q T id from hfix e he Q hQ).iterate_right (b S) z |>.trans
        (congrFun (iterate_id _) _)
    simp only [sum_insert hs, iterate_add_apply]
    by_cases hsj : j < S.card
    · simpa only [hb S hsj, monomialValue, ite_self, iterate_zero_apply] using! h₀
    by_cases hd : d < j
    · convert h₀ using 1
      funext v
      unfold monomialValue
      split_ifs
      · exact hfix' _ hd _ hR _
      · rfl
    have hv' : ∀ (v : V) z, T^[b S] (v +ᵥ z) = v +ᵥ T^[b S] z :=
      fun v => (show Function.Commute T (v +ᵥ ·) from hv v).iterate_left (b S)
    have h₁ := ih (isOrbitPolynomial_sub_of_fixed hc (hT.iterate (b S)) hv' hfix' hR)
    have h₂ := (IsDegreeLT.monomial_mul S h₁).mono (by omega : S.card + (d - j + 1) ≤ d + 1)
    convert h₂.add h₀ using 1
    funext v
    unfold monomialValue
    split_ifs <;> simp [y, monomialValue]

end B0182
