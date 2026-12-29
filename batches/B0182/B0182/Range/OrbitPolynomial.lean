module

public import B0182.Range.PrimeDegree
public import Mathlib.Topology.LocallyConstant.Basic

@[expose] public section

namespace B0182

open Function B0057 B0057.Statements

variable {V X : Type} [AddCommGroup V] [TopologicalSpace X] [AddAction V X]
  {P Q : X → UnitAddCircle} {d j k p : ℕ}

def IsOrbitPolynomial (V : Type) [AddCommGroup V] [AddAction V X] (k : ℕ)
    (P : X → UnitAddCircle) : Prop :=
  IsLocallyConstant P ∧ ∀ x : X, IsNonclassicalPoly k fun v : V => P (v +ᵥ x)

theorem IsOrbitPolynomial.const (V : Type) [AddCommGroup V] [AddAction V X] (k : ℕ)
    (a : UnitAddCircle) : IsOrbitPolynomial V k (fun _ : X => a) :=
  ⟨IsLocallyConstant.const _, fun _ => isNonclassicalPoly_const _ _⟩

theorem IsOrbitPolynomial.sub (h : IsOrbitPolynomial V k P) (h' : IsOrbitPolynomial V k Q) :
    IsOrbitPolynomial V k (fun x => P x - Q x) :=
  ⟨h.1.comp₂ h'.1 (· - ·), fun x => (h.2 x).sub (h'.2 x)⟩

theorem IsOrbitPolynomial.add (h : IsOrbitPolynomial V k P) (h' : IsOrbitPolynomial V k Q) :
    IsOrbitPolynomial V k (fun x => P x + Q x) :=
  ⟨h.1.comp₂ h'.1 (· + ·), fun x => (h.2 x).add (h'.2 x)⟩

theorem IsOrbitPolynomial.nsmul (h : IsOrbitPolynomial V k P) (a : ℕ) :
    IsOrbitPolynomial V k (fun x => a • P x) :=
  ⟨h.1.comp (a • ·), fun x => (h.2 x).comp_hom (nsmulAddMonoidHom a)⟩

theorem IsOrbitPolynomial.mono (h : IsOrbitPolynomial V j P) (hle : j ≤ k) :
    IsOrbitPolynomial V k P := ⟨h.1, fun x => (h.2 x).mono hle⟩

theorem IsOrbitPolynomial.prime_smul (h : IsOrbitPolynomial V k P) (hp : p.Prime)
    (ht : ∀ v : V, p • v = 0) : IsOrbitPolynomial V (k + 1 - p) (fun x => p • P x) :=
  ⟨h.1.comp (p • ·), fun x => isNonclassicalPoly_prime_smul hp ht (h.2 x)⟩

theorem IsOrbitPolynomial.eq_of_zero (h : IsOrbitPolynomial V 0 P)
    {z : X} (hd : DenseRange (fun v : V => v +ᵥ z)) (x : X) : P x = P z := by
  refine congrFun (hd.equalizer h.1.continuous (continuous_const (y := P z)) ?_) x
  funext v
  exact (eq_of_isNonclassicalPoly_zero (h.2 z) v 0).trans (congrArg P (zero_vadd V z))

variable (hc : ∀ v : V, Continuous fun x : X => v +ᵥ x)

include hc in
theorem IsOrbitPolynomial.difference (h : IsOrbitPolynomial V (k + 1) P) (v : V) :
    IsOrbitPolynomial V k (fun x => P (v +ᵥ x) - P x) := by
  refine ⟨(h.1.comp_continuous (hc v)).comp₂ h.1 (· - ·), fun x => ?_⟩
  convert (isNonclassicalPoly_succ_iff _).1 (h.2 x) v using 1
  funext a
  change P (v +ᵥ a +ᵥ x) - _ = P ((a + v) +ᵥ x) - _
  rw [← add_vadd, add_comm]

theorem isOrbitPolynomial_succ (hP : IsLocallyConstant P)
    (h : ∀ v : V, IsOrbitPolynomial V k (fun x => P (v +ᵥ x) - P x)) :
    IsOrbitPolynomial V (k + 1) P := by
  refine ⟨hP, fun x => (isNonclassicalPoly_succ_iff _).2 fun v => ?_⟩
  convert (h v).2 x using 1
  funext a
  change P ((a + v) +ᵥ x) - _ = P (v +ᵥ a +ᵥ x) - _
  rw [← add_vadd, add_comm]

variable {T : X → X} (hT : Continuous T) (hv : ∀ (v : V) x, T (v +ᵥ x) = v +ᵥ T x)

include hT hv in
theorem IsOrbitPolynomial.comp (h : IsOrbitPolynomial V k P) :
    IsOrbitPolynomial V k (fun x => P (T x)) := by
  refine ⟨h.1.comp_continuous hT, fun x => ?_⟩
  simp_rw [hv]
  exact h.2 _

include hc hT hv in
theorem isOrbitPolynomial_sub_of_fixed
    (hfix : ∀ e < j, ∀ R, IsOrbitPolynomial V e R → ∀ x, R (T x) = R x)
    (hP : IsOrbitPolynomial V k P) :
    IsOrbitPolynomial V (k - j) (fun x => P (T x) - P x) := by
  induction k generalizing P with
  | zero =>
    simpa using (IsOrbitPolynomial.comp hT hv hP).sub hP
  | succ k ih =>
    have hsub := (IsOrbitPolynomial.comp hT hv hP).sub hP
    by_cases hk : k < j
    · rw [Nat.sub_eq_zero_of_le hk]
      refine ⟨hsub.1, fun x => ?_⟩
      have e : (fun v : V => P (T (v +ᵥ x)) - P (v +ᵥ x)) = fun _ => P (T x) - P x := by
        funext v
        have h := hfix k hk _ (IsOrbitPolynomial.difference hc hP v) x
        rw [hv]
        exact sub_eq_zero.mp (Eq.trans (by abel) (sub_eq_zero.mpr h))
      rw [e]
      exact isNonclassicalPoly_const _ _
    · rw [show k + 1 - j = k - j + 1 by omega]
      refine isOrbitPolynomial_succ hsub.1 fun v => ?_
      convert ih (IsOrbitPolynomial.difference hc hP v) using 1
      funext x
      rw [hv]
      abel

end B0182
