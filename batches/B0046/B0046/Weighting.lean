module

public import B0046.Statements.Main
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace B0046

variable {n : ℕ}

abbrev Weighting (n : ℕ) := (U : Finset (Fin n)) → Partial U → ℤ

def Compatible (k : ℕ) (r : Weighting n) : Prop :=
  ∀ (U W : Finset (Fin n)) (h : U ⊆ W), W.card ≤ k → marginal h (r W) = r U

def Supported (S : Family n) (r : Weighting n) : Prop :=
  ∀ U t, r U t ≠ 0 → S U t

theorem restrict_inter_iff {U W X : Finset (Fin n)} (h : U ⊆ W) (hU : U ⊆ X) (hX : U ∩ W ⊆ X)
    (f : Partial X) (u : Partial U) :
    restrict hX f = restrict (Finset.inter_subset_left : U ∩ W ⊆ U) u ↔ restrict hU f = u := by
  constructor
  · intro e
    funext x
    exact congrFun e ⟨x.1, Finset.mem_inter.2 ⟨x.2, h x.2⟩⟩
  · intro e
    subst e
    rfl

theorem marginal_eq {U W : Finset (Fin n)} (h : U ⊆ W) (f : Partial W → ℤ) (u : Partial U) :
    marginal h f u = ∑ w, f w * (if restrict h w = u then 1 else 0) := by
  simp only [marginal, mul_ite, mul_one, mul_zero]

theorem marginal_self {U : Finset (Fin n)} (h : U ⊆ U) (f : Partial U → ℤ) : marginal h f = f :=
  funext fun u => Fintype.sum_ite_eq' u f

theorem marginal_add {U W : Finset (Fin n)} (h : U ⊆ W) (f g : Partial W → ℤ) :
    marginal h (f + g) = marginal h f + marginal h g := by
  funext u
  simp only [marginal_eq, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem marginal_sub {U W : Finset (Fin n)} (h : U ⊆ W) (f g : Partial W → ℤ) :
    marginal h (f - g) = marginal h f - marginal h g := by
  funext u
  simp only [marginal_eq, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem marginal_const_mul {U W : Finset (Fin n)} (h : U ⊆ W) (c : ℤ) (f : Partial W → ℤ) :
    marginal h (fun w => c * f w) = fun u => c * marginal h f u := by
  funext u
  simp only [marginal_eq, Finset.mul_sum, mul_assoc]

theorem marginal_of_inter {U W : Finset (Fin n)} (h : U ⊆ W) (f : Partial U → ℤ)
    (g : Partial W → ℤ)
    (he : marginal (Finset.inter_subset_left : U ∩ W ⊆ U) f =
      marginal (Finset.inter_subset_right : U ∩ W ⊆ W) g) : marginal h g = f := by
  funext u
  have hu := congrFun he (restrict Finset.inter_subset_left u)
  have hl : marginal (Finset.inter_subset_left : U ∩ W ⊆ U) f
      (restrict Finset.inter_subset_left u) = f u := by
    calc marginal (Finset.inter_subset_left : U ∩ W ⊆ U) f (restrict Finset.inter_subset_left u)
        = ∑ v : Partial U, (if v = u then f v else 0) :=
          Finset.sum_congr rfl fun v _ => if_congr (restrict_inter_iff h subset_rfl _ v u) rfl rfl
      _ = f u := by simp
  have hr : marginal (Finset.inter_subset_right : U ∩ W ⊆ W) g
      (restrict Finset.inter_subset_left u) = marginal h g u :=
    Finset.sum_congr rfl fun w _ => if_congr (restrict_inter_iff h h _ w u) rfl rfl
  rw [← hr, ← hu, hl]

theorem compatible_of_inter {k : ℕ} {r : Weighting n}
    (h : ∀ U W : Finset (Fin n), U.card ≤ k → W.card ≤ k →
      marginal (Finset.inter_subset_left : U ∩ W ⊆ U) (r U) =
        marginal (Finset.inter_subset_right : U ∩ W ⊆ W) (r W)) : Compatible k r := by
  intro U W hUW hW
  exact marginal_of_inter hUW (r U) (r W) (h U W ((Finset.card_le_card hUW).trans hW) hW)

theorem inter_of_compatible {k : ℕ} {r : Weighting n} (h : Compatible k r) :
    ∀ U W : Finset (Fin n), U.card ≤ k → W.card ≤ k →
      marginal (Finset.inter_subset_left : U ∩ W ⊆ U) (r U) =
        marginal (Finset.inter_subset_right : U ∩ W ⊆ W) (r W) := by
  intro U W hU hW
  rw [h (U ∩ W) U Finset.inter_subset_left hU, h (U ∩ W) W Finset.inter_subset_right hW]

theorem integerExtendable_iff {k : ℕ} {S : Family n} {C : Finset (Fin n)} {s : Partial C} :
    IntegerExtendable k S C s ↔ ∃ r : Weighting n, Supported S r ∧
      (∀ t, r C t = if t = s then 1 else 0) ∧ Compatible k r := by
  constructor
  · rintro ⟨r, hs, hp, hc⟩
    exact ⟨r, hs, hp, compatible_of_inter hc⟩
  · rintro ⟨r, hs, hp, hc⟩
    exact ⟨r, hs, hp, inter_of_compatible hc⟩

theorem Compatible.add {k : ℕ} {r r' : Weighting n} (h : Compatible k r) (h' : Compatible k r') :
    Compatible k (fun U => r U + r' U) := by
  intro U W hUW hW
  rw [marginal_add, h U W hUW hW, h' U W hUW hW]

theorem Compatible.sub {k : ℕ} {r r' : Weighting n} (h : Compatible k r) (h' : Compatible k r') :
    Compatible k (fun U => r U - r' U) := by
  intro U W hUW hW
  rw [marginal_sub, h U W hUW hW, h' U W hUW hW]

theorem Compatible.const_mul {k : ℕ} {r : Weighting n} (h : Compatible k r) (c : ℤ) :
    Compatible k (fun U s => c * r U s) := by
  intro U W hUW hW
  rw [marginal_const_mul, h U W hUW hW]

theorem marginal_pin {U W : Finset (Fin n)} (h : U ⊆ W) {f : Partial W → ℤ} {s : Partial W}
    (hp : ∀ t, f t = if t = s then 1 else 0) : marginal h f (restrict h s) = 1 := by
  unfold marginal
  rw [Finset.sum_eq_single s]
  · simp [hp]
  · intro w _ hw
    simp [hp, hw]
  · simp

theorem mem_of_integerExtendable {k : ℕ} {S : Family n} {U W : Finset (Fin n)} (h : U ⊆ W)
    (hW : W.card ≤ k) {s : Partial W} (he : IntegerExtendable k S W s) :
    S U (restrict h s) := by
  obtain ⟨r, hs, hp, hc⟩ := integerExtendable_iff.1 he
  apply hs
  rw [← hc U W h hW, marginal_pin h hp]
  exact one_ne_zero

theorem exists_extension_of_integerExtendable {k : ℕ} {S : Family n} {U W : Finset (Fin n)}
    (h : U ⊆ W) (hW : W.card ≤ k) {s : Partial U} (he : IntegerExtendable k S U s) :
    ∃ w : Partial W, S W w ∧ restrict h w = s := by
  obtain ⟨r, hs, hp, hc⟩ := integerExtendable_iff.1 he
  have h1 : marginal h (r W) s = 1 := by rw [hc U W h hW, hp]; simp
  unfold marginal at h1
  obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1.symm ▸ one_ne_zero)
  split_ifs at hw with e
  · exact ⟨w, hs W w hw, e⟩
  · exact absurd rfl hw

end B0046
