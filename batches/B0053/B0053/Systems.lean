module

public import B0053.Statements.Main
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0053

variable {n : ℕ}

abbrev System (n : ℕ) := (U : Finset (Fin n)) → Partial U → ℤ

def Compatible (w : ℕ) (r : System n) : Prop :=
  ∀ (U W : Finset (Fin n)) (h : U ⊆ W), W.card ≤ w → marginal h (r W) = r U

def Supported (S : Family n) (r : System n) : Prop :=
  ∀ U t, r U t ≠ 0 → S U t

def mass (r : System n) (U : Finset (Fin n)) : ℤ :=
  ∑ s : Partial U, r U s

def Normalized (r : System n) : Prop :=
  mass r ∅ = 1

theorem restrict_inter_left_iff {U W : Finset (Fin n)} (h : U ⊆ W) (a b : Partial U) :
    restrict (Finset.inter_subset_left : U ∩ W ⊆ U) a =
      restrict (Finset.inter_subset_left : U ∩ W ⊆ U) b ↔ a = b := by
  constructor
  · intro e
    funext x
    exact congrFun e ⟨x.1, Finset.mem_inter.2 ⟨x.2, h x.2⟩⟩
  · intro e
    subst e
    rfl

theorem restrict_inter_right_iff {U W : Finset (Fin n)} (h : U ⊆ W) (w : Partial W)
    (u : Partial U) :
    restrict (Finset.inter_subset_right : U ∩ W ⊆ W) w =
      restrict (Finset.inter_subset_left : U ∩ W ⊆ U) u ↔ restrict h w = u := by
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

theorem sum_marginal_mul {U W : Finset (Fin n)} (h : U ⊆ W) (f : Partial W → ℤ)
    (g : Partial U → ℤ) : ∑ t, marginal h f t * g t = ∑ s, f s * g (restrict h s) := by
  simp only [marginal, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [ite_mul]

theorem sum_marginal {U W : Finset (Fin n)} (h : U ⊆ W) (f : Partial W → ℤ) :
    ∑ t, marginal h f t = ∑ s, f s := by
  simpa using sum_marginal_mul h f fun _ => 1

theorem marginal_add {U W : Finset (Fin n)} (h : U ⊆ W) (f g : Partial W → ℤ) :
    marginal h (f + g) = marginal h f + marginal h g := by
  funext u
  simp only [marginal_eq, Pi.add_apply, add_mul, Finset.sum_add_distrib]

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
          Finset.sum_congr rfl fun v _ => if_congr (restrict_inter_left_iff h v u) rfl rfl
      _ = f u := by simp
  have hr : marginal (Finset.inter_subset_right : U ∩ W ⊆ W) g
      (restrict Finset.inter_subset_left u) = marginal h g u :=
    Finset.sum_congr rfl fun w _ => if_congr (restrict_inter_right_iff h w u) rfl rfl
  rw [← hr, ← hu, hl]

theorem compatible_of_inter {k : ℕ} {r : System n}
    (h : ∀ U W : Finset (Fin n), U.card ≤ k → W.card ≤ k →
      marginal (Finset.inter_subset_left : U ∩ W ⊆ U) (r U) =
        marginal (Finset.inter_subset_right : U ∩ W ⊆ W) (r W)) : Compatible k r := by
  intro U W hUW hW
  exact marginal_of_inter hUW (r U) (r W) (h U W ((Finset.card_le_card hUW).trans hW) hW)

theorem inter_of_compatible {k : ℕ} {r : System n} (h : Compatible k r) :
    ∀ U W : Finset (Fin n), U.card ≤ k → W.card ≤ k →
      marginal (Finset.inter_subset_left : U ∩ W ⊆ U) (r U) =
        marginal (Finset.inter_subset_right : U ∩ W ⊆ W) (r W) := by
  intro U W hU hW
  rw [h (U ∩ W) U Finset.inter_subset_left hU, h (U ∩ W) W Finset.inter_subset_right hW]

theorem integerExtendable_of_inclusions {k : ℕ} {S : Family n} {C : Finset (Fin n)}
    {s : Partial C} (r : System n) (hs : Supported S r)
    (hp : ∀ t, r C t = if t = s then 1 else 0) (hc : Compatible k r) :
    IntegerExtendable k S C s :=
  ⟨r, hs, hp, inter_of_compatible hc⟩

theorem exists_compatible_of_integerExtendable {k : ℕ} {S : Family n} {C : Finset (Fin n)}
    {s : Partial C} (he : IntegerExtendable k S C s) :
    ∃ r : System n, Supported S r ∧ (∀ t, r C t = if t = s then 1 else 0) ∧
      Compatible k r := by
  obtain ⟨r, hs, hp, hc⟩ := he
  exact ⟨r, hs, hp, compatible_of_inter hc⟩

theorem Compatible.add {w : ℕ} {r r' : System n} (h : Compatible w r) (h' : Compatible w r') :
    Compatible w (fun U => r U + r' U) := by
  intro U W hUW hW
  rw [marginal_add, h U W hUW hW, h' U W hUW hW]

theorem Compatible.const_mul {w : ℕ} {r : System n} (h : Compatible w r) (c : ℤ) :
    Compatible w (fun U s => c * r U s) := by
  intro U W hUW hW
  rw [marginal_const_mul, h U W hUW hW]

theorem Compatible.mono {w w' : ℕ} {r : System n} (h : Compatible w r) (hw : w' ≤ w) :
    Compatible w' r :=
  fun U W hUW hW => h U W hUW (hW.trans hw)

theorem mass_eq {w : ℕ} {r : System n} (hr : Compatible w r) {U W : Finset (Fin n)}
    (h : U ⊆ W) (hW : W.card ≤ w) : mass r U = mass r W := by
  unfold mass
  rw [← hr U W h hW, sum_marginal]

theorem mass_eq_one {w : ℕ} {r : System n} (hr : Compatible w r) (hm : Normalized r)
    {U : Finset (Fin n)} (hU : U.card ≤ w) : mass r U = 1 := by
  rw [← mass_eq hr (Finset.empty_subset U) hU]
  exact hm

theorem normalized_of_pin {w : ℕ} {r : System n} (hr : Compatible w r) {C : Finset (Fin n)}
    {s : Partial C} (hp : ∀ t, r C t = if t = s then 1 else 0) (hC : C.card ≤ w) :
    Normalized r := by
  unfold Normalized
  rw [mass_eq hr (Finset.empty_subset C) hC]
  unfold mass
  simp [hp]

def bitValue (R : Type*) [One R] [Zero R] (b : Bool) : R :=
  if b then 1 else 0

def valueAt {U : Finset (Fin n)} (s : Partial U) (x : Fin n) : Bool :=
  if hx : x ∈ U then s ⟨x, hx⟩ else false

theorem valueAt_mem {U : Finset (Fin n)} (s : Partial U) {x : Fin n} (hx : x ∈ U) :
    valueAt s x = s ⟨x, hx⟩ := by
  unfold valueAt
  rw [dite_eq_left hx]

theorem valueAt_restrict {U W : Finset (Fin n)} (h : U ⊆ W) (s : Partial W) {x : Fin n}
    (hx : x ∈ U) : valueAt (restrict h s) x = valueAt s x := by
  rw [valueAt_mem _ hx, valueAt_mem _ (h hx)]
  rfl

def moment (r : System n) (x : Fin n) : ℤ :=
  ∑ s : Partial {x}, r {x} s * bitValue ℤ (valueAt s x)

theorem moment_eq_sum {w : ℕ} {r : System n} (hr : Compatible w r) {W : Finset (Fin n)}
    (hW : W.card ≤ w) {x : Fin n} (hx : x ∈ W) :
    moment r x = ∑ s : Partial W, r W s * bitValue ℤ (valueAt s x) := by
  have hxW : ({x} : Finset (Fin n)) ⊆ W := Finset.singleton_subset_iff.2 hx
  unfold moment
  rw [← hr {x} W hxW hW, sum_marginal_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [valueAt_restrict hxW s (Finset.mem_singleton_self x)]

end B0053
