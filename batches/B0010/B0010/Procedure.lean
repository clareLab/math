module

public import B0010.Statements.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0010

open B0010.Statements

variable {n : ℕ}

theorem closure_sub (k : ℕ) (S : Family n) : Subfamily (consistencyClosure k S) S := by
  rintro U s ⟨T, hT, -, hs⟩
  exact hT U s hs

theorem closure_greatest {k : ℕ} {S T : Family n} (hT : Subfamily T S) (hc : Consistent k T) :
    Subfamily T (consistencyClosure k S) :=
  fun _ _ hs => ⟨T, hT, hc, hs⟩

theorem closure_consistent (k : ℕ) (S : Family n) :
    Consistent k (consistencyClosure k S) := by
  refine ⟨?_, ?_⟩
  · rintro U W h s ⟨T, hT, ⟨hd, hf⟩, hs⟩
    exact ⟨T, hT, ⟨hd, hf⟩, hd U W h s hs⟩
  · rintro U s ⟨T, hT, ⟨hd, hf⟩, hs⟩ hU x
    obtain ⟨s', hs', hr⟩ := hf U s hs hU x
    exact ⟨s', ⟨T, hT, ⟨hd, hf⟩, hs'⟩, hr⟩

theorem rounds_zero (F : CNF n) (k : ℕ) :
    rounds F k 0 = consistencyClosure k (localHom F k) := rfl

theorem rounds_succ (F : CNF n) (k r : ℕ) :
    rounds F k (r + 1) = consistencyClosure k (integerFilter k (rounds F k r)) := rfl

theorem rounds_consistent (F : CNF n) (k r : ℕ) : Consistent k (rounds F k r) := by
  cases r with
  | zero =>
    rw [rounds_zero]
    exact closure_consistent k _
  | succ r =>
    rw [rounds_succ]
    exact closure_consistent k _

theorem rounds_antitone (F : CNF n) (k r : ℕ) : Subfamily (rounds F k (r + 1)) (rounds F k r) := by
  intro U s hs
  rw [rounds_succ] at hs
  obtain ⟨h1, -⟩ := closure_sub k _ U s hs
  exact h1

theorem rounds_anti (F : CNF n) (k : ℕ) {r r' : ℕ} (h : r ≤ r') :
    Subfamily (rounds F k r') (rounds F k r) := by
  induction h with
  | refl => exact fun U s hs => hs
  | step _ ih => exact fun U s hs => ih U s (rounds_antitone F k _ U s hs)

theorem rounds_sub_localHom (F : CNF n) (k r : ℕ) : Subfamily (rounds F k r) (localHom F k) := by
  intro U s hs
  have h0 := rounds_anti F k (Nat.zero_le r) U s hs
  rw [rounds_zero] at h0
  exact closure_sub k _ U s h0

theorem integerExtendable_mono {k : ℕ} {S S' : Family n} (h : Subfamily S S') {C : Finset (Fin n)}
    {s : Partial C} (hs : IntegerExtendable k S C s) : IntegerExtendable k S' C s := by
  obtain ⟨r, hsupp, hpin, hcomp⟩ := hs
  exact ⟨r, fun U t ht => h U t (hsupp U t ht), hpin, hcomp⟩

theorem sub_rounds_zero {F : CNF n} {k : ℕ} {T : Family n} (hT : Subfamily T (localHom F k))
    (hc : Consistent k T) : Subfamily T (rounds F k 0) := by
  rw [rounds_zero]
  exact closure_greatest hT hc

theorem sub_rounds_succ {F : CNF n} {k r : ℕ} {T : Family n} (hT : Subfamily T (rounds F k r))
    (hc : Consistent k T) (he : ∀ U s, T U s → IntegerExtendable k (rounds F k r) U s) :
    Subfamily T (rounds F k (r + 1)) := by
  rw [rounds_succ]
  exact closure_greatest (fun U s hs => ⟨hT U s hs, he U s hs⟩) hc

theorem sub_rounds {F : CNF n} {k : ℕ} {T : Family n} (hT : Subfamily T (localHom F k))
    (hc : Consistent k T) (he : ∀ U s, T U s → IntegerExtendable k T U s) :
    ∀ r, Subfamily T (rounds F k r) := by
  intro r
  induction r with
  | zero => exact sub_rounds_zero hT hc
  | succ r ih =>
    exact sub_rounds_succ ih hc fun U s hs => integerExtendable_mono ih (he U s hs)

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

theorem marginal_marginal {U V W : Finset (Fin n)} (h : U ⊆ V) (h' : V ⊆ W)
    (f : Partial W → ℤ) : marginal h (marginal h' f) = marginal (h.trans h') f := by
  funext u
  rw [marginal_eq h, sum_marginal_mul, marginal_eq (h.trans h')]
  rfl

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

def pinned (r : System n) (P : Finset (Fin n)) (α : Partial P) (U : Finset (Fin n)) :
    Partial (P ∪ U) → ℤ :=
  fun ρ => if restrict Finset.subset_union_left ρ = α then r (P ∪ U) ρ else 0

def condition (r : System n) (P : Finset (Fin n)) (α : Partial P) : System n :=
  fun U => marginal Finset.subset_union_right (pinned r P α U)

theorem marginal_ite {P V W : Finset (Fin n)} (h : V ⊆ W) (hP : P ⊆ V) (α : Partial P)
    (f : Partial W → ℤ) :
    marginal h (fun w => if restrict (hP.trans h) w = α then f w else 0) =
      fun v => if restrict hP v = α then marginal h f v else 0 := by
  funext v
  unfold marginal
  by_cases hv : restrict hP v = α
  · rw [ite_eq_left hv]
    refine Finset.sum_congr rfl fun w _ => ?_
    dsimp only
    by_cases hw : restrict h w = v
    · have hw' : restrict (hP.trans h) w = α := (congrArg (restrict hP) hw).trans hv
      rw [ite_eq_left hw, ite_eq_left hw, ite_eq_left hw']
    · rw [ite_eq_right hw, ite_eq_right hw]
  · rw [ite_eq_right hv]
    refine Finset.sum_eq_zero fun w _ => ?_
    dsimp only
    by_cases hw : restrict h w = v
    · have hw' : ¬ restrict (hP.trans h) w = α :=
        fun e => hv ((congrArg (restrict hP) hw).symm.trans e)
      rw [ite_eq_left hw, ite_eq_right hw']
    · rw [ite_eq_right hw]

theorem condition_compatible {k : ℕ} {r : System n} (hr : Compatible k r)
    {P : Finset (Fin n)} (α : Partial P) {w : ℕ} (hw : P.card + w ≤ k) :
    Compatible w (condition r P α) := by
  intro U W h hW
  have hPW : (P ∪ W).card ≤ k := (Finset.card_union_le P W).trans (by omega)
  have hPU : P ∪ U ⊆ P ∪ W := Finset.union_subset_union (Finset.Subset.refl P) h
  have hpin : marginal hPU (pinned r P α W) = pinned r P α U := by
    have e := marginal_ite hPU (Finset.subset_union_left : P ⊆ P ∪ U) α (r (P ∪ W))
    rw [hr (P ∪ U) (P ∪ W) hPU hPW] at e
    exact e
  show marginal h (marginal Finset.subset_union_right (pinned r P α W)) =
    marginal Finset.subset_union_right (pinned r P α U)
  rw [marginal_marginal, ← hpin, marginal_marginal]

theorem condition_normalized {k : ℕ} {r : System n} (hr : Compatible k r)
    {P : Finset (Fin n)} {α : Partial P} (hP : P.card ≤ k) (hα : r P α = 1) :
    Normalized (condition r P α) := by
  have hPe : (P ∪ ∅).card ≤ k := by
    rw [Finset.union_empty]
    exact hP
  have e := congrFun (hr P (P ∪ ∅) Finset.subset_union_left hPe) α
  rw [hα] at e
  show ∑ s : Partial ∅, marginal Finset.subset_union_right (pinned r P α ∅) s = 1
  rw [sum_marginal]
  exact e

theorem condition_supported {S : Family n} {r : System n} (hs : Supported S r)
    {P : Finset (Fin n)} {α : Partial P} (U : Finset (Fin n)) (s : Partial U)
    (h : condition r P α U s ≠ 0) :
    ∃ ρ : Partial (P ∪ U), restrict Finset.subset_union_left ρ = α ∧
      restrict Finset.subset_union_right ρ = s ∧ S (P ∪ U) ρ := by
  have h' : ∑ ρ : Partial (P ∪ U),
      (if restrict Finset.subset_union_right ρ = s then pinned r P α U ρ else 0) ≠ 0 := h
  obtain ⟨ρ, -, hρ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'
  by_cases h1 : restrict Finset.subset_union_right ρ = s
  · rw [ite_eq_left h1] at hρ
    by_cases h2 : restrict Finset.subset_union_left ρ = α
    · refine ⟨ρ, h2, h1, hs _ _ ?_⟩
      unfold pinned at hρ
      rwa [ite_eq_left h2] at hρ
    · unfold pinned at hρ
      rw [ite_eq_right h2] at hρ
      exact absurd rfl hρ
  · rw [ite_eq_right h1] at hρ
    exact absurd rfl hρ

end B0010
