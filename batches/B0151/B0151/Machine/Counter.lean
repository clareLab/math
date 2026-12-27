module

public import Mathlib.Computability.StateTransition
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Logic.Relation

@[expose] public section

namespace B0151

open StateTransition

structure CounterCommand (K : ℕ) where
  source : ℕ
  zeroTest : Finset (Fin K)
  decrement : Finset (Fin K)
  increment : Finset (Fin K)
  target : ℕ

abbrev CounterConfig (K : ℕ) := ℕ × (Fin K → ℕ)

namespace CounterCommand

variable {K : ℕ} (θ : CounterCommand K)

def Applies (c : CounterConfig K) : Prop :=
  c.1 = θ.source ∧ (∀ n ∈ θ.zeroTest, c.2 n = 0) ∧ ∀ n ∈ θ.decrement, 1 ≤ c.2 n

instance (c : CounterConfig K) : Decidable (θ.Applies c) := by
  unfold Applies
  infer_instance

def apply (c : CounterConfig K) : CounterConfig K :=
  (θ.target, fun n => c.2 n - (if n ∈ θ.decrement then 1 else 0) +
    (if n ∈ θ.increment then 1 else 0))

def unapply (c : CounterConfig K) : CounterConfig K :=
  (θ.source, fun n => c.2 n - (if n ∈ θ.increment then 1 else 0) +
    (if n ∈ θ.decrement then 1 else 0))

theorem unapply_apply {c : CounterConfig K} (h : θ.Applies c) : θ.unapply (θ.apply c) = c := by
  obtain ⟨h1, -, h3⟩ := h
  refine Prod.ext h1.symm (funext fun n => ?_)
  simp only [unapply, apply]
  by_cases hd : n ∈ θ.decrement
  · have := h3 n hd
    by_cases hi : n ∈ θ.increment <;> simp only [hd, hi, ite_true, ite_false] <;> omega
  · by_cases hi : n ∈ θ.increment <;> simp only [hd, hi, ite_true, ite_false] <;> omega

end CounterCommand

variable {K : ℕ}

def CounterStep (M : List (CounterCommand K)) (c c' : CounterConfig K) : Prop :=
  ∃ θ ∈ M, θ.Applies c ∧ c' = θ.apply c

def counterStep (M : List (CounterCommand K)) (c : CounterConfig K) : Option (CounterConfig K) :=
  (M.find? fun θ => decide (θ.Applies c)).map fun θ => θ.apply c

def IsDeterministic (M : List (CounterCommand K)) : Prop :=
  ∀ θ ∈ M, ∀ θ' ∈ M, ∀ c, θ.Applies c → θ'.Applies c → θ.apply c = θ'.apply c

def IsAccepted (M : List (CounterCommand K)) (c : CounterConfig K) : Prop :=
  ∃ δ, Relation.EqvGen (CounterStep M) c (0, δ)

variable {M : List (CounterCommand K)}

theorem counterStep_step {c c' : CounterConfig K} (h : c' ∈ counterStep M c) :
    CounterStep M c c' := by
  obtain ⟨θ, hθ, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_def.mp h)
  exact ⟨θ, List.mem_of_find?_eq_some hθ, by simpa using List.find?_some hθ, rfl⟩

theorem step_counterStep (hd : IsDeterministic M) {c c' : CounterConfig K}
    (h : CounterStep M c c') : c' ∈ counterStep M c := by
  obtain ⟨θ, hθ, ha, rfl⟩ := h
  have hs : (M.find? fun θ => decide (θ.Applies c)).isSome := by
    rw [List.find?_isSome]
    exact ⟨θ, hθ, decide_eq_true ha⟩
  obtain ⟨θ', hθ'⟩ := Option.isSome_iff_exists.mp hs
  have h1 := List.mem_of_find?_eq_some hθ'
  have h2 : θ'.Applies c := by simpa using List.find?_some hθ'
  simp only [counterStep, hθ', Option.map_some, Option.mem_def, Option.some.injEq]
  exact (hd θ hθ θ' h1 c ha h2).symm

theorem counterStep_eq_none {c : CounterConfig K} (h : ∀ θ ∈ M, ¬ θ.Applies c) :
    counterStep M c = none := by
  simp only [counterStep, Option.map_eq_none_iff, List.find?_eq_none]
  exact fun θ hθ => by simpa using h θ hθ

theorem eq_of_reaches_of_eq_none {c d : CounterConfig K} (hc : counterStep M c = none)
    (h : Reaches (counterStep M) c d) : d = c := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨e, he, -⟩
  · rfl
  · rw [hc] at he
    exact absurd he (Option.not_mem_none e)

theorem eqvGen_of_reaches {c d : CounterConfig K} (h : Reaches (counterStep M) c d) :
    Relation.EqvGen (CounterStep M) c d := by
  induction h with
  | refl => exact Relation.EqvGen.refl _
  | tail _ hst ih => exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _
      (counterStep_step hst))

theorem eqvGen_iff_meet (hd : IsDeterministic M) {c c' : CounterConfig K} :
    Relation.EqvGen (CounterStep M) c c' ↔
      ∃ d, Reaches (counterStep M) c d ∧ Reaches (counterStep M) c' d := by
  constructor
  · intro h
    induction h with
    | rel c c' h =>
      exact ⟨c', Relation.ReflTransGen.single (step_counterStep hd h),
        Relation.ReflTransGen.refl⟩
    | refl c => exact ⟨c, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
    | symm c c' _ ih =>
      obtain ⟨d, h1, h2⟩ := ih
      exact ⟨d, h2, h1⟩
    | trans c c' c'' _ _ ih1 ih2 =>
      obtain ⟨d, h1, h2⟩ := ih1
      obtain ⟨d', h3, h4⟩ := ih2
      rcases reaches_total h2 h3 with h5 | h5
      · exact ⟨d', h1.trans h5, h4⟩
      · exact ⟨d, h1, h4.trans h5⟩
  · rintro ⟨d, h1, h2⟩
    exact Relation.EqvGen.trans _ _ _ (eqvGen_of_reaches h1)
      (Relation.EqvGen.symm _ _ (eqvGen_of_reaches h2))

theorem isAccepted_of_reaches {c : CounterConfig K} {δ : Fin K → ℕ}
    (h : Reaches (counterStep M) c (0, δ)) : IsAccepted M c :=
  ⟨δ, eqvGen_of_reaches h⟩

theorem counterStep_zero (h0 : ∀ θ ∈ M, θ.source ≠ 0) (δ : Fin K → ℕ) :
    counterStep M (0, δ) = none :=
  counterStep_eq_none fun θ hθ ha => h0 θ hθ ha.1.symm

theorem not_isAccepted (hd : IsDeterministic M) (h0 : ∀ θ ∈ M, θ.source ≠ 0)
    {c : CounterConfig K} (hc : ∀ d, Reaches (counterStep M) c d → d.1 ≠ 0) :
    ¬ IsAccepted M c := by
  rintro ⟨δ, h⟩
  obtain ⟨d, h1, h2⟩ := (eqvGen_iff_meet hd).mp h
  have := eq_of_reaches_of_eq_none (counterStep_zero h0 δ) h2
  subst this
  exact hc _ h1 rfl

section Finite

variable {Z : Fin K} (hZ : ∀ θ ∈ M, Z ∈ θ.increment ∧ Z ∉ θ.decrement)

include hZ

theorem step_clock {c c' : CounterConfig K} (h : c' ∈ counterStep M c) :
    c'.2 Z = c.2 Z + 1 := by
  obtain ⟨θ, hθ, -, rfl⟩ := counterStep_step h
  simp [CounterCommand.apply, (hZ θ hθ).1, (hZ θ hθ).2]

theorem clock_le_of_reaches {c d : CounterConfig K} (h : Reaches (counterStep M) c d) :
    c.2 Z ≤ d.2 Z ∧ (c.2 Z = d.2 Z → c = d) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨le_rfl, fun _ => rfl⟩
  | head hst _ ih =>
    have := step_clock hZ hst
    exact ⟨by omega, fun e => by omega⟩

theorem finite_reaches {h : CounterConfig K} :
    {c | Reaches (counterStep M) c h}.Finite := by
  have key : ∀ k : ℕ, {c | Reaches (counterStep M) c h ∧ h.2 Z ≤ c.2 Z + k}.Finite := by
    intro k
    induction k with
    | zero =>
      refine (Set.finite_singleton h).subset fun c hc => ?_
      obtain ⟨h1, h2⟩ := hc
      have := clock_le_of_reaches hZ h1
      exact (this.2 (by omega))
    | succ k ih =>
      refine ((Set.finite_singleton h).union ((M.finite_toSet).biUnion fun θ _ =>
        ih.image θ.unapply)).subset fun c hc => ?_
      obtain ⟨h1, h2⟩ := hc
      rcases Relation.ReflTransGen.cases_head h1 with rfl | ⟨e, he, h3⟩
      · exact Or.inl rfl
      · right
        obtain ⟨θ, hθ, ha, rfl⟩ := counterStep_step he
        have := step_clock hZ he
        refine Set.mem_biUnion hθ ⟨θ.apply c, ⟨h3, by omega⟩, θ.unapply_apply ha⟩
  refine (key (h.2 Z)).subset fun c hc => ⟨hc, by omega⟩

theorem finite_eqvGen_class (hd : IsDeterministic M) {c h : CounterConfig K}
    (hch : Reaches (counterStep M) c h) (hh : counterStep M h = none) :
    {c' | Relation.EqvGen (CounterStep M) c c'}.Finite := by
  refine (finite_reaches hZ (h := h)).subset fun c' hc' => ?_
  obtain ⟨d, h1, h2⟩ := (eqvGen_iff_meet hd).mp hc'
  rcases reaches_total hch h1 with h3 | h3
  · have := eq_of_reaches_of_eq_none hh h3
    subst this
    exact h2
  · exact h2.trans h3

end Finite

end B0151
