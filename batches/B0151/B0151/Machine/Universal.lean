module

public import B0151.Machine.Programs
public import B0151.Machine.Compile

@[expose] public section

namespace B0151

open StateTransition RegisterProgram

section Targets

variable {L : ℕ}

theorem compile_target (p : RegisterProgram) (e x k : ℕ) :
    ∀ θ ∈ compile L p e x k, θ.target ≤ max (max e x) (k + p.size) := by
  induction p generalizing e x k with
  | increment r =>
    intro θ hθ
    rw [compile, List.mem_singleton] at hθ
    subst hθ
    exact le_trans (le_max_right e x) (le_max_left _ _)
  | decrement r =>
    intro θ hθ
    simp only [compile, List.mem_cons, List.not_mem_nil, or_false] at hθ
    rcases hθ with rfl | rfl <;> exact le_trans (le_max_right e x) (le_max_left _ _)
  | seq p q ihp ihq =>
    intro θ hθ
    simp only [RegisterProgram.size]
    rcases List.mem_append.mp hθ with hθ | hθ
    · have := ihp e k (k + 1) θ hθ
      simp only [le_max_iff] at this ⊢
      omega
    · have := ihq k x (k + 1 + p.size) θ hθ
      simp only [le_max_iff] at this ⊢
      omega
  | whileNonzero r p ih =>
    intro θ hθ
    simp only [RegisterProgram.size]
    simp only [compile, List.mem_cons] at hθ
    rcases hθ with rfl | rfl | hθ
    · exact le_trans (le_max_right e x) (le_max_left _ _)
    · show k ≤ _
      simp only [le_max_iff]
      omega
    · have := ih k e (k + 1) θ hθ
      simp only [le_max_iff] at this ⊢
      omega

end Targets

section SearchMachine

variable (p : RegisterProgram)

def registerBound : ℕ := p.registers.sup id + 2

def searchMachine : List (CounterCommand (registerBound p + 1)) :=
  compile (registerBound p) p 1 2 3 ++
    [clockCommand (registerBound p) 2 ∅ {register (registerBound p) 1} ∅ (p.size + 3),
      clockCommand (registerBound p) (p.size + 3) {register (registerBound p) 1} ∅ ∅ 0,
      clockCommand (registerBound p) (p.size + 3) ∅ {register (registerBound p) 1}
        {register (registerBound p) 1} (p.size + 4)]

def inputConfig (L n : ℕ) : CounterConfig (L + 1) := (1, fun g => if (g : ℕ) = 0 then n else 0)

variable {p}

theorem lt_registerBound {r : ℕ} (hr : r ∈ p.registers) : r < registerBound p := by
  have := Finset.le_sup (f := id) hr
  simp only [id] at this
  unfold registerBound
  omega

theorem one_lt_registerBound : 1 < registerBound p := by
  unfold registerBound
  omega

theorem mem_searchMachine {θ : CounterCommand (registerBound p + 1)} :
    θ ∈ searchMachine p ↔ θ ∈ compile (registerBound p) p 1 2 3 ∨
      θ = clockCommand (registerBound p) 2 ∅ {register (registerBound p) 1} ∅ (p.size + 3) ∨
      θ = clockCommand (registerBound p) (p.size + 3) {register (registerBound p) 1} ∅ ∅ 0 ∨
      θ = clockCommand (registerBound p) (p.size + 3) ∅ {register (registerBound p) 1}
        {register (registerBound p) 1} (p.size + 4) := by
  simp only [searchMachine, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]

theorem searchMachine_source (θ : CounterCommand (registerBound p + 1))
    (hθ : θ ∈ searchMachine p) :
    θ.source = 1 ∨ (3 ≤ θ.source ∧ θ.source < 3 + p.size) ∨ θ.source = 2 ∨
      θ.source = p.size + 3 := by
  rcases mem_searchMachine.mp hθ with h | rfl | rfl | rfl
  · rcases compile_source p 1 2 3 θ h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

theorem searchMachine_source_ne_zero :
    ∀ θ ∈ searchMachine p, θ.source ≠ 0 := fun θ hθ => by
  rcases searchMachine_source θ hθ with h | h | h | h <;> omega

theorem searchMachine_bound :
    ∀ θ ∈ searchMachine p, θ.source ≤ p.size + 4 ∧ θ.target ≤ p.size + 4 := fun θ hθ => by
  refine ⟨by rcases searchMachine_source θ hθ with h | h | h | h <;> omega, ?_⟩
  rcases mem_searchMachine.mp hθ with h | rfl | rfl | rfl
  · have := compile_target p 1 2 3 θ h
    simp only [le_max_iff] at this
    omega
  · show p.size + 3 ≤ p.size + 4
    omega
  · show 0 ≤ p.size + 4
    omega
  · exact le_rfl

theorem searchMachine_isDeterministic : IsDeterministic (searchMachine p) := by
  refine isDeterministic_append (compile_isDeterministic p 1 2 3 (by omega)) ?_ ?_
  · intro θ hθ θ' hθ' c ha ha'
    have hs := ha.1.symm.trans ha'.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hθ hθ'
    rcases hθ with rfl | rfl | rfl <;> rcases hθ' with rfl | rfl | rfl <;>
      try first | rfl | (simp only [clockCommand] at hs; omega)
    · have h1 := ha.2.1 _ (Finset.mem_singleton_self _)
      have h2 := ha'.2.2 _ (Finset.mem_singleton_self _)
      omega
    · have h1 := ha'.2.1 _ (Finset.mem_singleton_self _)
      have h2 := ha.2.2 _ (Finset.mem_singleton_self _)
      omega
  · intro θ hθ θ' hθ' e
    have := compile_source p 1 2 3 θ hθ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hθ'
    rcases hθ' with rfl | rfl | rfl <;> simp only [clockCommand] at e <;> omega

theorem searchMachine_valid : IsValidMachine (searchMachine p) := by
  intro θ hθ
  rcases mem_searchMachine.mp hθ with h | rfl | rfl | rfl
  · exact compile_valid p 1 2 3 (fun r hr => lt_registerBound hr) θ h
  · exact ⟨Finset.disjoint_empty_left _, Finset.disjoint_empty_left _⟩
  · refine ⟨Finset.disjoint_empty_right _, ?_⟩
    simp only [clockCommand, Finset.disjoint_singleton_left, Finset.mem_insert,
      Finset.notMem_empty, or_false]
    exact register_ne_last one_lt_registerBound
  · exact ⟨Finset.disjoint_empty_left _, Finset.disjoint_empty_left _⟩

theorem searchMachine_clock :
    ∀ θ ∈ searchMachine p, Fin.last (registerBound p) ∈ θ.increment ∧
      Fin.last (registerBound p) ∉ θ.decrement := by
  intro θ hθ
  rcases mem_searchMachine.mp hθ with h | rfl | rfl | rfl
  · exact compile_clock p 1 2 3 (fun r hr => lt_registerBound hr) θ h
  · refine ⟨Finset.mem_insert_self _ _, ?_⟩
    simp only [clockCommand, Finset.mem_singleton]
    exact (register_ne_last one_lt_registerBound).symm
  · exact ⟨Finset.mem_insert_self _ _, Finset.notMem_empty _⟩
  · refine ⟨Finset.mem_insert_self _ _, ?_⟩
    simp only [clockCommand, Finset.mem_singleton]
    exact (register_ne_last one_lt_registerBound).symm

theorem agrees_inputConfig (n : ℕ) :
    Agrees (registerBound p) (Function.update 0 0 n) (inputConfig (registerBound p) n).2 := by
  intro g _
  simp only [inputConfig, Function.update_apply, Pi.zero_apply]

theorem searchMachine_fragment :
    FragmentCorrect (searchMachine p) 1 2 ({1} ∪ Set.Ico 3 (3 + p.size)) p :=
  compile_correct searchMachine_isDeterministic p 1 2 3 (fun _ hr => lt_registerBound hr)
    fun _ hθ => List.mem_append_left _ hθ

theorem searchMachine_exit {n : ℕ} {τ : ℕ → ℕ} (h : p.Exec (Function.update 0 0 n) τ) :
    ∃ ρ k, ρ (register (registerBound p) 1) = τ 1 ∧
      run (searchMachine p) k (inputConfig (registerBound p) n) = some (2, ρ) := by
  obtain ⟨ρ, k, hρ, hk⟩ := (searchMachine_fragment _ _ (agrees_inputConfig n)).1 τ h
  exact ⟨ρ, k, agrees_register hρ one_lt_registerBound, hk⟩

theorem searchMachine_step_two {ρ : Fin (registerBound p + 1) → ℕ}
    (h : 1 ≤ ρ (register (registerBound p) 1)) :
    ∃ ρ', counterStep (searchMachine p) (2, ρ) = some (p.size + 3, ρ') ∧
      ρ' (register (registerBound p) 1) = ρ (register (registerBound p) 1) - 1 := by
  have hθ : clockCommand (registerBound p) 2 ∅ {register (registerBound p) 1} ∅ (p.size + 3) ∈
      searchMachine p := mem_searchMachine.mpr (Or.inr (Or.inl rfl))
  have hne := register_ne_last (one_lt_registerBound (p := p))
  refine ⟨_, counterStep_of_mem searchMachine_isDeterministic hθ
    ⟨rfl, fun _ h => absurd h (Finset.notMem_empty _), fun g hg => by
      rw [Finset.mem_singleton.mp hg]; exact h⟩, ?_⟩
  show ρ _ - (if register (registerBound p) 1 ∈ ({register (registerBound p) 1} : Finset _) then 1
    else 0) + (if register (registerBound p) 1 ∈ insert (Fin.last (registerBound p))
      (∅ : Finset (Fin (registerBound p + 1))) then 1 else 0) = _
  simp [hne]

theorem searchMachine_accepts {n : ℕ} {τ : ℕ → ℕ} (h : p.Exec (Function.update 0 0 n) τ)
    (h1 : τ 1 = 1) : IsAccepted (searchMachine p) (inputConfig (registerBound p) n) := by
  obtain ⟨ρ, k, hρ, hk⟩ := searchMachine_exit h
  obtain ⟨ρ1, s1, hρ1⟩ := searchMachine_step_two (p := p) (ρ := ρ) (by omega)
  have hθ : clockCommand (registerBound p) (p.size + 3) {register (registerBound p) 1} ∅ ∅ 0 ∈
      searchMachine p := mem_searchMachine.mpr (Or.inr (Or.inr (Or.inl rfl)))
  have s2 := counterStep_of_mem searchMachine_isDeterministic hθ (c := (p.size + 3, ρ1))
    ⟨rfl, fun g hg => by
      rw [Finset.mem_singleton.mp hg]
      show ρ1 _ = 0
      omega, fun _ h => absurd h (Finset.notMem_empty _)⟩
  have hrun := run_eq_of hk 2
  rw [run_succ s1, run_succ s2] at hrun
  exact isAccepted_of_reaches (reaches_of_run hrun)

theorem searchMachine_rejects {n : ℕ} (h : ∀ τ, ¬ p.Exec (Function.update 0 0 n) τ) :
    ¬ IsAccepted (searchMachine p) (inputConfig (registerBound p) n) := by
  refine not_isAccepted searchMachine_isDeterministic searchMachine_source_ne_zero
    fun d hd e => ?_
  obtain ⟨m, hm⟩ := run_of_reaches hd
  obtain ⟨τ, -, -, hτ, -⟩ := (searchMachine_fragment _ _ (agrees_inputConfig n)).2 m d hm
    (by simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_Ico]; omega)
  exact h τ hτ

theorem searchMachine_stop (ρ : Fin (registerBound p + 1) → ℕ) :
    counterStep (searchMachine p) (p.size + 4, ρ) = none :=
  counterStep_eq_none fun θ hθ ha => by
    have : p.size + 4 = θ.source := ha.1
    rcases searchMachine_source θ hθ with h | h | h | h <;> omega

theorem searchMachine_finite {n : ℕ} {τ : ℕ → ℕ} (h : p.Exec (Function.update 0 0 n) τ)
    (h2 : τ 1 = 2) : ¬ IsAccepted (searchMachine p) (inputConfig (registerBound p) n) ∧
      {c' | Relation.EqvGen (CounterStep (searchMachine p))
        (inputConfig (registerBound p) n) c'}.Finite := by
  obtain ⟨ρ, k, hρ, hk⟩ := searchMachine_exit h
  obtain ⟨ρ1, s1, hρ1⟩ := searchMachine_step_two (p := p) (ρ := ρ) (by omega)
  have hθ : clockCommand (registerBound p) (p.size + 3) ∅ {register (registerBound p) 1}
      {register (registerBound p) 1} (p.size + 4) ∈ searchMachine p :=
    mem_searchMachine.mpr (Or.inr (Or.inr (Or.inr rfl)))
  obtain ⟨ρ2, s2⟩ : ∃ ρ2, counterStep (searchMachine p) (p.size + 3, ρ1) =
      some (p.size + 4, ρ2) :=
    ⟨_, counterStep_of_mem searchMachine_isDeterministic hθ ⟨rfl,
      fun _ h => absurd h (Finset.notMem_empty _), fun g hg => by
        rw [Finset.mem_singleton.mp hg]
        show 1 ≤ ρ1 _
        omega⟩⟩
  have hrun := run_eq_of hk 2
  rw [run_succ s1, run_succ s2] at hrun
  have hch := reaches_of_run hrun
  refine ⟨not_isAccepted searchMachine_isDeterministic searchMachine_source_ne_zero
    fun d hd e => ?_, finite_eqvGen_class searchMachine_clock searchMachine_isDeterministic hch
      (searchMachine_stop ρ2)⟩
  rcases reaches_total hch hd with h3 | h3
  · have := congrArg Prod.fst (eq_of_reaches_of_eq_none (searchMachine_stop ρ2) h3)
    simp only at this
    omega
  · obtain ⟨d1, d2⟩ := d
    simp only at e
    subst e
    have := congrArg Prod.fst
      (eq_of_reaches_of_eq_none (counterStep_zero searchMachine_source_ne_zero d2) h3)
    simp only at this
    omega

end SearchMachine

end B0151
