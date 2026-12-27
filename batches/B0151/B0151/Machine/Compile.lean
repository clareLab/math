module

public import B0151.Machine.RegisterProgram
public import B0151.Machine.Counter
public import B0151.Group.Simulation

@[expose] public section

namespace B0151

open StateTransition

section Run

variable {K : ℕ} (M : List (CounterCommand K))

def run : ℕ → CounterConfig K → Option (CounterConfig K)
  | 0, c => some c
  | n + 1, c => (counterStep M c).bind (run n)

variable {M}

theorem run_add (m n : ℕ) (c : CounterConfig K) :
    run M (m + n) c = (run M m c).bind (run M n) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih =>
    rw [Nat.add_right_comm m 1 n, run, run, Option.bind_assoc]
    congr 1
    funext c'
    exact ih c'

theorem run_eq_of {k : ℕ} {c c' : CounterConfig K} (h : run M k c = some c') (n : ℕ) :
    run M (k + n) c = run M n c' := by
  rw [run_add, h, Option.bind_some]

theorem run_one {c c' : CounterConfig K} (h : counterStep M c = some c') :
    run M 1 c = some c' := by
  simp [run, h]

theorem run_succ {c c' : CounterConfig K} (h : counterStep M c = some c') (n : ℕ) :
    run M (n + 1) c = run M n c' := by
  rw [Nat.add_comm, run_eq_of (run_one h)]

theorem reaches_of_run {n : ℕ} {c d : CounterConfig K} (h : run M n c = some d) :
    Reaches (counterStep M) c d := by
  induction n generalizing c with
  | zero =>
    obtain rfl : c = d := Option.some_injective _ h
    exact Relation.ReflTransGen.refl
  | succ n ih =>
    obtain ⟨c', h1, h2⟩ := Option.bind_eq_some_iff.mp h
    exact Relation.ReflTransGen.head (Option.mem_def.mpr h1) (ih h2)

theorem run_of_reaches {c d : CounterConfig K} (h : Reaches (counterStep M) c d) :
    ∃ n, run M n c = some d := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, rfl⟩
  | head hab _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, run_succ (Option.mem_def.mp hab) n ▸ hn⟩

theorem counterStep_of_mem (hd : IsDeterministic M) {θ : CounterCommand K} (hθ : θ ∈ M)
    {c : CounterConfig K} (ha : θ.Applies c) : counterStep M c = some (θ.apply c) :=
  Option.mem_def.mp (step_counterStep hd ⟨θ, hθ, ha, rfl⟩)

theorem isDeterministic_append {M₁ M₂ : List (CounterCommand K)} (h₁ : IsDeterministic M₁)
    (h₂ : IsDeterministic M₂) (h : ∀ θ ∈ M₁, ∀ θ' ∈ M₂, θ.source ≠ θ'.source) :
    IsDeterministic (M₁ ++ M₂) := by
  intro θ hθ θ' hθ' c ha ha'
  rcases List.mem_append.mp hθ with hθ | hθ <;> rcases List.mem_append.mp hθ' with hθ' | hθ'
  · exact h₁ θ hθ θ' hθ' c ha ha'
  · exact absurd (ha.1.symm.trans ha'.1) (h θ hθ θ' hθ')
  · exact absurd (ha'.1.symm.trans ha.1) (h θ' hθ' θ hθ)
  · exact h₂ θ hθ θ' hθ' c ha ha'

end Run

section Registers

variable {L : ℕ}

def register (L r : ℕ) : Fin (L + 1) := ⟨r % (L + 1), Nat.mod_lt _ L.succ_pos⟩

theorem register_val {r : ℕ} (h : r < L) : (register L r : ℕ) = r := Nat.mod_eq_of_lt (by omega)

theorem eq_register_iff {r : ℕ} (h : r < L) {g : Fin (L + 1)} : g = register L r ↔ (g : ℕ) = r := by
  rw [Fin.ext_iff, register_val h]

theorem register_ne_last {r : ℕ} (h : r < L) : register L r ≠ Fin.last L := by
  intro e
  have := congrArg Fin.val e
  rw [register_val h, Fin.val_last] at this
  omega

def clockCommand (L i : ℕ) (E S P : Finset (Fin (L + 1))) (j : ℕ) : CounterCommand (L + 1) :=
  ⟨i, E, S, insert (Fin.last L) P, j⟩

def Agrees (L : ℕ) (σ : ℕ → ℕ) (ρ : Fin (L + 1) → ℕ) : Prop :=
  ∀ g : Fin (L + 1), (g : ℕ) < L → ρ g = σ g

theorem clockCommand_apply (i : ℕ) (E S P : Finset (Fin (L + 1))) (j i' : ℕ)
    (ρ : Fin (L + 1) → ℕ) : (clockCommand L i E S P j).apply (i', ρ) =
      (j, fun g => ρ g - (if g ∈ S then 1 else 0) + if g ∈ insert (Fin.last L) P then 1 else 0) :=
  rfl

theorem ne_last_of_lt {g : Fin (L + 1)} (hg : (g : ℕ) < L) : g ≠ Fin.last L := by
  intro e
  rw [e, Fin.val_last] at hg
  omega

theorem agrees_increment {σ : ℕ → ℕ} {ρ : Fin (L + 1) → ℕ} (h : Agrees L σ ρ) {r : ℕ}
    (hr : r < L) : Agrees L (Function.update σ r (σ r + 1))
      (fun g => ρ g - (if g ∈ (∅ : Finset (Fin (L + 1))) then 1 else 0) +
        if g ∈ insert (Fin.last L) ({register L r} : Finset (Fin (L + 1))) then 1 else 0) := by
  intro g hg
  simp only [Finset.notMem_empty, ite_false, Nat.sub_zero, Finset.mem_insert,
    ne_last_of_lt hg, Finset.mem_singleton, eq_register_iff hr, false_or, h g hg,
    Function.update_apply]
  split_ifs with e
  · rw [e]
  · rfl

theorem agrees_decrement {σ : ℕ → ℕ} {ρ : Fin (L + 1) → ℕ} (h : Agrees L σ ρ) {r : ℕ}
    (hr : r < L) : Agrees L (Function.update σ r (σ r - 1))
      (fun g => ρ g - (if g ∈ ({register L r} : Finset (Fin (L + 1))) then 1 else 0) +
        if g ∈ insert (Fin.last L) (∅ : Finset (Fin (L + 1))) then 1 else 0) := by
  intro g hg
  simp only [Finset.mem_singleton, eq_register_iff hr, Finset.mem_insert, ne_last_of_lt hg,
    Finset.notMem_empty, or_false, ite_false, add_zero, h g hg, Function.update_apply]
  split_ifs with e
  · rw [e]
  · rfl

theorem agrees_clock {σ : ℕ → ℕ} {ρ : Fin (L + 1) → ℕ} (h : Agrees L σ ρ) :
    Agrees L σ (fun g => ρ g - (if g ∈ (∅ : Finset (Fin (L + 1))) then 1 else 0) +
      if g ∈ insert (Fin.last L) (∅ : Finset (Fin (L + 1))) then 1 else 0) := by
  intro g hg
  simp only [Finset.notMem_empty, ite_false, Nat.sub_zero, Finset.mem_insert, ne_last_of_lt hg,
    or_false, add_zero, h g hg]

theorem agrees_test {σ : ℕ → ℕ} {ρ : Fin (L + 1) → ℕ} (h : Agrees L σ ρ) {r : ℕ} (hr : r < L)
    (hpos : σ r ≠ 0) :
    Agrees L σ (fun g => ρ g - (if g ∈ ({register L r} : Finset (Fin (L + 1))) then 1 else 0) +
      if g ∈ insert (Fin.last L) ({register L r} : Finset (Fin (L + 1))) then 1 else 0) := by
  intro g hg
  simp only [Finset.mem_singleton, eq_register_iff hr, Finset.mem_insert, ne_last_of_lt hg,
    false_or, h g hg]
  split_ifs with e
  · rw [e] at hg ⊢
    omega
  · rfl

theorem agrees_register {σ : ℕ → ℕ} {ρ : Fin (L + 1) → ℕ} (h : Agrees L σ ρ) {r : ℕ}
    (hr : r < L) : ρ (register L r) = σ r := by
  rw [h _ (by rw [register_val hr]; exact hr), register_val hr]

end Registers

section Compilation

variable {L : ℕ}

def compile (L : ℕ) : RegisterProgram → ℕ → ℕ → ℕ → List (CounterCommand (L + 1))
  | .increment r, e, x, _ => [clockCommand L e ∅ ∅ {register L r} x]
  | .decrement r, e, x, _ =>
    [clockCommand L e {register L r} ∅ ∅ x, clockCommand L e ∅ {register L r} ∅ x]
  | .seq p q, e, x, k => compile L p e k (k + 1) ++ compile L q k x (k + 1 + p.size)
  | .whileNonzero r p, e, x, k =>
    clockCommand L e {register L r} ∅ ∅ x :: clockCommand L e ∅ {register L r} {register L r} k ::
      compile L p k e (k + 1)

theorem compile_source (p : RegisterProgram) (e x k : ℕ) :
    ∀ θ ∈ compile L p e x k, θ.source = e ∨ (k ≤ θ.source ∧ θ.source < k + p.size) := by
  induction p generalizing e x k with
  | increment r =>
    intro θ hθ
    rw [compile, List.mem_singleton] at hθ
    exact Or.inl (by rw [hθ]; rfl)
  | decrement r =>
    intro θ hθ
    simp only [compile, List.mem_cons, List.not_mem_nil, or_false] at hθ
    rcases hθ with rfl | rfl <;> exact Or.inl rfl
  | seq p q ihp ihq =>
    intro θ hθ
    simp only [RegisterProgram.size]
    rcases List.mem_append.mp hθ with hθ | hθ
    · rcases ihp e k (k + 1) θ hθ with h | h
      · exact Or.inl h
      · exact Or.inr ⟨by omega, by omega⟩
    · rcases ihq k x (k + 1 + p.size) θ hθ with h | h
      · exact Or.inr ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
  | whileNonzero r p ih =>
    intro θ hθ
    simp only [RegisterProgram.size]
    simp only [compile, List.mem_cons] at hθ
    rcases hθ with rfl | rfl | hθ
    · exact Or.inl rfl
    · exact Or.inl rfl
    · rcases ih k e (k + 1) θ hθ with h | h
      · exact Or.inr ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩

theorem compile_isDeterministic (p : RegisterProgram) (e x k : ℕ) (hek : e < k) :
    IsDeterministic (compile L p e x k) := by
  induction p generalizing e x k with
  | increment r =>
    intro θ hθ θ' hθ' c _ _
    rw [compile, List.mem_singleton] at hθ hθ'
    rw [hθ, hθ']
  | decrement r =>
    intro θ hθ θ' hθ' c ha ha'
    simp only [compile, List.mem_cons, List.not_mem_nil, or_false] at hθ hθ'
    rcases hθ with rfl | rfl <;> rcases hθ' with rfl | rfl
    · rfl
    · have h1 := ha.2.1 _ (Finset.mem_singleton_self _)
      have h2 := ha'.2.2 _ (Finset.mem_singleton_self _)
      omega
    · have h1 := ha'.2.1 _ (Finset.mem_singleton_self _)
      have h2 := ha.2.2 _ (Finset.mem_singleton_self _)
      omega
    · rfl
  | seq p q ihp ihq =>
    refine isDeterministic_append (ihp e k (k + 1) (by omega)) (ihq k x (k + 1 + p.size)
      (by omega)) fun θ hθ θ' hθ' e' => ?_
    rcases compile_source p e k (k + 1) θ hθ with h | h <;>
      rcases compile_source q k x (k + 1 + p.size) θ' hθ' with h' | h' <;> omega
  | whileNonzero r p ih =>
    have hb := ih k e (k + 1) (by omega)
    intro θ hθ θ' hθ' c ha ha'
    simp only [compile, List.mem_cons] at hθ hθ'
    have hsrc : θ.source = θ'.source := ha.1.symm.trans ha'.1
    have head : ∀ θ₁ θ₂ : CounterCommand (L + 1), θ₁ = clockCommand L e {register L r} ∅ ∅ x →
        θ₂ = clockCommand L e ∅ {register L r} {register L r} k → θ₁.Applies c → θ₂.Applies c →
          False := by
      rintro _ _ rfl rfl h1 h2
      have := h1.2.1 _ (Finset.mem_singleton_self _)
      have := h2.2.2 _ (Finset.mem_singleton_self _)
      omega
    have body : ∀ θ₁ θ₂ : CounterCommand (L + 1), θ₁.source = e →
        θ₂ ∈ compile L p k e (k + 1) → θ₁.source = θ₂.source → False := by
      intro θ₁ θ₂ h1 h2 h3
      rcases compile_source p k e (k + 1) θ₂ h2 with h | h <;> omega
    rcases hθ with rfl | rfl | hθ <;> rcases hθ' with rfl | rfl | hθ'
    · rfl
    · exact (head _ _ rfl rfl ha ha').elim
    · exact (body _ _ rfl hθ' hsrc).elim
    · exact (head _ _ rfl rfl ha' ha).elim
    · rfl
    · exact (body _ _ rfl hθ' hsrc).elim
    · exact (body _ _ rfl hθ hsrc.symm).elim
    · exact (body _ _ rfl hθ hsrc.symm).elim
    · exact hb θ hθ θ' hθ' c ha ha'

theorem compile_valid (p : RegisterProgram) (e x k : ℕ) (hp : ∀ r ∈ p.registers, r < L) :
    IsValidMachine (compile L p e x k) := by
  induction p generalizing e x k with
  | increment r =>
    intro θ hθ
    rw [compile, List.mem_singleton] at hθ
    subst hθ
    exact ⟨Finset.disjoint_empty_left _, Finset.disjoint_empty_left _⟩
  | decrement r =>
    have hr := hp r (Finset.mem_singleton_self r)
    intro θ hθ
    simp only [compile, List.mem_cons, List.not_mem_nil, or_false] at hθ
    rcases hθ with rfl | rfl
    · refine ⟨Finset.disjoint_empty_right _, ?_⟩
      simp only [clockCommand, Finset.disjoint_singleton_left, Finset.mem_insert,
        Finset.notMem_empty, or_false]
      exact register_ne_last hr
    · exact ⟨Finset.disjoint_empty_left _, Finset.disjoint_empty_left _⟩
  | seq p q ihp ihq =>
    intro θ hθ
    simp only [RegisterProgram.registers, Finset.mem_union] at hp
    rcases List.mem_append.mp hθ with hθ | hθ
    · exact ihp e k (k + 1) (fun r hr => hp r (Or.inl hr)) θ hθ
    · exact ihq k x (k + 1 + p.size) (fun r hr => hp r (Or.inr hr)) θ hθ
  | whileNonzero r p ih =>
    have hr := hp r (Finset.mem_insert_self r _)
    intro θ hθ
    simp only [compile, List.mem_cons] at hθ
    rcases hθ with rfl | rfl | hθ
    · refine ⟨Finset.disjoint_empty_right _, ?_⟩
      simp only [clockCommand, Finset.disjoint_singleton_left, Finset.mem_insert,
        Finset.notMem_empty, or_false]
      exact register_ne_last hr
    · exact ⟨Finset.disjoint_empty_left _, Finset.disjoint_empty_left _⟩
    · exact ih k e (k + 1) (fun s hs => hp s (Finset.mem_insert_of_mem hs)) θ hθ

theorem compile_clock (p : RegisterProgram) (e x k : ℕ) (hp : ∀ r ∈ p.registers, r < L) :
    ∀ θ ∈ compile L p e x k, Fin.last L ∈ θ.increment ∧ Fin.last L ∉ θ.decrement := by
  induction p generalizing e x k with
  | increment r =>
    intro θ hθ
    rw [compile, List.mem_singleton] at hθ
    subst hθ
    exact ⟨Finset.mem_insert_self _ _, Finset.notMem_empty _⟩
  | decrement r =>
    have hr := hp r (Finset.mem_singleton_self r)
    intro θ hθ
    simp only [compile, List.mem_cons, List.not_mem_nil, or_false] at hθ
    rcases hθ with rfl | rfl
    · exact ⟨Finset.mem_insert_self _ _, Finset.notMem_empty _⟩
    · refine ⟨Finset.mem_insert_self _ _, ?_⟩
      simp only [clockCommand, Finset.mem_singleton]
      exact (register_ne_last hr).symm
  | seq p q ihp ihq =>
    intro θ hθ
    simp only [RegisterProgram.registers, Finset.mem_union] at hp
    rcases List.mem_append.mp hθ with hθ | hθ
    · exact ihp e k (k + 1) (fun r hr => hp r (Or.inl hr)) θ hθ
    · exact ihq k x (k + 1 + p.size) (fun r hr => hp r (Or.inr hr)) θ hθ
  | whileNonzero r p ih =>
    have hr := hp r (Finset.mem_insert_self r _)
    intro θ hθ
    simp only [compile, List.mem_cons] at hθ
    rcases hθ with rfl | rfl | hθ
    · exact ⟨Finset.mem_insert_self _ _, Finset.notMem_empty _⟩
    · refine ⟨Finset.mem_insert_self _ _, ?_⟩
      simp only [clockCommand, Finset.mem_singleton]
      exact (register_ne_last hr).symm
    · exact ih k e (k + 1) (fun s hs => hp s (Finset.mem_insert_of_mem hs)) θ hθ

end Compilation

section Correctness

variable {L : ℕ} {M : List (CounterCommand (L + 1))}

def FragmentCorrect (M : List (CounterCommand (L + 1))) (e x : ℕ) (I : Set ℕ)
    (p : RegisterProgram) : Prop :=
  ∀ σ ρ, Agrees L σ ρ →
    (∀ τ, p.Exec σ τ → ∃ ρ' k, Agrees L τ ρ' ∧ run M k (e, ρ) = some (x, ρ')) ∧
    ∀ n d, run M n (e, ρ) = some d → d.1 ∉ I →
      ∃ τ ρ' k, p.Exec σ τ ∧ Agrees L τ ρ' ∧ k ≤ n ∧ run M k (e, ρ) = some (x, ρ') ∧
        run M (n - k) (x, ρ') = some d

theorem fragment_of_step {e x : ℕ} {I : Set ℕ} (he : e ∈ I) {p : RegisterProgram}
    {σ τ : ℕ → ℕ} {ρ ρ' : Fin (L + 1) → ℕ} (hstep : counterStep M (e, ρ) = some (x, ρ'))
    (hτ : Agrees L τ ρ') (hex : p.Exec σ τ) :
    (∀ τ', p.Exec σ τ' → ∃ ρ'' k, Agrees L τ' ρ'' ∧ run M k (e, ρ) = some (x, ρ'')) ∧
    ∀ n d, run M n (e, ρ) = some d → d.1 ∉ I →
      ∃ τ' ρ'' k, p.Exec σ τ' ∧ Agrees L τ' ρ'' ∧ k ≤ n ∧ run M k (e, ρ) = some (x, ρ'') ∧
        run M (n - k) (x, ρ'') = some d := by
  refine ⟨fun τ' h => ⟨ρ', 1, hex.determ h ▸ hτ, run_one hstep⟩, fun n d hn hd => ?_⟩
  cases n with
  | zero =>
    obtain rfl : (e, ρ) = d := Option.some_injective _ hn
    exact absurd he hd
  | succ n =>
    refine ⟨τ, ρ', 1, hex, hτ, by omega, run_one hstep, ?_⟩
    rw [Nat.add_sub_cancel, ← run_succ hstep, hn]

theorem compile_correct (hd : IsDeterministic M) (p : RegisterProgram) :
    ∀ e x k, (∀ r ∈ p.registers, r < L) → (∀ θ ∈ compile L p e x k, θ ∈ M) →
      FragmentCorrect M e x ({e} ∪ Set.Ico k (k + p.size)) p := by
  induction p with
  | increment r =>
    intro e x k hp hM σ ρ hσ
    have hr := hp r (Finset.mem_singleton_self r)
    have hθ := hM _ (List.mem_singleton_self _)
    have hstep := counterStep_of_mem hd hθ (c := (e, ρ))
      ⟨rfl, fun _ h => absurd h (Finset.notMem_empty _),
        fun _ h => absurd h (Finset.notMem_empty _)⟩
    rw [clockCommand_apply] at hstep
    exact fragment_of_step (Or.inl rfl) hstep (agrees_increment hσ hr)
      (RegisterProgram.Exec.increment r σ)
  | decrement r =>
    intro e x k hp hM σ ρ hσ
    have hr := hp r (Finset.mem_singleton_self r)
    by_cases h0 : σ r = 0
    · have hθ := hM _ (List.mem_cons_self)
      have hstep := counterStep_of_mem hd hθ (c := (e, ρ))
        ⟨rfl, fun g hg => by
          rw [Finset.mem_singleton.mp hg]
          exact (agrees_register hσ hr).trans h0
          ,
          fun _ h => absurd h (Finset.notMem_empty _)⟩
      rw [clockCommand_apply] at hstep
      have hτ : Function.update σ r (σ r - 1) = σ := by
        rw [h0, Nat.zero_sub, ← h0, Function.update_eq_self]
      refine fragment_of_step (Or.inl rfl) hstep ?_ (RegisterProgram.Exec.decrement r σ)
      rw [hτ]
      exact agrees_clock hσ
    · have hθ := hM _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hstep := counterStep_of_mem hd hθ (c := (e, ρ))
        ⟨rfl, fun _ h => absurd h (Finset.notMem_empty _), fun g hg => by
          rw [Finset.mem_singleton.mp hg]
          show 1 ≤ ρ (register L r)
          rw [agrees_register hσ hr]
          omega⟩
      rw [clockCommand_apply] at hstep
      exact fragment_of_step (Or.inl rfl) hstep (agrees_decrement hσ hr)
        (RegisterProgram.Exec.decrement r σ)
  | seq p q ihp ihq =>
    intro e x k hp hM
    simp only [RegisterProgram.registers, Finset.mem_union] at hp
    have hcp := ihp e k (k + 1) (fun r hr => hp r (Or.inl hr))
      (fun θ hθ => hM θ (List.mem_append_left _ hθ))
    have hcq := ihq k x (k + 1 + p.size) (fun r hr => hp r (Or.inr hr))
      (fun θ hθ => hM θ (List.mem_append_right _ hθ))
    have hIp : ∀ s, s ∉ ({e} ∪ Set.Ico k (k + (p.seq q).size) : Set ℕ) →
        s ∉ ({e} ∪ Set.Ico (k + 1) (k + 1 + p.size) : Set ℕ) := by
      intro s hs h
      refine hs ?_
      simp only [RegisterProgram.size, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ico] at h ⊢
      omega
    have hIq : ∀ s, s ∉ ({e} ∪ Set.Ico k (k + (p.seq q).size) : Set ℕ) →
        s ∉ ({k} ∪ Set.Ico (k + 1 + p.size) (k + 1 + p.size + q.size) : Set ℕ) := by
      intro s hs h
      refine hs ?_
      simp only [RegisterProgram.size, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ico] at h ⊢
      omega
    intro σ ρ hσ
    refine ⟨fun τ h => ?_, fun n d hn hdI => ?_⟩
    · obtain ⟨τ₁, h1, h2⟩ := RegisterProgram.exec_seq.mp h
      obtain ⟨ρ₁, k₁, hρ₁, hk₁⟩ := (hcp σ ρ hσ).1 τ₁ h1
      obtain ⟨ρ₂, k₂, hρ₂, hk₂⟩ := (hcq τ₁ ρ₁ hρ₁).1 τ h2
      exact ⟨ρ₂, k₁ + k₂, hρ₂, by rw [run_eq_of hk₁, hk₂]⟩
    · obtain ⟨τ₁, ρ₁, k₁, h1, hρ₁, hle₁, hk₁, hn₁⟩ := (hcp σ ρ hσ).2 n d hn (hIp _ hdI)
      obtain ⟨τ₂, ρ₂, k₂, h2, hρ₂, hle₂, hk₂, hn₂⟩ :=
        (hcq τ₁ ρ₁ hρ₁).2 (n - k₁) d hn₁ (hIq _ hdI)
      refine ⟨τ₂, ρ₂, k₁ + k₂, RegisterProgram.Exec.seq h1 h2, hρ₂, by omega,
        by rw [run_eq_of hk₁, hk₂], ?_⟩
      rw [show n - (k₁ + k₂) = n - k₁ - k₂ by omega]
      exact hn₂
  | whileNonzero r p ih =>
    intro e x k hp hM
    have hr := hp r (Finset.mem_insert_self r _)
    have hcp := ih k e (k + 1) (fun s hs => hp s (Finset.mem_insert_of_mem hs))
      (fun θ hθ => hM θ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hθ)))
    have hθ₀ := hM _ List.mem_cons_self
    have hθ₁ := hM _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hzero : ∀ σ ρ, Agrees L σ ρ → σ r = 0 →
        counterStep M (e, ρ) = some (x, fun g => ρ g - (if g ∈ (∅ : Finset (Fin (L + 1)))
          then 1 else 0) + if g ∈ insert (Fin.last L) (∅ : Finset (Fin (L + 1))) then 1 else 0) :=
      fun σ ρ hσ h0 => counterStep_of_mem hd hθ₀ ⟨rfl, fun g hg => by
          rw [Finset.mem_singleton.mp hg]
          exact (agrees_register hσ hr).trans h0
        ,
        fun _ h => absurd h (Finset.notMem_empty _)⟩
    have hpos : ∀ σ ρ, Agrees L σ ρ → σ r ≠ 0 →
        counterStep M (e, ρ) = some (k, fun g => ρ g - (if g ∈ ({register L r} : Finset
          (Fin (L + 1))) then 1 else 0) +
            if g ∈ insert (Fin.last L) {register L r} then 1 else 0) :=
      fun σ ρ hσ h0 => counterStep_of_mem hd hθ₁ ⟨rfl, fun _ h => absurd h (Finset.notMem_empty _),
        fun g hg => by
          rw [Finset.mem_singleton.mp hg]
          show 1 ≤ ρ (register L r)
          rw [agrees_register hσ hr]
          omega⟩
    have hIp : ∀ s, s ∉ ({e} ∪ Set.Ico k (k + (RegisterProgram.whileNonzero r p).size) : Set ℕ) →
        s ∉ ({k} ∪ Set.Ico (k + 1) (k + 1 + p.size) : Set ℕ) := by
      intro s hs h
      refine hs ?_
      simp only [RegisterProgram.size, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ico] at h ⊢
      omega
    have fwd : ∀ σ τ, (RegisterProgram.whileNonzero r p).Exec σ τ → ∀ ρ, Agrees L σ ρ →
        ∃ ρ' k', Agrees L τ ρ' ∧ run M k' (e, ρ) = some (x, ρ') := by
      intro σ τ h
      generalize hw : RegisterProgram.whileNonzero r p = w at h
      induction h with
      | increment => cases hw
      | decrement => cases hw
      | seq => cases hw
      | whileZero h0 =>
        cases hw
        intro ρ hσ
        exact ⟨_, 1, agrees_clock hσ, run_one (hzero _ ρ hσ h0)⟩
      | whileStep h0 hbody _ _ ih2 =>
        cases hw
        intro ρ hσ
        obtain ⟨ρ₁, k₁, hρ₁, hk₁⟩ := (hcp _ _ (agrees_test hσ hr h0)).1 _ hbody
        obtain ⟨ρ₂, k₂, hρ₂, hk₂⟩ := ih2 rfl ρ₁ hρ₁
        refine ⟨ρ₂, 1 + (k₁ + k₂), hρ₂, ?_⟩
        rw [run_eq_of (run_one (hpos _ ρ hσ h0)), run_eq_of hk₁, hk₂]
    have bwd : ∀ n σ ρ, Agrees L σ ρ → ∀ d, run M n (e, ρ) = some d →
        d.1 ∉ ({e} ∪ Set.Ico k (k + (RegisterProgram.whileNonzero r p).size) : Set ℕ) →
        ∃ τ ρ' k', (RegisterProgram.whileNonzero r p).Exec σ τ ∧ Agrees L τ ρ' ∧ k' ≤ n ∧
          run M k' (e, ρ) = some (x, ρ') ∧ run M (n - k') (x, ρ') = some d := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ihn =>
        intro σ ρ hσ d hn hdI
        cases n with
        | zero =>
          obtain rfl : (e, ρ) = d := Option.some_injective _ hn
          exact absurd (Or.inl rfl) hdI
        | succ m =>
          by_cases h0 : σ r = 0
          · refine ⟨σ, _, 1, RegisterProgram.Exec.whileZero h0, agrees_clock hσ, by omega,
              run_one (hzero σ ρ hσ h0), ?_⟩
            rw [Nat.add_sub_cancel, ← run_succ (hzero σ ρ hσ h0), hn]
          · have hm : run M m (k, fun g => ρ g - (if g ∈ ({register L r} : Finset (Fin (L + 1)))
                then 1 else 0) + if g ∈ insert (Fin.last L) ({register L r} : Finset (Fin (L + 1)))
                then 1 else 0) = some d := by
              rw [← run_succ (hpos σ ρ hσ h0), hn]
            obtain ⟨τ₁, ρ₂, k₂, h1, hρ₂, hle₂, hk₂, hn₂⟩ :=
              (hcp σ _ (agrees_test hσ hr h0)).2 m d hm (hIp _ hdI)
            obtain ⟨τ₃, ρ₃, k₃, h3, hρ₃, hle₃, hk₃, hn₃⟩ :=
              ihn (m - k₂) (by omega) τ₁ ρ₂ hρ₂ d hn₂ hdI
            refine ⟨τ₃, ρ₃, 1 + (k₂ + k₃), RegisterProgram.Exec.whileStep h0 h1 h3, hρ₃,
              by omega, ?_, ?_⟩
            · rw [run_eq_of (run_one (hpos σ ρ hσ h0)), run_eq_of hk₂, hk₃]
            · rw [show m + 1 - (1 + (k₂ + k₃)) = m - k₂ - k₃ by omega]
              exact hn₃
    intro σ ρ hσ
    exact ⟨fun τ h => fwd σ τ h ρ hσ, fun n d hn hdI => bwd n σ ρ hσ d hn hdI⟩

end Correctness

end B0151
