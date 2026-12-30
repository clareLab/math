module

public import B0194.Rank.Systems

@[expose] public noncomputable section

namespace B0194

open Matrix

universe u

structure TestModule (R : Type u) [Ring R] where
  carrier : Type u
  [add : AddCommGroup carrier]
  [module' : Module R carrier]

attribute [instance] TestModule.add TestModule.module'

namespace PP

variable {R : Type u} [Ring R] {ι κ μ ν α β : Type}

abbrev Tuple (M : TestModule R) (ι : Type) := ι → M.carrier

abbrev Formula (R : Type u) [Ring R] (ι : Type) :=
  ∀ M : TestModule R, Tuple M ι → Prop

def act [Fintype κ] (A : Matrix ι κ R) {M : TestModule R} (x : Tuple M κ) : Tuple M ι :=
  fun i => ∑ j, A i j • x j

section

variable {M : TestModule R} [Fintype κ] [Fintype μ]

@[simp] theorem act_zero (A : Matrix ι κ R) : act A (0 : Tuple M κ) = 0 := by
  ext
  simp [act]

@[simp] theorem zero_act (x : Tuple M κ) : act (0 : Matrix ι κ R) x = 0 := by
  ext
  simp [act]

@[simp] theorem one_act [DecidableEq κ] (x : Tuple M κ) : act (1 : Matrix κ κ R) x = x := by
  ext
  simp [act, Matrix.one_apply, ite_smul]

theorem act_add (A : Matrix ι κ R) (x y : Tuple M κ) :
    act A (x + y) = act A x + act A y := by
  ext
  simp [act, smul_add, Finset.sum_add_distrib]

theorem act_sub (A : Matrix ι κ R) (x y : Tuple M κ) :
    act A (x - y) = act A x - act A y := by
  ext
  simp [act, smul_sub, Finset.sum_sub_distrib]

theorem mul_act (A : Matrix ι κ R) (B : Matrix κ μ R) (x : Tuple M μ) :
    act (A * B) x = act A (act B x) := by
  ext
  simp only [act, Matrix.mul_apply, Finset.sum_smul, mul_smul, Finset.smul_sum]
  rw [Finset.sum_comm]

theorem cols_act (A : Matrix ι κ R) (B : Matrix ι μ R) (x : Tuple M (κ ⊕ μ)) :
    act (fromCols A B) x = act A (x ∘ Sum.inl) + act B (x ∘ Sum.inr) := by
  ext
  simp [act, Fintype.sum_sum_type]

def system (A : Matrix ι κ R) (B : Matrix ι μ R) : Formula R κ :=
  fun M x => ∃ y : Tuple M μ, act A x + act B y = 0

theorem system_iff (A : Matrix ι κ R) (B : Matrix ι μ R) (x : Tuple M κ) :
    system A B M x ↔ x ∈ ppSolutions A B M.carrier := by
  simp only [system, ppSolutions, Set.mem_ofPred_eq, funext_iff, Pi.add_apply, Pi.zero_apply, act]

end

variable [Fintype κ] [Fintype μ] [Fintype ι]

def Definable (P : Formula R κ) : Prop :=
  ∃ (ι μ : Type) (_ : Fintype ι) (_ : Fintype μ) (A : Matrix ι κ R) (B : Matrix ι μ R),
    P = system A B

theorem definable_system (A : Matrix ι κ R) (B : Matrix ι μ R) :
    Definable (system A B) :=
  ⟨ι, μ, inferInstance, inferInstance, A, B, rfl⟩

def length (ρ : SylvesterRank R) (P : Formula R κ) : ℝ :=
  sInf {r | ∃ (ι μ : Type) (_ : Fintype ι) (_ : Fintype μ)
    (A : Matrix ι κ R) (B : Matrix ι μ R), P = system A B ∧ ρ.ppLength A B = r}

variable (ρ : SylvesterRank R) {P Q : Formula R κ}

theorem system_mono [Fintype α] [Fintype β] {A : Matrix ι κ R} {B : Matrix ι μ R}
    {C : Matrix α κ R} {D : Matrix α β R} (h : system A B ≤ system C D) :
    ρ.ppLength A B ≤ ρ.ppLength C D := by
  apply ρ.ppLength_mono
  intro N _ _ x hx
  let M : TestModule R := ⟨N⟩
  exact (system_iff (M := M) C D x).mp (h M x ((system_iff (M := M) A B x).mpr hx))

theorem length_system (A : Matrix ι κ R) (B : Matrix ι μ R) :
    length ρ (system A B) = ρ.ppLength A B := by
  unfold length
  refine Eq.trans (congrArg sInf ?_) (csInf_singleton (ρ.ppLength A B))
  ext r
  constructor
  · rintro ⟨α, β, _, _, C, D, he, rfl⟩
    exact le_antisymm (system_mono ρ he.ge) (system_mono ρ he.le)
  · rintro (rfl : r = _)
    exact ⟨ι, μ, inferInstance, inferInstance, A, B, rfl, rfl⟩

theorem length_mono (hp : Definable P) (hq : Definable Q) (h : P ≤ Q) :
    length ρ P ≤ length ρ Q := by
  obtain ⟨_, _, _, _, A, B, rfl⟩ := hp
  obtain ⟨_, _, _, _, C, D, rfl⟩ := hq
  rw [length_system, length_system]
  exact system_mono ρ h

theorem length_bounds (hp : Definable P) :
    0 ≤ length ρ P ∧ length ρ P ≤ Fintype.card κ := by
  obtain ⟨_, _, _, _, A, B, rfl⟩ := hp
  rw [length_system]
  exact ⟨ρ.ppLength_nonneg A B, ρ.ppLength_le_card A B⟩

theorem Definable.zero (hp : Definable P) (M : TestModule R) : P M 0 := by
  obtain ⟨_, _, _, _, A, B, rfl⟩ := hp
  exact ⟨0, by simp⟩

theorem Definable.sub (hp : Definable P) {M : TestModule R} {x y : Tuple M κ}
    (hx : P M x) (hy : P M y) : P M (x - y) := by
  obtain ⟨_, _, _, _, A, B, rfl⟩ := hp
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  exact ⟨a - b, by rw [act_sub, act_sub, sub_add_sub_comm, ha, hb, sub_zero]⟩

theorem Definable.add (hp : Definable P) {M : TestModule R} {x y : Tuple M κ}
    (hx : P M x) (hy : P M y) : P M (x + y) := by
  simpa using hp.sub hx (hp.sub (hp.zero M) hy)

end PP

end B0194
