module

public import B0194.Rank.Formula

@[expose] public noncomputable section

namespace B0194.PP

open Matrix

universe u

variable {R : Type u} [Ring R] {ι κ μ ν : Type}
  [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]
  {P Q : Formula R κ} {S : Formula R (κ ⊕ μ)} (ρ : SylvesterRank R)

theorem Definable.precomp (hp : Definable P) (A : Matrix κ μ R) :
    Definable (fun M x => P M (act A x)) := by
  obtain ⟨_, _, _, _, B, C, rfl⟩ := hp
  convert definable_system (B * A) C using 1
  funext M x
  simp only [system, mul_act]

theorem Definable.inf (hp : Definable P) (hq : Definable Q) : Definable (P ⊓ Q) := by
  obtain ⟨a, b, _, _, A, B, rfl⟩ := hp
  obtain ⟨c, d, _, _, C, D, rfl⟩ := hq
  convert definable_system (fromRows A C) (fromBlocks B 0 0 D) using 1
  funext M x
  apply propext
  change (_ ∧ _) ↔ _
  constructor
  · rintro ⟨⟨y, hy⟩, z, hz⟩
    refine ⟨Sum.elim y z, ?_⟩
    funext i
    cases i with
    | inl i => simpa [act, Fintype.sum_sum_type] using congrFun hy i
    | inr i => simpa [act, Fintype.sum_sum_type] using congrFun hz i
  · rintro ⟨y, hy⟩
    constructor
    · refine ⟨y ∘ Sum.inl, funext fun i => ?_⟩
      simpa [act, Fintype.sum_sum_type] using congrFun hy (Sum.inl i)
    · refine ⟨y ∘ Sum.inr, funext fun i => ?_⟩
      simpa [act, Fintype.sum_sum_type] using congrFun hy (Sum.inr i)

def proj (S : Formula R (κ ⊕ μ)) : Formula R κ :=
  fun M x => ∃ y, S M (Sum.elim x y)

def fiber (S : Formula R (κ ⊕ μ)) : Formula R μ :=
  fun M y => S M (Sum.elim 0 y)

omit [Fintype ι] in
theorem proj_system (A : Matrix ι κ R) (B : Matrix ι μ R) (C : Matrix ι ν R) :
    proj (system (fromCols A B) C) = system A (fromCols B C) := by
  funext M x
  apply propext
  constructor
  · rintro ⟨y, z, h⟩
    refine ⟨Sum.elim y z, ?_⟩
    rw [cols_act, ← add_assoc]
    rw [cols_act] at h
    exact h
  · rintro ⟨y, h⟩
    refine ⟨y ∘ Sum.inl, y ∘ Sum.inr, ?_⟩
    rw [cols_act, add_assoc]
    rw [cols_act] at h
    exact h

omit [Fintype ι] in
theorem fiber_system (A : Matrix ι κ R) (B : Matrix ι μ R) (C : Matrix ι ν R) :
    fiber (system (fromCols A B) C) = system B C := by
  funext M y
  have he : act (fromCols A B) (M := M) (Sum.elim 0 y) = act B y := by
    rw [cols_act]
    change act A (0 : Tuple M κ) + act B y = _
    rw [act_zero, zero_add]
  simp only [fiber, system, he]

theorem split (hs : Definable S) : Definable (proj S) ∧ Definable (fiber S) ∧
    length ρ S = length ρ (proj S) + length ρ (fiber S) := by
  obtain ⟨a, b, _, _, X, C, rfl⟩ := hs
  obtain ⟨A, B, rfl⟩ : ∃ (A : Matrix a κ R) (B : Matrix a μ R), X = fromCols A B :=
    ⟨X.submatrix id Sum.inl, X.submatrix id Sum.inr, by ext i (j | j) <;> rfl⟩
  rw [proj_system, fiber_system, length_system, length_system, length_system]
  exact ⟨definable_system _ _, definable_system _ _, ρ.ppLength_split A B C⟩

theorem Definable.proj (hs : Definable S) : Definable (proj S) := by
  obtain ⟨a, b, _, _, X, C, rfl⟩ := hs
  obtain ⟨A, B, rfl⟩ : ∃ (A : Matrix a κ R) (B : Matrix a μ R), X = fromCols A B :=
    ⟨X.submatrix id Sum.inl, X.submatrix id Sum.inr, by ext i (j | j) <;> rfl⟩
  rw [proj_system]
  exact definable_system _ _

theorem length_bot :
    length ρ (fun (M : TestModule R) (x : Tuple M κ) => x = 0) = 0 := by
  classical
  let I : Matrix κ κ R := 1
  let Z : Matrix κ κ R := 0
  have hz : (fun (M : TestModule R) (x : Tuple M κ) => x = 0) = system I Z := by
    funext M x
    simp [system, I, Z]
  have hl := ρ.rankOf_mul_le_left (fromCols I Z) (fromRows I Z)
  rw [fromCols_mul_fromRows] at hl
  have h0 : ρ.rankOf Z = 0 := by simp [Z, SylvesterRank.rankOf, ρ.rank_zero]
  have h := ρ.ppLength_nonneg I Z
  rw [hz, length_system]
  simp only [I, Z, Matrix.one_mul, Matrix.zero_mul, add_zero, ρ.rankOf_one] at hl
  unfold SylvesterRank.ppLength at *
  linarith

end B0194.PP
