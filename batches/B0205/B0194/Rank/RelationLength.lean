module

public import B0194.Rank.FormulaProjection

@[expose] public noncomputable section

namespace B0194.PP

open Matrix

universe u

variable {R : Type u} [Ring R] {ι κ μ ν : Type}
  [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]
  (ρ : SylvesterRank R)

abbrev Relation (R : Type u) [Ring R] (κ μ : Type) :=
  ∀ M : TestModule R, Tuple M κ → Tuple M μ → Prop

def graph (T : Relation R κ μ) : Formula R (κ ⊕ μ) :=
  fun M x => T M (x ∘ Sum.inl) (x ∘ Sum.inr)

def domain (T : Relation R κ μ) : Formula R κ := fun M x => ∃ y, T M x y

def vertical (T : Relation R κ μ) : Formula R μ := fun M y => T M 0 y

def inverse (T : Relation R κ μ) : Relation R μ κ := fun M y x => T M x y

def image (T : Relation R κ μ) : Formula R μ := fun M y => ∃ x, T M x y

def kernel (T : Relation R κ μ) : Formula R κ := fun M x => T M x 0

variable {T : Relation R κ μ}

theorem split_domain (ht : Definable (graph T)) :
    Definable (domain T) ∧ Definable (vertical T) ∧
    length ρ (graph T) = length ρ (domain T) + length ρ (vertical T) :=
  split ρ ht

theorem reindex (e : μ ≃ κ) {P : Formula R κ} (hp : Definable P) :
    Definable (fun M (x : Tuple M μ) => P M (x ∘ e.symm)) ∧
      length ρ (fun M (x : Tuple M μ) => P M (x ∘ e.symm)) = length ρ P := by
  obtain ⟨a, b, _, _, A, B, rfl⟩ := hp
  have he : (fun M (x : Tuple M μ) => system A B M (x ∘ e.symm)) =
      system (A.submatrix id e) B := by
    funext M x
    have hh : act (A.submatrix id e) x = act A (x ∘ e.symm) := by
      funext i
      exact Fintype.sum_equiv e _ _ fun j => by simp
    simp only [system, hh]
  rw [he, length_system, length_system]
  refine ⟨definable_system _ _, ?_⟩
  have hh : fromCols (A.submatrix id e) B =
      (fromCols A B).submatrix (Equiv.refl _) (Equiv.sumCongr e (Equiv.refl _)) := by
    ext i (j | j) <;> rfl
  rw [SylvesterRank.ppLength, SylvesterRank.ppLength, hh, ρ.rankOf_submatrix_equiv,
    Fintype.card_congr e]

theorem split_image (ht : Definable (graph T)) :
    Definable (image T) ∧ Definable (kernel T) ∧
    length ρ (graph T) = length ρ (image T) + length ρ (kernel T) := by
  have hh : Definable (graph (inverse T)) ∧
      length ρ (graph (inverse T)) = length ρ (graph T) :=
    reindex ρ (Equiv.sumComm μ κ) ht
  rw [← hh.2]
  exact split_domain ρ hh.1

theorem length_top :
    length ρ (⊤ : Formula R κ) = Fintype.card κ := by
  let Z : Matrix κ κ R := 0
  have he : (⊤ : Formula R κ) = system Z Z := by
    funext M x
    change True = _
    simp [system, Z]
  have hz : fromCols Z Z = 0 := by ext i (j | j) <;> rfl
  rw [he, length_system, SylvesterRank.ppLength, hz]
  simp [Z, SylvesterRank.rankOf, ρ.rank_zero]

theorem definable_top : Definable (⊤ : Formula R κ) := by
  convert definable_system (0 : Matrix κ κ R) (0 : Matrix κ κ R) using 1
  funext M x
  change True = _
  simp [system]

theorem length_kernel (A : Matrix ι κ R) :
    length ρ (fun (M : TestModule R) x => act A (M := M) x = 0) =
      Fintype.card κ - ρ.rankOf A := by
  classical
  let Z : Matrix ι κ R := 0
  have he : (fun (M : TestModule R) x => act A (M := M) x = 0) = system A Z := by
    funext M x
    simp [system, Z]
  have hm : ρ.rankOf (fromCols A Z) = ρ.rankOf A := by
    refine le_antisymm ?_ ?_
    · have h := ρ.rankOf_mul_le_left A (fromCols (1 : Matrix κ κ R) (0 : Matrix κ κ R))
      rwa [Matrix.mul_fromCols, Matrix.mul_one, Matrix.mul_zero] at h
    · have h := ρ.rankOf_mul_le_left (fromCols A Z)
        (fromRows (1 : Matrix κ κ R) (0 : Matrix κ κ R))
      rwa [fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero] at h
  rw [he, length_system, SylvesterRank.ppLength, hm]
  simp [Z, SylvesterRank.rankOf, ρ.rank_zero]

end B0194.PP
