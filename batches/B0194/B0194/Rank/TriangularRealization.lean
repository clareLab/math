module

public import B0194.Rank.CoproductRank

@[expose] public noncomputable section

namespace B0194

theorem dimension_eq_length {R : Type*} [Ring R] (p : SylvesterRank R) {ι κ μ : Type}
    [Fintype ι] [Fintype κ] [Fintype μ] (A : Matrix ι κ R) (B : Matrix ι μ R) :
    systemDimension p A B = PP.length p (PP.system A B) :=
  (PP.length_system p A B).symm

theorem intersectionDimension_eq_length {R : Type*} [Ring R] (p : SylvesterRank R)
    {ι κ μ α β : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype α] [Fintype β]
    (A : Matrix ι κ R) (B : Matrix ι μ R) (C : Matrix α κ R) (D : Matrix α β R) :
    intersectionDimension p A B C D = PP.length p (PP.system A B ⊓ PP.system C D) := by
  rw [intersectionDimension, dimension_eq_length, PP.system_inf]
  rfl

end B0194
