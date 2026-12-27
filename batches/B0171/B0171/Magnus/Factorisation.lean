module

public import B0171.Magnus.LargeAlgebra
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.Infix
public import Mathlib.Basic.Finite.Prod

@[expose] public section

namespace B0171

instance (α : Type*) : HasFiniteFactorisations (FreeMonoid α) where
  finite_factorisations w := by
    classical
    refine Set.Finite.subset (Set.Finite.prod
      (w.toList.inits.toFinset.finite_toSet.image FreeMonoid.ofList)
      (w.toList.tails.toFinset.finite_toSet.image FreeMonoid.ofList)) ?_
    rintro ⟨a, b⟩ h
    have h' : a.toList ++ b.toList = w.toList := by
      rw [← FreeMonoid.toList_mul]
      exact congrArg FreeMonoid.toList h
    exact ⟨⟨a.toList, List.mem_toFinset.mpr ((List.mem_inits _ _).mpr ⟨_, h'⟩), rfl⟩,
      ⟨b.toList, List.mem_toFinset.mpr ((List.mem_tails _ _).mpr ⟨_, h'⟩), rfl⟩⟩

instance {ι : Type*} [Finite ι] {N : ι → Type*} [∀ i, Mul (N i)]
    [∀ i, HasFiniteFactorisations (N i)] : HasFiniteFactorisations (∀ i, N i) where
  finite_factorisations m := by
    refine ((Set.Finite.pi fun i =>
      HasFiniteFactorisations.finite_factorisations (m i)).image
        fun f : ∀ i, N i × N i => ((fun i => (f i).1), fun i => (f i).2)).subset ?_
    rintro ⟨a, b⟩ h
    exact ⟨fun i => (a i, b i), fun i _ => congrFun h i, rfl⟩

end B0171
