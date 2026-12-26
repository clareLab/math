module

public import B0080.Embedding.Chain
public import Mathlib.Data.Finsupp.Fintype

@[expose] public section

namespace B0132

noncomputable section

open B0080

variable (p : ℕ) [Fact p.Prime] (P : Type) [Group P]

instance finite_monoidAlgebra (Q : Type) [Finite Q] : Finite (MonoidAlgebra (ZMod p) Q) := by
  classical
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : Fintype Q := Fintype.ofFinite Q
  exact Finite.of_equiv _ MonoidAlgebra.coeffEquiv.symm

theorem finiteIndex_ker_reductionHom (N : Subgroup P) [N.Normal] [N.FiniteIndex] :
    (reductionHom p P N).ker.FiniteIndex := by
  infer_instance

theorem finiteIndex_kernelChain {L : ℕ → Subgroup P} (hL : IsResidualChain L) (j : ℕ) :
    (kernelChain p P L hL.1 j).FiniteIndex := by
  have := hL.1 j
  have := hL.2.1 j
  exact finiteIndex_ker_reductionHom p P (L j)

end

end B0132
