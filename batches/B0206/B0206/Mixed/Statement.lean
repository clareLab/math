module

public import B0206.Statements.Auxiliary

@[expose] public section

namespace B0206.Mixed.Statements

noncomputable section

open B0206

def DualCriticalInterpolation : Prop :=
  (∀ T : NormedForest, T.TransferLE 2 → ∀ n : ℕ, 1 ≤ n → ∀ M : Fin n → T.DualFamily,
      T.circTensor 2 2 n M ≤
        2631 * Real.sqrt (Real.logb 2 (n + 1)) * Real.sqrt (∑ i, T.circNorm 2 (M i) ^ 2) ∧
      Real.sqrt (∑ i, T.circNorm 2 (M i) ^ 2) ≤
        8743 * Real.sqrt (Real.logb 2 (n + 1)) * T.circTensor 2 2 n M) ∧
  (∀ T : HilbertForest, T.toNormed.TransferLE 2 → ∀ n : ℕ, 1 ≤ n →
      OrthoBoundFun (T.toNormed.circNorm 2) n (2.31e7 * Real.logb 2 (n + 1))) ∧
  (∀ T : HilbertForest, T.toNormed.TransferLE 2 →
      SubquotientEuclideanLE (T.toNormed.circNorm 2) (fun d => 4.62e7 * Real.logb 2 (d + 1)))

end

end B0206.Mixed.Statements
