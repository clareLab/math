module

public import B0061.Statements.Main
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

@[expose] public section

namespace B0061

open Finset Matrix
open scoped Kronecker

noncomputable def bern {α : Type*} (p : ℝ) (Ω : Finset α) (φ : Finset α → ℝ) : ℝ :=
  ∑ S ∈ Ω.powerset, p ^ S.card * (1 - p) ^ (Ω.card - S.card) * φ S

def grad {α : Type*} [DecidableEq α] (φ : Finset α → ℝ) (x : α) (S : Finset α) : ℝ :=
  φ (insert x S) - φ (S.erase x)

def Submodular {α : Type*} [DecidableEq α] (φ : Finset α → ℝ) : Prop :=
  ∀ S T : Finset α, φ (S ∩ T) + φ (S ∪ T) ≤ φ S + φ T

section Blocks

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

noncomputable def defect (F : Finset (α × β) → ℝ) (s : ℝ) (y : β) (X : Finset (α × β)) : ℝ :=
  bern s univ (fun Y : Finset α => F (X ∪ Y ×ˢ {y})) - s * F (X ∪ (univ : Finset α) ×ˢ {y}) -
    (1 - s) * F X

def jump (F : Finset (α × β) → ℝ) (y : β) (X : Finset (α × β)) : ℝ :=
  F (X ∪ (univ : Finset α) ×ˢ {y}) - F X

noncomputable def interpMean (F : Finset (α × β) → ℝ) (s : ℝ) (P : Finset β) : ℝ :=
  bern s univ fun S : Finset (α × β) => bern s univ fun S' : Finset β =>
    F ((S ∩ (univ : Finset α) ×ˢ P) ∪ (univ : Finset α) ×ˢ (S' \ P))

noncomputable def interpTerm (F : Finset (α × β) → ℝ) (s : ℝ) (M : Finset β) (y : β) : ℝ :=
  bern s (univ \ M) fun S'' => defect F s y ((univ : Finset α) ×ˢ S'') -
    jump F y ((univ : Finset α) ×ˢ S'') + jump F y ((univ : Finset α) ×ˢ (S'' ∪ M.erase y))

end Blocks

section Slices

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def rowSlice (S : Finset (ι × κ)) (i : ι) : Finset κ := univ.filter fun y => (i, y) ∈ S

def colSlice (S : Finset (ι × κ)) (y : κ) : Finset ι := univ.filter fun i => (i, y) ∈ S

end Slices

section Configuration

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

def cfgVec (C : Matrix ι ι K) : ι ⊕ ι → ι → K :=
  Sum.elim (fun x => Pi.single x 1) C.col

noncomputable def cfgRank (C : Matrix ι ι K) (S T : Finset ι) : ℕ :=
  Module.finrank K (Submodule.span K (cfgVec C '' ↑(S.disjSum T)))

noncomputable def expRank (C : Matrix ι ι K) (t : ℝ) (S : Finset ι) : ℝ :=
  bern t univ fun T => (cfgRank C S T : ℝ)

noncomputable def normExpRank (C : Matrix ι ι K) (s t : ℝ) : ℝ :=
  bern s univ (expRank C t) / Fintype.card ι

noncomputable def marginalGain (C : Matrix ι ι K) (t : ℝ) (x : ι) (S : Finset ι) : ℝ :=
  grad (expRank C t) x S

noncomputable def meanGain (C : Matrix ι ι K) (s t : ℝ) : ℝ :=
  (∑ x, bern s univ (marginalGain C t x)) / Fintype.card ι

noncomputable def bernGainVar (C : Matrix ι ι K) (s t : ℝ) : ℝ :=
  (∑ x, bern s univ fun S => marginalGain C t x S * (1 - marginalGain C t x S)) / Fintype.card ι

noncomputable def gainVar (C : Matrix ι ι K) (s t : ℝ) : ℝ :=
  (∑ x, bern s univ fun S => marginalGain C t x S ^ 2) / Fintype.card ι - meanGain C s t ^ 2

end Configuration

section Power

variable {K : Type*} [Field K] {d : ℕ}

def wordKron (A : Matrix (Fin d) (Fin d) K) (k : ℕ) :
    Matrix (Fin k → Fin d) (Fin k → Fin d) K :=
  Matrix.of fun x y => ∏ l, A (x l) (y l)

def consE (d k : ℕ) : Fin d × (Fin k → Fin d) ≃ (Fin (k + 1) → Fin d) :=
  Fin.consEquiv fun _ => Fin d

def appE (d k : ℕ) : (Fin k → Fin d) × (Fin k → Fin d) ≃ (Fin (k + k) → Fin d) :=
  (Equiv.sumArrowEquivProdArrow (Fin k) (Fin k) (Fin d)).symm.trans
    (Equiv.arrowCongr finSumFinEquiv (Equiv.refl (Fin d)))

noncomputable def kronNormRank (A : Matrix (Fin d) (Fin d) K) (k : ℕ) (s t : ℝ) : ℝ :=
  normExpRank (wordKron A k) s t

noncomputable def integratedRank (A : Matrix (Fin d) (Fin d) K) (t : ℝ) (k : ℕ) : ℝ :=
  ∫ s in (0 : ℝ)..1, kronNormRank A k s t

noncomputable def bernVarIntegral (A : Matrix (Fin d) (Fin d) K) (t : ℝ) (k : ℕ) : ℝ :=
  ∫ s in (0 : ℝ)..1, meanGain (wordKron A k) s t * (1 - meanGain (wordKron A k) s t)

end Power

end B0061
