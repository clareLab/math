module

public import B0191.Statements.Groups
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.ResiduallyFinite
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

namespace B0191.Statements

noncomputable section

open B0062.Statements (IsSofic IsLinearSofic HasPropertyT EL)

universe u v w

open scoped ComplexOrder

noncomputable def hilbertSchmidtSq {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ∑ i, ∑ j, ‖X i j‖ ^ 2

def NormalCentralizer : Prop :=
  ∀ (P : Type) [Group P] (H : Subgroup P), Countable P → HasPropertyT P → HasPropertyT H →
    IsInfranormal H → IsHyperlinear P → (Subgroup.centralizer (H : Set P)).Normal

def ThompsonObstruction : Prop :=
  IsSofic thompsonV ∧ Group.FG thompsonV ∧
    (Countable (EL 3 (MonoidAlgebra ℤ thompsonV)) ∧
      HasPropertyT (EL 3 (MonoidAlgebra ℤ thompsonV)) ∧
      HasPropertyT (halfElementarySubgroup ℤ) ∧ IsInfranormal (halfElementarySubgroup ℤ) ∧
      ¬ (Subgroup.centralizer (halfElementarySubgroup ℤ :
        Set (EL 3 (MonoidAlgebra ℤ thompsonV)))).Normal ∧
      ¬ IsHyperlinear (EL 3 (MonoidAlgebra ℤ thompsonV)) ∧
      ∀ (k : Type v) [Field k] [CharZero k], IsLinearSofic k (EL 3 (MonoidAlgebra ℤ thompsonV))) ∧
    ∀ p : ℕ, p.Prime →
      Countable (EL 3 (MonoidAlgebra (ZMod p) thompsonV)) ∧
      HasPropertyT (EL 3 (MonoidAlgebra (ZMod p) thompsonV)) ∧
      HasPropertyT (halfElementarySubgroup (ZMod p)) ∧
      IsInfranormal (halfElementarySubgroup (ZMod p)) ∧
      ¬ (Subgroup.centralizer (halfElementarySubgroup (ZMod p) :
        Set (EL 3 (MonoidAlgebra (ZMod p) thompsonV)))).Normal ∧
      ¬ IsHyperlinear (EL 3 (MonoidAlgebra (ZMod p) thompsonV)) ∧
      ∀ (k : Type v) [Field k] [CharP k p],
        IsLinearSofic k (EL 3 (MonoidAlgebra (ZMod p) thompsonV))

def ThompsonSofic : Prop :=
  Group.FG thompsonV ∧ IsSofic thompsonV

def ResolventCommutators : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (u : Matrix (Fin d) (Fin d) ℂ) (m : ℕ)
    (p : ℕ → Matrix (Fin d) (Fin d) ℂ) (c : ℕ → ℝ),
    (∀ i < m, star (p i) = p i ∧ p i * p i = p i ∧ 1 ≤ c i) →
    let R := fun i => (1 + ∑ j ∈ Finset.range i, c j • p j)⁻¹
    (∑ i ∈ Finset.range m, hilbertSchmidtSq ((R i * u - u * R i) * p i)) ≤
      97 * ∑ i ∈ Finset.range m, c i * hilbertSchmidtSq (u * p i - p i * u)

def UnitaryApproximationGap : Prop :=
  ∀ (G : Type) [Group G], Countable G → B0062.Statements.HasPropertyT G → IsHyperlinear G →
    ∃ (S : Finset G) (k : ℝ), Subgroup.closure (S : Set G) = ⊤ ∧ 0 < k ∧
      ∀ a : G, a ≠ 1 → ∀ (F : Finset G) (ε : ℝ), 0 < ε →
        ∃ (n : ℕ) (v : G → Bool → Matrix.unitaryGroup (Fin n) ℂ),
          0 < n ∧ (∀ b, v 1 b = 1) ∧
          (∀ b, ∀ g ∈ F, ∀ h ∈ F,
            hilbertSchmidtSq ((v (g * h) b).val - (v g b).val * (v h b).val) / n ≤ ε) ∧
          (∀ b, 1 / 21 ≤ hilbertSchmidtSq ((v a b).val - 1) / n) ∧
          (∀ g, g ∈ F ∨ g ∈ S →
            hilbertSchmidtSq ((v g true).val - (v g false).val) / n ≤ ε) ∧
          ∀ X : Matrix (Fin n) (Fin n) ℂ,
            k * hilbertSchmidtSq (X - (X.trace / n) • (1 : Matrix (Fin n) (Fin n) ℂ)) / n ≤
              (∑ j : S × Bool, hilbertSchmidtSq
                ((v j.1 j.2).val * X - X * (v j.1 j.2).val)) / n

def CompletelyPositiveResolventBound : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (A : Matrix (Fin d) (Fin d) ℂ), A.PosSemidef →
    ∀ (m : ℕ) (L : Fin m → Matrix (Fin d) (Fin d) ℂ),
      (1 - ∑ i, star (L i) * L i).PosSemidef → (1 - ∑ i, L i * star (L i)).PosSemidef →
      let B := ∑ i, L i * A * star (L i)
      let R := (1 + A)⁻¹
      let C := fun i => R * L i - L i * R
      (∑ i, (C i * (1 + A) * star (C i)).trace.re) ≤ ((1 - R * R) * (A - B)).trace.re

end

end B0191.Statements
