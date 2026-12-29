module

public import B0177.Profile.Regular
public import B0179.Statements.Main

@[expose] public noncomputable section

namespace B0179

open B0177

open Matrix PPFormula

universe u

namespace RankProfile

open B0177.RankProfile

variable {R : Type u} [Ring R] {m n : ℕ} {ι κ τ : Type} [Fintype ι] [Fintype κ]
    [Fintype τ]

def rangeFormula [DecidableEq ι] (A : Matrix ι κ R) := PPFormula.map A (top κ)


theorem mem_rangeFormula [DecidableEq ι] {M : Type*} [AddCommGroup M] [Module R M]
    (A : Matrix ι κ R)
    (z : ι → M) : z ∈ (rangeFormula A).sol M ↔ ∃ x, smulVec A x = z := by
  rw [rangeFormula, mem_map_sol]
  exact ⟨fun ⟨x, _, h⟩ => ⟨x, h⟩, fun ⟨x, h⟩ => ⟨x, mem_top_sol _, h⟩⟩


theorem rangeFormula_mul [DecidableEq ι] (A : Matrix ι κ R) (B : Matrix κ τ R) :
    (rangeFormula (A * B)).Implies (rangeFormula A) := by
  intro M _ _ z hz
  rw [mem_rangeFormula] at hz ⊢
  obtain ⟨x, rfl⟩ := hz
  exact ⟨_, (mul_smulVec A B x).symm⟩


theorem rankOn_fromCols_add_inf [DecidableEq ι] (r : SylvesterRank R)
    (A : Matrix ι κ R) (B : Matrix ι τ R) :
    r.rankOn (fromCols A B) + ((rangeFormula A).inf (rangeFormula B)).dim r =
      r.rankOn A + r.rankOn B := by
  have he : r.rankOn (fromCols A B) = ((rangeFormula A).sup (rangeFormula B)).dim r := by
    rw [← dim_map_top]
    refine dim_eq_of_sol_eq r fun M _ _ => ?_
    ext z
    rw [mem_map_sol, mem_sup_sol]
    constructor
    · rintro ⟨x, _, rfl⟩
      rw [← Sum.elim_comp_inl_inr x, fromCols_smulVec]
      exact ⟨_, (mem_rangeFormula _ _).mpr ⟨_, rfl⟩,
        _, (mem_rangeFormula _ _).mpr ⟨_, rfl⟩, rfl⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      rw [mem_rangeFormula] at ha hb
      obtain ⟨x, rfl⟩ := ha
      obtain ⟨y, rfl⟩ := hb
      exact ⟨Sum.elim x y, mem_top_sol _, fromCols_smulVec _ _ _ _⟩
  rw [he, dim_sup_add_dim_inf, rangeFormula, rangeFormula, dim_map_top, dim_map_top]

def leftInclusion (R : Type u) [Ring R] (m n : ℕ) :
    Matrix (Fin m ⊕ Fin n) (Fin m) R := fromRows 1 0

def rightInclusion (X : RM R m n) (Y : RM R n m) :
    Matrix (Fin m ⊕ Fin n) (Fin n) R := fromRows X (1 - Y * X)

variable (X : RM R m n) (Y : RM R n m)

theorem left_inverse :
    fromCols (1 : RM R m m) (0 : RM R m n) * leftInclusion R m n = 1 := by
  rw [leftInclusion, fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero]

theorem right_inverse : fromCols Y (1 : RM R n n) * rightInclusion X Y = 1 := by
  rw [rightInclusion, fromCols_mul_fromRows, Matrix.one_mul, add_sub_cancel]

theorem common_image (hX : X * Y * X = X) :
    rightInclusion X Y * (Y * X) = leftInclusion R m n * X := by
  rw [rightInclusion, leftInclusion, fromRows_mul, fromRows_mul, Matrix.one_mul,
    Matrix.zero_mul, ← Matrix.mul_assoc, hX, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_assoc Y, ← Matrix.mul_assoc X, hX, sub_self]


theorem intersection_implies_common (A : Matrix (Fin m) ι R) (B : Matrix (Fin n) κ R) :
    ((rangeFormula (leftInclusion R m n * A)).inf (rangeFormula (rightInclusion X Y * B))).Implies
      (rangeFormula (leftInclusion R m n * X)) := by
  intro M _ _ z hz
  rw [mem_inf_sol, mem_rangeFormula, mem_rangeFormula] at hz
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hz
  rw [mem_rangeFormula]
  refine ⟨smulVec B b, ?_⟩
  rw [leftInclusion, mul_smulVec, fromRows_smulVec, one_smulVec, zero_smulVec]
  rw [leftInclusion, mul_smulVec, fromRows_smulVec, zero_smulVec] at ha
  rw [rightInclusion, mul_smulVec, fromRows_smulVec] at hb
  ext (i | j)
  · exact congrFun hb (Sum.inl i)
  · exact congrFun ha (Sum.inr j)


theorem rankOn_mul_of_leftInverse (r : SylvesterRank R) [DecidableEq κ] (P : Matrix ι κ R)
    (Q : Matrix κ ι R) (h : Q * P = 1) (A : Matrix κ τ R) :
    r.rankOn (P * A) = r.rankOn A := by
  refine le_antisymm (r.rankOn_mul_le_right _ _) ?_
  have he := r.rankOn_mul_le_right Q (P * A)
  rwa [← Matrix.mul_assoc, h, Matrix.one_mul] at he


theorem extension_rank (hX : X * Y * X = X) (r : SylvesterRank R)
    (A : Matrix (Fin m) ι R) (B : Matrix (Fin n) κ R)
    (C : Matrix ι (Fin n) R) (D : Matrix κ (Fin n) R)
    (hC : A * C = X) (hD : B * D = Y * X) :
    r.rankOn (fromCols (leftInclusion R m n * A) (rightInclusion X Y * B)) + r.rank X =
      r.rankOn A + r.rankOn B := by
  have he := rankOn_fromCols_add_inf r (leftInclusion R m n * A) (rightInclusion X Y * B)
  have hc : (rangeFormula (leftInclusion R m n * X)).Implies
      ((rangeFormula (leftInclusion R m n * A)).inf (rangeFormula (rightInclusion X Y * B))) := by
    apply implies_inf
    · rw [← hC, ← Matrix.mul_assoc]
      exact rangeFormula_mul _ _
    · rw [← common_image X Y hX, ← hD, ← Matrix.mul_assoc]
      exact rangeFormula_mul _ _
  have hf := le_antisymm (dim_le_of_implies r (intersection_implies_common X Y A B))
    (dim_le_of_implies r hc)
  rw [hf, rangeFormula, dim_map_top, rankOn_mul_of_leftInverse r _ _ left_inverse, r.rankOn_fin,
    rankOn_mul_of_leftInverse r _ _ left_inverse,
    rankOn_mul_of_leftInverse r _ _ (right_inverse X Y)] at he
  exact he

end RankProfile

end B0179
