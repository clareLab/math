module

public import B0205.Permutation.Statements
public import B0194.Rank.RepresentationRank
public import B0194.Rank.LeadingCoefficient

@[expose] public noncomputable section

namespace B0205

open B0194 MonoidAlgebra
open scoped Classical

variable {E H Y : Type*} [DivisionRing E] [Group H] [MulAction H Y]

def permMatrix (E : Type*) [DivisionRing E] (g : H) : Matrix Y Y E :=
  fun x y => if g • y = x then 1 else 0

variable [Fintype Y]

theorem permMatrix_mul (g h : H) :
    (permMatrix E (g * h) : Matrix Y Y E) = permMatrix E g * permMatrix E h := by
  refine Matrix.ext fun x z => ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single (h • z)]
  · simp [permMatrix, mul_smul]
  · intro y _ hy
    simp [permMatrix, Ne.symm hy]
  · simp

omit [Fintype Y] in
theorem permMatrix_one : (permMatrix E (1 : H) : Matrix Y Y E) = 1 := by
  refine Matrix.ext fun x y => ?_
  simp only [permMatrix, one_smul, Matrix.one_apply]
  split_ifs <;> simp_all

def permHom : H →* Matrix Y Y E where
  toFun := permMatrix E
  map_one' := permMatrix_one
  map_mul' := permMatrix_mul

theorem commute_scalar_permMatrix (a : E) (g : H) :
    Commute (Matrix.scalar Y a) (permMatrix E g : Matrix Y Y E) := by
  change Matrix.scalar Y a * _ = _ * Matrix.scalar Y a
  refine Matrix.ext fun x y => ?_
  simp only [Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, permMatrix]
  split_ifs <;> simp

def permRep : MonoidAlgebra E H →+* Matrix Y Y E :=
  liftNCRingHom (Matrix.scalar Y) permHom fun a g => commute_scalar_permMatrix a g

theorem permRep_single (g : H) (a : E) :
    (permRep (single g a) : Matrix Y Y E) = Matrix.scalar Y a * permMatrix E g :=
  liftNCRingHom_single _ _ _ _ _

theorem permRep_single_apply (g : H) (a : E) (x y : Y) :
    (permRep (single g a) : Matrix Y Y E) x y = if g • y = x then a else 0 := by
  rw [permRep_single]
  simp [Matrix.scalar_apply, Matrix.diagonal_mul, permMatrix]

theorem permRep_apply (x : MonoidAlgebra E H) (p q : Y) :
    (permRep x : Matrix Y Y E) p q = x.coeff.sum fun g a => if g • q = p then a else 0 := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, Matrix.add_apply, hx, hy, coeff_add, Finsupp.sum_add_index']
    · intro g
      simp
    · intro g a c
      split_ifs <;> simp
  | single g a =>
    rw [permRep_single_apply, coeff_single, Finsupp.sum_single_index (by simp)]

theorem representationMatrix_permRep {m n : ℕ} (A : Mat (MonoidAlgebra E H) m n) :
    representationMatrix (permRep (E := E) (Y := Y)) A = permArray A := by
  refine Matrix.ext fun p q => ?_
  exact permRep_apply _ _ _

theorem permRank_eq [Nonempty Y] {m n : ℕ} (A : Mat (MonoidAlgebra E H) m n) :
    permRank Y A = (representationRank (permRep (E := E) (Y := Y))).rank A := by
  change _ = (rowRank (representationMatrix _ A) : ℝ) / _
  rw [representationMatrix_permRep]
  rfl

theorem permRank_nonneg {m n : ℕ} (A : Mat (MonoidAlgebra E H) m n) : 0 ≤ permRank Y A := by
  unfold permRank
  positivity

theorem rowRank_le_card {ι κ : Type*} [Fintype κ] (M : Matrix ι κ E) :
    rowRank M ≤ Fintype.card κ := by
  have h := (Submodule.span E (Set.range M)).finrank_le
  rwa [Module.finrank_pi] at h

theorem permRank_le [Nonempty Y] {m n : ℕ} (A : Mat (MonoidAlgebra E H) m n) :
    permRank Y A ≤ n := by
  have h := rowRank_le_card (permArray (X := Y) A)
  rw [Fintype.card_prod, Fintype.card_fin] at h
  unfold permRank
  rw [div_le_iff₀ (by exact_mod_cast Fintype.card_pos : (0 : ℝ) < Fintype.card Y)]
  exact_mod_cast h

section Twist

variable {C : Type*} [Group C]

@[instance_reducible]
def twistAction (χ : H →* Multiplicative ℤ) (t : Multiplicative ℤ →* C) : MulAction H (Y × C) :=
  letI := MulAction.compHom C (t.comp χ)
  inferInstance

omit [Fintype Y] in
theorem twistArray_apply (χ : H →* Multiplicative ℤ) (t : Multiplicative ℤ →* C) {m n : ℕ}
    (M : Mat (MonoidAlgebra E H) m n) (p : Fin m × (Y × C)) (q : Fin n × (Y × C)) :
    @permArray E H (Y × C) _ _ (twistAction χ t) m n M p q =
      (M p.1 q.1).coeff.sum fun g a =>
        if g • q.2.1 = p.2.1 ∧ t (χ g) * q.2.2 = p.2.2 then a else 0 := by
  unfold permArray
  congr 1
  funext g a
  have he : (@HSMul.hSMul H (Y × C) (Y × C) (@instHSMul H (Y × C)
      (twistAction χ t).toSMul) g q.2 = p.2) ↔
      (g • q.2.1 = p.2.1 ∧ t (χ g) * q.2.2 = p.2.2) := Prod.ext_iff
  simp only [he]

end Twist

section Subgroup

variable {G X C : Type*} [Group G] [MulAction G X] [Fintype X] {K : Subgroup G} {m n : ℕ}

theorem permArray_subgroupSum (T : Finset K) (A : K → Mat E m n) :
    permArray (X := X) (subgroupSum T A) = permArray (X := X) (groupMatrix A T) := by
  refine Matrix.ext fun p q => ?_
  rw [← representationMatrix_permRep, ← representationMatrix_permRep]
  simp only [representationMatrix, subgroupSum, groupMatrix, map_sum, Matrix.sum_apply,
    permRep_single_apply, Subgroup.smul_def]

theorem permRank_subgroupSum (T : Finset K) (A : K → Mat E m n) :
    permRank X (subgroupSum T A) = permRank X (groupMatrix A T) := by
  unfold permRank
  rw [permArray_subgroupSum]

def productEquiv {Z W : Type*} (e : Z ≃ W × C) : Z × X ≃ W × (X × C) where
  toFun p := ((e p.1).1, (p.2, (e p.1).2))
  invFun r := (e.symm (r.1, r.2.2), r.2.1)
  left_inv p := by simp
  right_inv r := by simp

variable [Group C] (χ : K →* Multiplicative ℤ) (b : Multiplicative ℤ →* C)

theorem permArray_cyclicExpansion [Fintype C] (T : Finset K) (A : K → Mat E m n) {l s : ℕ}
    (e : Fin l ≃ Fin m × C) (f : Fin s ≃ Fin n × C) :
    permArray (X := X) (cyclicExpansion χ b T A e f) =
      (@permArray E K (X × C) _ _ (twistAction χ b) m n (groupMatrix A T)).submatrix
        (productEquiv e) (productEquiv f) := by
  let := twistAction (Y := X) χ b
  refine Matrix.ext fun p q => ?_
  rw [Matrix.submatrix_apply, ← representationMatrix_permRep, ← representationMatrix_permRep]
  simp only [representationMatrix, cyclicExpansion, groupMatrix, map_sum, Matrix.sum_apply,
    productEquiv, Equiv.coe_fn_mk]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [permRep_single_apply]
  have he : g • (q.2, (f q.1).2) = (p.2, (e p.1).2) ↔
      ((g : G) • q.2 = p.2 ∧ b (χ g) * (f q.1).2 = (e p.1).2) := Prod.ext_iff
  rw [he]
  split_ifs <;> simp_all [permRep_single_apply]

theorem permRank_cyclicExpansion [Fintype C] (T : Finset K) (A : K → Mat E m n) {l s : ℕ}
    (e : Fin l ≃ Fin m × C) (f : Fin s ≃ Fin n × C) :
    permRank X (cyclicExpansion χ b T A e f) =
      Fintype.card C * @permRank E K (X × C) _ _ (twistAction χ b) _ m n (groupMatrix A T) := by
  unfold permRank
  rw [permArray_cyclicExpansion, rowRank_submatrix_equiv, Fintype.card_prod, Nat.cast_mul]
  by_cases hx : Fintype.card X = 0
  · simp [hx]
  have hc : (Fintype.card C : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hx' : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast hx
  field_simp

end Subgroup

end B0205
