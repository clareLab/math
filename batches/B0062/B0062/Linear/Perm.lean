module

public import B0062.Linear.Rank
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace B0062

open Matrix

noncomputable section

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (k : Type*) [Field k]

def pmat (π : Equiv.Perm ι) : Matrix ι ι k := Matrix.of fun x y => if π y = x then 1 else 0

variable {k}

omit [Fintype ι] in
theorem pmat_apply (π : Equiv.Perm ι) (x y : ι) : pmat k π x y = if π y = x then 1 else 0 := rfl

theorem pmat_mul (π π' : Equiv.Perm ι) : pmat k (π * π') = pmat k π * pmat k π' := by
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single (π' y)]
  · simp only [pmat_apply, ite_true, mul_one]
    rfl
  · intro b _ hb
    simp [pmat_apply, Ne.symm hb]
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [Fintype ι] in
theorem pmat_one : pmat k (1 : Equiv.Perm ι) = 1 := by
  ext x y
  rw [pmat_apply, Matrix.one_apply, Equiv.Perm.one_apply]
  by_cases h : x = y
  · simp [h]
  · simp [h, Ne.symm h]

theorem rank_pmat_sub_le (π π' : Equiv.Perm ι) :
    (pmat k π - pmat k π').rank ≤ (Finset.univ.filter fun y => π y ≠ π' y).card := by
  refine rank_le_card_of_cols _ _ fun y hy i => ?_
  have h : π y = π' y := by
    by_contra h'
    exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)
  rw [Matrix.sub_apply, pmat_apply, pmat_apply, h, sub_self]

end

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : Type*} [Field k]
variable {K : Type*} [CommRing K] {G : Type*} [Group G]

def defect (σ : G → Equiv.Perm ι) (v w : G) : ℕ :=
  (Finset.univ.filter fun x => σ (v * w) x ≠ σ v (σ w x)).card

def permModel (f : K →+* k) (σ : G → Equiv.Perm ι) (r : MonoidAlgebra K G) : Matrix ι ι k :=
  r.coeff.sum fun v c => f c • pmat k (σ v)

variable (f : K →+* k) (σ : G → Equiv.Perm ι)

omit [Fintype ι] [Group G] in
theorem permModel_eq (r : MonoidAlgebra K G) :
    permModel f σ r = ∑ v ∈ r.coeff.support, f (r.coeff v) • pmat k (σ v) := rfl

omit [Fintype ι] in
theorem permModel_add (r r' : MonoidAlgebra K G) :
    permModel f σ (r + r') = permModel f σ r + permModel f σ r' := by
  unfold permModel
  rw [MonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ => by rw [map_zero, zero_smul])
    (fun _ _ _ => by rw [map_add, add_smul])

def permModelHom : MonoidAlgebra K G →+ Matrix ι ι k :=
  AddMonoidHom.mk' (permModel f σ) (permModel_add f σ)

omit [Fintype ι] in
theorem permModel_zero : permModel f σ (0 : MonoidAlgebra K G) = 0 :=
  map_zero (permModelHom f σ)

omit [Fintype ι] in
theorem permModel_sub (r r' : MonoidAlgebra K G) :
    permModel f σ (r - r') = permModel f σ r - permModel f σ r' :=
  map_sub (permModelHom f σ) r r'

omit [Fintype ι] in
theorem permModel_neg (r : MonoidAlgebra K G) : permModel f σ (-r) = -permModel f σ r :=
  map_neg (permModelHom f σ) r

omit [Fintype ι] in
theorem permModel_sum {α : Type*} (s : Finset α) (r : α → MonoidAlgebra K G) :
    permModel f σ (∑ a ∈ s, r a) = ∑ a ∈ s, permModel f σ (r a) :=
  map_sum (permModelHom f σ) r s

omit [Fintype ι] [Group G] in
theorem permModel_single (v : G) (c : K) :
    permModel f σ (MonoidAlgebra.single v c) = f c • pmat k (σ v) := by
  unfold permModel
  rw [MonoidAlgebra.coeff_single]
  exact Finsupp.sum_single_index (by rw [map_zero, zero_smul])

omit [Fintype ι] in
theorem permModel_one (hσ : σ 1 = 1) : permModel f σ (1 : MonoidAlgebra K G) = 1 := by
  rw [MonoidAlgebra.one_def, permModel_single, map_one, one_smul, hσ, pmat_one]

omit [Fintype ι] [Group G] in
theorem permModel_apply (r : MonoidAlgebra K G) (x y : ι) :
    permModel f σ r x y =
      ∑ v ∈ r.coeff.support, f (r.coeff v) * (if σ v y = x then 1 else 0) := by
  rw [permModel_eq, Matrix.sum_apply]
  rfl

theorem rank_pmat_mul_sub_le (v w : G) :
    (pmat k (σ v) * pmat k (σ w) - pmat k (σ (v * w))).rank ≤ defect σ v w := by
  rw [← pmat_mul]
  refine (rank_pmat_sub_le _ _).trans (Finset.card_le_card fun y hy => ?_)
  have h := (Finset.mem_filter.mp hy).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h' => h ?_⟩
  rw [Equiv.Perm.mul_apply]
  exact h'.symm

omit [Group G] in
theorem permModel_mul_eq (r r' : MonoidAlgebra K G) :
    permModel f σ r * permModel f σ r' =
      ∑ v ∈ r.coeff.support, ∑ w ∈ r'.coeff.support,
        (f (r.coeff v) * f (r'.coeff w)) • (pmat k (σ v) * pmat k (σ w)) := by
  rw [permModel_eq, permModel_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [smul_mul_smul_comm]

omit [Fintype ι] in
theorem permModel_mul_eq' (r r' : MonoidAlgebra K G) :
    permModel f σ (r * r') =
      ∑ v ∈ r.coeff.support, ∑ w ∈ r'.coeff.support,
        (f (r.coeff v) * f (r'.coeff w)) • pmat k (σ (v * w)) := by
  rw [MonoidAlgebra.mul_def]
  unfold Finsupp.sum
  rw [permModel_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [permModel_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [permModel_single, map_mul]

theorem rank_permModel_mul_sub_le (r r' : MonoidAlgebra K G) :
    (permModel f σ r * permModel f σ r' - permModel f σ (r * r')).rank ≤
      ∑ v ∈ r.coeff.support, ∑ w ∈ r'.coeff.support, defect σ v w := by
  rw [permModel_mul_eq, permModel_mul_eq', ← Finset.sum_sub_distrib]
  refine (rank_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine (rank_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  rw [← smul_sub]
  exact (rank_smul_le _ _).trans (rank_pmat_mul_sub_le σ v w)

end

end

end B0062
