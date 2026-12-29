module

public import B0183.LinearAlgebra.TriangularRank
public import B0183.ProP.Augmentation
public import B0183.ProP.CharacteristicBound
public import B0183.ProP.QuotientEvaluation

@[expose] public section

open B0176

noncomputable section

namespace B0183

open MonoidAlgebra

universe u v w z

variable {k : Type u} [Field k] {D : Type w} [DivisionRing D] [Algebra k D]
  {V : Type z} [AddCommGroup V] [Module D V]

variable (D V) in
def scalarEnd (c : k) : V →ₗ[D] V where
  toFun x := algebraMap k D c • x
  map_add' := smul_add _
  map_smul' d x := by
    rw [RingHom.id_apply, smul_smul, smul_smul, Algebra.commutes]

theorem scalarEnd_apply (c : k) (x : V) : scalarEnd D V c x = algebraMap k D c • x := rfl

def scalarMatrixMap {ι κ : Type*} [Fintype κ] (B : Matrix ι κ k) : (κ → V) →ₗ[D] (ι → V) :=
  LinearMap.pi fun i => ∑ j, scalarEnd D V (B i j) ∘ₗ LinearMap.proj (R := D) j

theorem scalarMatrixMap_apply {ι κ : Type*} [Fintype κ] (B : Matrix ι κ k) (x : κ → V) (i : ι) :
    scalarMatrixMap (D := D) B x i = ∑ j, algebraMap k D (B i j) • x j := by
  simp [scalarMatrixMap, scalarEnd_apply]

theorem scalarMatrixMap_mul {ι κ μ : Type*} [Fintype κ] [Fintype μ] (P : Matrix ι κ k)
    (Q : Matrix κ μ k) :
    scalarMatrixMap (V := V) (D := D) (P * Q) = scalarMatrixMap P ∘ₗ scalarMatrixMap Q := by
  ext x i
  simp only [LinearMap.comp_apply, scalarMatrixMap_apply, Matrix.mul_apply, map_sum, map_mul,
    Finset.smul_sum, Finset.sum_smul, smul_smul]
  exact Finset.sum_comm

theorem finrank_range_scalarMatrixMap_le [FiniteDimensional D V] {ι κ : Type*} [Fintype ι]
    [Fintype κ] (B : Matrix ι κ k) :
    Module.finrank D (LinearMap.range (scalarMatrixMap (V := V) (D := D) B)) ≤
      B.rank * Module.finrank D V := by
  obtain ⟨P, Q, hPQ⟩ := exists_eq_mul_of_rank B
  have h : scalarMatrixMap (V := V) (D := D) B = scalarMatrixMap P ∘ₗ scalarMatrixMap Q := by
    rw [← scalarMatrixMap_mul, ← hPQ]
  rw [h]
  refine (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans
    ((LinearMap.finrank_range_le _).trans ?_)
  rw [Module.finrank_pi_fintype]
  simp

variable {C : Type v} [Group C] [Fintype C] (ρ : C →* Module.End D V) {a c : ℕ}

def modelMap (A : Matrix (Fin a) (Fin c) (MonoidAlgebra k C)) : (Fin c → V) →ₗ[D] (Fin a → V) :=
  LinearMap.pi fun i => ∑ j, ∑ g : C,
    scalarEnd D V ((A i j).coeff g) ∘ₗ ρ g ∘ₗ LinearMap.proj (R := D) j

theorem modelMap_apply (A : Matrix (Fin a) (Fin c) (MonoidAlgebra k C)) (x : Fin c → V)
    (i : Fin a) :
    modelMap ρ A x i = ∑ j, ∑ g : C, algebraMap k D ((A i j).coeff g) • ρ g (x j) := by
  simp [modelMap, scalarEnd_apply]

def diagonalMap (A : Matrix (Fin a) (Fin c) (MonoidAlgebra k C)) :
    (Fin c × C → V) →ₗ[D] (Fin a × C → V) :=
  LinearMap.pi fun q => ∑ j, ∑ g : C,
    scalarEnd D V ((A q.1 j).coeff g) ∘ₗ ρ g ∘ₗ LinearMap.proj (R := D) (j, g⁻¹ * q.2)

theorem diagonalMap_apply (A : Matrix (Fin a) (Fin c) (MonoidAlgebra k C)) (x : Fin c × C → V)
    (q : Fin a × C) :
    diagonalMap ρ A x q =
      ∑ j, ∑ g : C, algebraMap k D ((A q.1 j).coeff g) • ρ g (x (j, g⁻¹ * q.2)) := by
  simp [diagonalMap, scalarEnd_apply]

def twistMap (ι : Type*) : (ι × C → V) →ₗ[D] (ι × C → V) :=
  LinearMap.pi fun q => ρ q.2 ∘ₗ LinearMap.proj (R := D) q

theorem diagonalMap_eq (A : Matrix (Fin a) (Fin c) (MonoidAlgebra k C)) (x : Fin c × C → V) :
    diagonalMap ρ A x =
      twistMap ρ (Fin a) (scalarMatrixMap (D := D) (regularMatrix A) fun q => ρ q.2⁻¹ (x q)) := by
  funext q
  rw [diagonalMap_apply]
  simp only [twistMap, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    scalarMatrixMap_apply, map_sum, map_smul, Fintype.sum_prod_type, regularMatrix,
    Matrix.of_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hρ : ∀ (y z : C) (v : V), ρ y (ρ z v) = ρ (y * z) v := fun y z v => by
    rw [map_mul]
    rfl
  refine Fintype.sum_equiv ((Equiv.inv C).trans (Equiv.mulRight q.2)) _ _ fun g => ?_
  have e1 : q.2 * (g⁻¹ * q.2)⁻¹ = g := by group
  simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulRight]
  rw [hρ, e1]

theorem finrank_range_diagonalMap_le [FiniteDimensional D V]
    (A : Matrix (Fin a) (Fin c) (MonoidAlgebra k C)) :
    Module.finrank D (LinearMap.range (diagonalMap ρ A)) ≤
      (regularMatrix A).rank * Module.finrank D V := by
  have hle : LinearMap.range (diagonalMap ρ A) ≤
      (LinearMap.range (scalarMatrixMap (V := V) (D := D) (regularMatrix A))).map
        (twistMap ρ (Fin a)) := by
    rintro _ ⟨x, rfl⟩
    rw [diagonalMap_eq]
    exact Submodule.mem_map_of_mem (LinearMap.mem_range_self _ _)
  exact (Submodule.finrank_mono hle).trans
    ((Submodule.finrank_map_le _ _).trans (finrank_range_scalarMatrixMap_le _))

theorem eq_sum_univ_smul_single (x : MonoidAlgebra k C) :
    x = ∑ h, x.coeff h • single h (1 : k) := by
  conv_lhs => rw [eq_sum_smul_single x]
  exact Finset.sum_subset (Finset.subset_univ _) fun h _ hh => by
    rw [Finsupp.notMem_support_iff.mp hh, zero_smul]

omit [Fintype C] in
theorem exists_triangular_basis_monoidAlgebra [Finite C] (p : ℕ) [Fact p.Prime] [CharP k p]
    (hC : IsPGroup p C) :
    ∃ φ : Module.Basis (Fin (Nat.card C)) k (MonoidAlgebra k C), ∀ (g : C) (j l : Fin _),
      l ≤ j → φ.coord l (single g 1 * φ j) = if l = j then 1 else 0 := by
  have : FiniteDimensional k (MonoidAlgebra k C) :=
    Module.Finite.equiv (MonoidAlgebra.coeffLinearEquiv k).symm
  have : Fintype C := Fintype.ofFinite C
  have hdim : Module.finrank k (MonoidAlgebra k C) = Nat.card C := by
    rw [(MonoidAlgebra.coeffLinearEquiv k).finrank_eq, Module.finrank_finsupp_self,
      Nat.card_eq_fintype_card]
  let s : C → MonoidAlgebra k C →ₗ[k] MonoidAlgebra k C :=
    fun g => LinearMap.mulLeft k (single g 1 - 1)
  have hmul : ∀ l : List C, (l.map s).prod =
      LinearMap.mulLeft k ((l.map fun g => single g (1 : k) - 1).prod) := by
    intro l
    induction l with
    | nil => ext; simp
    | cons g l ih =>
      rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons,
        LinearMap.mulLeft_mul]
      rfl
  have hs : ∀ l : List C, l.length = Nat.card C → (l.map s).prod = 0 := by
    intro l hl
    rw [hmul, prod_single_sub_one_eq_zero p (Nat.card C) C rfl hC l hl.ge,
      LinearMap.mulLeft_zero_eq_zero]
  obtain ⟨φ, hφ⟩ := exists_triangular_basis (k := k) (Nat.card C) (Nat.card C)
    (MonoidAlgebra k C) s hs hdim
  refine ⟨φ, fun g j l hlj => ?_⟩
  have h1 : single g 1 * φ j = φ j + s g (φ j) := by
    simp [s, sub_mul]
  rw [h1, map_add, hφ g j l hlj, add_zero, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply]
  simp [eq_comm]

theorem card_mul_finrank_range_modelMap_le (p : ℕ) [Fact p.Prime] [CharP k p]
    (hC : IsPGroup p C) [FiniteDimensional D V] (A : Matrix (Fin a) (Fin c) (MonoidAlgebra k C)) :
    Fintype.card C * Module.finrank D (LinearMap.range (modelMap ρ A)) ≤
      (regularMatrix A).rank * Module.finrank D V := by
  classical
  obtain ⟨φ, hφ⟩ := exists_triangular_basis_monoidAlgebra (k := k) p hC
  let E : (Fin (Nat.card C) → Fin c → V) →ₗ[D] (Fin c × C → V) := LinearMap.pi fun q =>
    ∑ l, scalarEnd D V ((φ l).coeff q.2) ∘ₗ LinearMap.proj (R := D) q.1 ∘ₗ LinearMap.proj (R := D) l
  have hE : ∀ y q, E y q = ∑ l, algebraMap k D ((φ l).coeff q.2) • y l q.1 := by
    intro y q
    simp [E, scalarEnd_apply]
  let π : Fin (Nat.card C) → (Fin a × C → V) →ₗ[D] (Fin a → V) := fun l => LinearMap.pi fun i =>
    ∑ h : C, scalarEnd D V (φ.coord l (single h 1)) ∘ₗ LinearMap.proj (R := D) (i, h)
  have hπ : ∀ l w i, π l w i = ∑ h : C, algebraMap k D (φ.coord l (single h 1)) • w (i, h) := by
    intro l w i
    simp [π, scalarEnd_apply]
  have hc : ∀ (l l' : Fin (Nat.card C)) (g : C), φ.coord l (single g 1 * φ l') =
      ∑ h : C, (φ l').coeff (g⁻¹ * h) * φ.coord l (single h 1) := by
    intro l l' g
    conv_lhs => rw [eq_sum_univ_smul_single (single g 1 * φ l')]
    rw [map_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [map_smul, coeff_single_mul_apply, one_mul, smul_eq_mul]
  have key : ∀ l y i, π l (diagonalMap ρ A (E y)) i = ∑ j, ∑ g : C, ∑ l',
      algebraMap k D ((A i j).coeff g * φ.coord l (single g 1 * φ l')) • ρ g (y l' j) := by
    intro l y i
    rw [hπ]
    simp only [diagonalMap_apply, hE, map_sum, map_smul, Finset.smul_sum, smul_smul, ← map_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [hc, Finset.mul_sum, map_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun h _ => ?_
    congr 2
    ring
  have hlow : ∀ l y, (∀ i ≤ l, y i = 0) → π l ((diagonalMap ρ A ∘ₗ E) y) = 0 := by
    intro l y hy
    funext i
    rw [LinearMap.comp_apply, key]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun g _ =>
      Finset.sum_eq_zero fun l' _ => ?_
    rcases le_or_gt l' l with h | h
    · rw [hy l' h, Pi.zero_apply, map_zero, smul_zero]
    · rw [hφ g l' l h.le, ite_eq_right (ne_of_lt h), mul_zero, map_zero,
        zero_smul]
  have hdiag : ∀ l m, π l ((diagonalMap ρ A ∘ₗ E) (Pi.single l m)) = modelMap ρ A m := by
    intro l m
    funext i
    rw [LinearMap.comp_apply, key, modelMap_apply]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.sum_eq_single l]
    · rw [hφ g l l le_rfl, ite_eq_left rfl, mul_one, Pi.single_eq_same]
    · intro l' _ hl'
      rw [Pi.single_eq_of_ne hl', Pi.zero_apply, map_zero, smul_zero]
    · simp
  have h1 := mul_finrank_range_le_of_triangular (Nat.card C) (diagonalMap ρ A ∘ₗ E) π (modelMap ρ A)
    hlow hdiag
  have h2 := h1.trans ((Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans
    (finrank_range_diagonalMap_le ρ A))
  rwa [Nat.card_eq_fintype_card] at h2

end B0183
