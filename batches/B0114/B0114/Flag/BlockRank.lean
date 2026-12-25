module

public import B0114.Chain.Triangular
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Kronecker

@[expose] public section

namespace B0114

open Matrix
open scoped Kronecker

variable {K : Type*} [Field K]

def piKronecker {ι : Type*} [Fintype ι] {κ : ι → Type*} (A : (x : ι) → Matrix (κ x) (κ x) K) :
    Matrix ((x : ι) → κ x) ((x : ι) → κ x) K :=
  Matrix.of fun ω' ω => ∏ x, A x (ω' x) (ω x)

theorem piKronecker_apply {ι : Type*} [Fintype ι] {κ : ι → Type*}
    (A : (x : ι) → Matrix (κ x) (κ x) K) (ω' ω : (x : ι) → κ x) :
    piKronecker A ω' ω = ∏ x, A x (ω' x) (ω x) := rfl

section Kronecker

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ι → Type*} [∀ x, Fintype (κ x)]

theorem piKronecker_mul (A B : (x : ι) → Matrix (κ x) (κ x) K) :
    piKronecker A * piKronecker B = piKronecker fun x => A x * B x := by
  ext ω' ω
  simp only [Matrix.mul_apply, piKronecker_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact Finset.sum_congr rfl fun ω'' _ => Finset.prod_mul_distrib.symm

omit [DecidableEq ι] [∀ x, Fintype (κ x)] in
theorem piKronecker_one [∀ x, DecidableEq (κ x)] :
    piKronecker (fun x => (1 : Matrix (κ x) (κ x) K)) = 1 := by
  ext ω' ω
  simp only [piKronecker_apply, Matrix.one_apply]
  by_cases h : ω' = ω
  · subst h
    simp
  · obtain ⟨x, hx⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ x) (ite_eq_right hx)

theorem piKronecker_inv_mul [∀ x, DecidableEq (κ x)] (A : (x : ι) → Matrix (κ x) (κ x) K)
    (hA : ∀ x, IsUnit (A x)) : (piKronecker fun x => (A x)⁻¹) * piKronecker A = 1 := by
  rw [piKronecker_mul, ← piKronecker_one]
  congr 1
  funext x
  exact nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (hA x))

theorem piKronecker_mul_inv [∀ x, DecidableEq (κ x)] (A : (x : ι) → Matrix (κ x) (κ x) K)
    (hA : ∀ x, IsUnit (A x)) : piKronecker A * (piKronecker fun x => (A x)⁻¹) = 1 := by
  rw [piKronecker_mul, ← piKronecker_one]
  congr 1
  funext x
  exact mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (hA x))

theorem inv_piKronecker [∀ x, DecidableEq (κ x)] (A : (x : ι) → Matrix (κ x) (κ x) K)
    (hA : ∀ x, IsUnit (A x)) : (piKronecker A)⁻¹ = piKronecker fun x => (A x)⁻¹ :=
  inv_eq_left_inv (piKronecker_inv_mul A hA)

theorem isUnit_piKronecker [∀ x, DecidableEq (κ x)] (A : (x : ι) → Matrix (κ x) (κ x) K)
    (hA : ∀ x, IsUnit (A x)) : IsUnit (piKronecker A) :=
  ⟨⟨piKronecker A, piKronecker fun x => (A x)⁻¹, piKronecker_mul_inv A hA,
    piKronecker_inv_mul A hA⟩, rfl⟩

end Kronecker

theorem sum_mul_card_le_rank_mul_card {m : ℕ} {b : Fin m → ℕ}
    (M : Matrix (Σ i, Fin (b i)) (Σ i, Fin (b i)) K)
    (hunit : ∀ i, IsUnit (M.submatrix (Sigma.mk i) (Sigma.mk i)))
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (W : Finset Ω) (T : Fin m → Matrix Ω Ω K)
    (hT : ∀ i, IsUnit (T i))
    (hzero : ∀ i j, i < j → (∃ x y, M ⟨i, x⟩ ⟨j, y⟩ ≠ 0) →
      ∀ w ∈ W, ∀ w' ∈ W, ((T i)⁻¹ * T j) w w' = 0) :
    (∑ i, b i) * W.card ≤ M.rank * Fintype.card Ω := by
  classical
  let N : Matrix ((Σ i, Fin (b i)) × W) ((Σ i, Fin (b i)) × W) K :=
    Matrix.of fun p q => M p.1 q.1 * ((T p.1.1)⁻¹ * T q.1.1) p.2 q.2
  obtain ⟨X, Y, hXY⟩ := exists_mul_eq_rank M
  let A : Matrix ((Σ i, Fin (b i)) × W) (Fin M.rank × Ω) K :=
    Matrix.of fun p c => X p.1 c.1 * (T p.1.1)⁻¹ p.2 c.2
  let B : Matrix (Fin M.rank × Ω) ((Σ i, Fin (b i)) × W) K :=
    Matrix.of fun c q => Y c.1 q.1 * T q.1.1 c.2 q.2
  have hNAB : N = A * B := by
    ext p q
    have hpq : M p.1 q.1 = (X * Y) p.1 q.1 := by rw [← hXY]
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    change M p.1 q.1 * ((T p.1.1)⁻¹ * T q.1.1) (p.2 : Ω) (q.2 : Ω) =
      ∑ c, ∑ ω, (X p.1 c * (T p.1.1)⁻¹ (p.2 : Ω) ω) * (Y c q.1 * T q.1.1 ω (q.2 : Ω))
    rw [hpq, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    ring
  have hrank : N.rank ≤ M.rank * Fintype.card Ω := by
    rw [hNAB]
    refine (rank_mul_le_left A B).trans ((rank_le_card_width A).trans ?_)
    rw [Fintype.card_prod, Fintype.card_fin]
  let f : (Σ i, Fin (b i)) × W → (Fin m)ᵒᵈ := fun p => OrderDual.toDual p.1.1
  have hdetT : ∀ i, IsUnit (T i).det := fun i => (isUnit_iff_isUnit_det _).mp (hT i)
  have hTT : ∀ i, (T i)⁻¹ * T i = 1 := fun i => nonsing_inv_mul _ (hdetT i)
  have hdet : N.det ≠ 0 := by
    refine det_ne_zero_of_blockTriangular N f (fun p q h => ?_) (fun p => ?_)
    · have hlt : p.1.1 < q.1.1 := OrderDual.toDual_lt_toDual.mp h
      by_cases hne : ∃ x y, M ⟨p.1.1, x⟩ ⟨q.1.1, y⟩ ≠ 0
      · have := hzero _ _ hlt hne p.2 p.2.2 q.2 q.2.2
        simp only [N, Matrix.of_apply, this, mul_zero]
      · simp only [not_exists, not_not] at hne
        have := hne p.1.2 q.1.2
        simp only [N, Matrix.of_apply]
        rw [show M p.1 q.1 = 0 from this, zero_mul]
    · obtain ⟨⟨i, u⟩, w⟩ := p
      let e : {z // f z = f (⟨i, u⟩, w)} ≃ Fin (b i) × W :=
        { toFun := fun z => (Fin.cast (congrArg b (OrderDual.toDual_inj.mp z.2)) z.1.1.2, z.1.2)
          invFun := fun q => ⟨(⟨i, q.1⟩, q.2), rfl⟩
          left_inv := fun z => by
            obtain ⟨⟨⟨j, u'⟩, w'⟩, hz⟩ := z
            have hj : i = j := (OrderDual.toDual_inj.mp hz).symm
            subst hj
            rfl
          right_inv := fun q => rfl }
      have hblock : N.toSquareBlock f (f (⟨i, u⟩, w)) =
          ((M.submatrix (Sigma.mk i) (Sigma.mk i)) ⊗ₖ (1 : Matrix W W K)).submatrix e e := by
        ext z z'
        obtain ⟨⟨⟨j, u'⟩, w'⟩, hz⟩ := z
        obtain ⟨⟨⟨j', u''⟩, w''⟩, hz'⟩ := z'
        have h1 : i = j := (OrderDual.toDual_inj.mp hz).symm
        have h2 : j = j' := ((OrderDual.toDual_inj.mp hz').trans h1).symm
        subst h1 h2
        change M ⟨i, u'⟩ ⟨i, u''⟩ * ((T i)⁻¹ * T i) (w' : Ω) (w'' : Ω) =
          M ⟨i, u'⟩ ⟨i, u''⟩ * (1 : Matrix W W K) w' w''
        rw [hTT]
        by_cases hw : w' = w''
        · subst hw
          rw [Matrix.one_apply_eq, Matrix.one_apply_eq]
        · rw [Matrix.one_apply_ne hw, Matrix.one_apply_ne (Subtype.coe_injective.ne hw)]
      rw [hblock, det_submatrix_equiv_self, det_kronecker, det_one, one_pow, mul_one]
      exact pow_ne_zero _ ((isUnit_iff_isUnit_det _).mp (hunit i)).ne_zero
  have hcard : Fintype.card ((Σ i, Fin (b i)) × W) = (∑ i, b i) * W.card := by
    rw [Fintype.card_prod, Fintype.card_sigma, Fintype.card_coe]
    simp
  rw [← hcard, ← rank_of_det_ne_zero hdet]
  exact hrank

end B0114
