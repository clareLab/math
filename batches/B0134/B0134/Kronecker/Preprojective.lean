module

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.StdBasis
public import B0134.Kronecker.BlockMatrix

@[expose] public section

namespace B0134

open Module Matrix
open scoped Kronecker

universe u

noncomputable section

variable {K : Type u} [Field K]

def arrowFirst : Matrix (Fin 5) (Fin 5) K :=
  !![0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 0, 0, 0]

def arrowSecond : Matrix (Fin 5) (Fin 5) K :=
  !![0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 1, 0, 0, 0, 0; 0, 1, 0, 0, 0]

def socleProjection : Matrix (Fin 3) (Fin 5) K :=
  !![0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1]

def topProjection : Matrix (Fin 2) (Fin 5) K :=
  !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0]

def arrowFirstTop : Matrix (Fin 5) (Fin 2) K :=
  !![0, 0; 0, 0; 1, 0; 0, 1; 0, 0]

def arrowSecondTop : Matrix (Fin 5) (Fin 2) K :=
  !![0, 0; 0, 0; 0, 0; 1, 0; 0, 1]

def leftSection : Fin 3 → Matrix (Fin 5) (Fin 3) K :=
  ![!![1, 0, 0; 0, 1, 0; 0, 0, 0; 0, 0, 0; 0, 0, 0],
    !![0, 0, 0; 0, 0, 1; 0, 0, 0; 0, 0, 0; 0, 0, 0],
    !![0, 0, -1; 0, 0, 0; 0, 0, 0; 0, 0, 0; 0, 0, 0]]

def rightSection : Fin 3 → Matrix (Fin 5) (Fin 3) K :=
  ![!![0, 0, 0; -1, 0, 0; 0, 0, 0; 0, 0, 0; 0, 0, 0],
    !![1, 0, 0; 0, 0, 0; 0, 0, 0; 0, 0, 0; 0, 0, 0],
    !![0, 1, 0; 0, 0, 1; 0, 0, 0; 0, 0, 0; 0, 0, 0]]

theorem arrowFirst_mul_arrowFirst : arrowFirst * arrowFirst = (0 : Matrix (Fin 5) (Fin 5) K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [arrowFirst, Matrix.mul_apply, Fin.sum_univ_succ]

theorem arrowFirst_mul_arrowSecond :
    arrowFirst * arrowSecond = (0 : Matrix (Fin 5) (Fin 5) K) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [arrowFirst, arrowSecond, Matrix.mul_apply, Fin.sum_univ_succ]

theorem arrowSecond_mul_arrowSecond :
    arrowSecond * arrowSecond = (0 : Matrix (Fin 5) (Fin 5) K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [arrowSecond, Matrix.mul_apply, Fin.sum_univ_succ]

theorem arrowFirstTop_mul_topProjection :
    arrowFirstTop * topProjection = (arrowFirst : Matrix (Fin 5) (Fin 5) K) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [arrowFirstTop, topProjection, arrowFirst, Matrix.mul_apply, Fin.sum_univ_succ]

theorem arrowSecondTop_mul_topProjection :
    arrowSecondTop * topProjection = (arrowSecond : Matrix (Fin 5) (Fin 5) K) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [arrowSecondTop, topProjection, arrowSecond, Matrix.mul_apply, Fin.sum_univ_succ]

theorem socleProjection_mul_leftSection_zero :
    socleProjection * (arrowFirst * leftSection 0 + arrowSecond * leftSection 1) =
      (1 : Matrix (Fin 3) (Fin 3) K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [socleProjection, arrowFirst, arrowSecond, leftSection,
    Matrix.mul_apply, Fin.sum_univ_succ]

theorem socleProjection_mul_rightSection_zero :
    socleProjection * (arrowFirst * rightSection 0 + arrowSecond * rightSection 1) =
      (0 : Matrix (Fin 3) (Fin 3) K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [socleProjection, arrowFirst, arrowSecond, rightSection,
    Matrix.mul_apply, Fin.sum_univ_succ]

theorem socleProjection_mul_leftSection_one :
    socleProjection * (arrowFirst * leftSection 1 + arrowSecond * leftSection 2) =
      (0 : Matrix (Fin 3) (Fin 3) K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [socleProjection, arrowFirst, arrowSecond, leftSection,
    Matrix.mul_apply, Fin.sum_univ_succ]

theorem socleProjection_mul_rightSection_one :
    socleProjection * (arrowFirst * rightSection 1 + arrowSecond * rightSection 2) =
      (1 : Matrix (Fin 3) (Fin 3) K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [socleProjection, arrowFirst, arrowSecond, rightSection,
    Matrix.mul_apply, Fin.sum_univ_succ]

variable {m : ℕ}

theorem one_kronecker_mul_one_kronecker {α β γ : Type*} [Fintype β] (A : Matrix α β K)
    (B : Matrix β γ K) :
    (1 : Matrix (Fin m) (Fin m) K) ⊗ₖ A * (1 : Matrix (Fin m) (Fin m) K) ⊗ₖ B =
      (1 : Matrix (Fin m) (Fin m) K) ⊗ₖ (A * B) := by
  rw [← mul_kronecker_mul, Matrix.one_mul]

theorem one_kronecker_add {α β : Type*} (A B : Matrix α β K) :
    (1 : Matrix (Fin m) (Fin m) K) ⊗ₖ A + (1 : Matrix (Fin m) (Fin m) K) ⊗ₖ B =
      (1 : Matrix (Fin m) (Fin m) K) ⊗ₖ (A + B) :=
  (kronecker_add _ _ _).symm

theorem fromCols_add_fromCols {α β γ : Type*} (A C : Matrix α β K) (B D : Matrix α γ K) :
    fromCols A B + fromCols C D = fromCols (A + C) (B + D) := by
  ext _ (_ | _) <;> simp

theorem card_le_rank_of_mul_mul_eq_one {α β δ : Type*} [Fintype α] [Fintype β] [Fintype δ]
    [DecidableEq δ] (A : Matrix δ α K) (M : Matrix α β K) (B : Matrix β δ K)
    (h : A * (M * B) = 1) : Fintype.card δ ≤ M.rank := by
  have h₁ := (rank_mul_le_right A (M * B)).trans (rank_mul_le_left M B)
  rwa [h, rank_one] at h₁

theorem kronecker_arrow_mul_eq_zero :
    (1 : Matrix (Fin m) (Fin m) K) ⊗ₖ arrowFirst *
        (1 : Matrix (Fin m) (Fin m) K) ⊗ₖ arrowFirst = 0 ∧
      (1 : Matrix (Fin m) (Fin m) K) ⊗ₖ arrowFirst *
        (1 : Matrix (Fin m) (Fin m) K) ⊗ₖ arrowSecond = 0 ∧
      (1 : Matrix (Fin m) (Fin m) K) ⊗ₖ arrowSecond *
        (1 : Matrix (Fin m) (Fin m) K) ⊗ₖ arrowSecond = 0 := by
  simp only [one_kronecker_mul_one_kronecker, arrowFirst_mul_arrowFirst, arrowFirst_mul_arrowSecond,
    arrowSecond_mul_arrowSecond, kronecker_zero, and_self]

theorem rank_fromRows_kronecker_le :
    (fromRows ((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ arrowFirst)
      ((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ arrowSecond)).rank ≤ m * 2 := by
  have e : fromRows ((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ arrowFirst)
      ((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ arrowSecond) =
      fromRows ((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ arrowFirstTop)
        ((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ arrowSecondTop) *
        (1 : Matrix (Fin m) (Fin m) K) ⊗ₖ topProjection := by
    rw [fromRows_mul, one_kronecker_mul_one_kronecker, one_kronecker_mul_one_kronecker,
      arrowFirstTop_mul_topProjection, arrowSecondTop_mul_topProjection]
  rw [e]
  refine (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans ?_)
  simp

theorem rank_fromCols_kronecker_ge :
    m * 3 ≤ (fromCols ((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ arrowFirst)
      ((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ arrowSecond)).rank := by
  have h := card_le_rank_of_mul_mul_eq_one ((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ socleProjection)
    (fromCols ((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ arrowFirst)
      ((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ arrowSecond))
    (fromRows ((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ leftSection 0)
      ((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ leftSection 1)) (by
      rw [fromCols_mul_fromRows, one_kronecker_mul_one_kronecker, one_kronecker_mul_one_kronecker,
        one_kronecker_add, one_kronecker_mul_one_kronecker, socleProjection_mul_leftSection_zero,
        one_kronecker_one])
  simpa using h

theorem rank_toeplitz_kronecker_ge :
    m * 3 + m * 3 ≤ (fromRows
      (fromCols (fromCols ((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ arrowFirst)
        ((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ arrowSecond)) 0)
      (fromCols (fromCols 0 ((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ arrowFirst))
        ((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ arrowSecond))).rank := by
  have h := card_le_rank_of_mul_mul_eq_one
    (fromRows (fromCols ((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ socleProjection) 0)
      (fromCols 0 ((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ socleProjection)))
    (fromRows
      (fromCols (fromCols ((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ arrowFirst)
        ((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ arrowSecond)) 0)
      (fromCols (fromCols 0 ((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ arrowFirst))
        ((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ arrowSecond)))
    (fromRows (fromRows
      (fromCols ((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ leftSection 0)
        ((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ rightSection 0))
      (fromCols ((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ leftSection 1)
        ((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ rightSection 1)))
      (fromCols ((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ leftSection 2)
        ((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ rightSection 2))) (by
      simp only [fromRows_mul, fromCols_mul_fromRows, Matrix.zero_mul, add_zero, zero_add,
        mul_fromCols, one_kronecker_mul_one_kronecker, fromCols_add_fromCols, one_kronecker_add,
        socleProjection_mul_leftSection_zero, socleProjection_mul_rightSection_zero,
        socleProjection_mul_leftSection_one, socleProjection_mul_rightSection_one,
        one_kronecker_one, kronecker_zero]
      rw [fromRows_fromCols_eq_fromBlocks, fromBlocks_one])
  simpa using h

theorem preprojective_bounds (a y z : Matrix (Fin m × Fin 5) (Fin m × Fin 5) K)
    (hay : a * y = y * a) (haz : a * z = z * a) (hyz : y * z = z * y) (k : ℕ)
    (C : Fin k → Submodule K (Fin m × Fin 5 → K)) (hC : iSupIndep C) :
    ((∀ i, Statements.IsCyclicSubmodule a y z (C i)) →
      10 * finrank K ↥(⨆ i, C i) ≤ 45 * m + 25 *
        ((y - (1 : Matrix (Fin m) (Fin m) K) ⊗ₖ arrowFirst).rank +
          (z - (1 : Matrix (Fin m) (Fin m) K) ⊗ₖ arrowSecond).rank)) ∧
    ((∀ i, Statements.IsCocyclicSubmodule a y z (C i)) →
      10 * finrank K ↥(⨆ i, C i) ≤ 45 * m + 40 *
        ((y - (1 : Matrix (Fin m) (Fin m) K) ⊗ₖ arrowFirst).rank +
          (z - (1 : Matrix (Fin m) (Fin m) K) ⊗ₖ arrowSecond).rank)) := by
  obtain ⟨h₁, h₂, h₃⟩ := kronecker_arrow_mul_eq_zero (K := K) (m := m)
  have hD := square_zero_decomposition_bound K (Fin m × Fin 5) _ _ a y z h₁ h₂ h₃ hay haz hyz k
    C hC
  have hT := rank_toeplitz_kronecker_ge (K := K) (m := m)
  have hc := rank_fromCols_kronecker_ge (K := K) (m := m)
  have hr := rank_fromRows_kronecker_le (K := K) (m := m)
  simp only [Fintype.card_prod, Fintype.card_fin] at hD
  push_cast at hD
  refine ⟨fun hcyc => ?_, fun hcoc => ?_⟩
  · have := (hD.1 hcyc).1
    omega
  · have := hD.2 hcoc
    omega

def evenIndex {h : ℕ} (p : Fin h) : Fin (h + h) :=
  ⟨2 * p, by omega⟩

def oddIndex {h : ℕ} (p : Fin h) : Fin (h + h) :=
  ⟨2 * p + 1, by omega⟩

theorem evenIndex_inj {h : ℕ} {p q : Fin h} : evenIndex p = evenIndex q ↔ p = q := by
  simp only [evenIndex, Fin.ext_iff]
  omega

theorem oddIndex_inj {h : ℕ} {p q : Fin h} : oddIndex p = oddIndex q ↔ p = q := by
  simp only [oddIndex, Fin.ext_iff]
  omega

theorem evenIndex_ne_oddIndex {h : ℕ} (p q : Fin h) : evenIndex p ≠ oddIndex q := by
  simp only [evenIndex, oddIndex, ne_eq, Fin.ext_iff]
  omega

theorem oddIndex_ne_evenIndex {h : ℕ} (p q : Fin h) : oddIndex p ≠ evenIndex q :=
  (evenIndex_ne_oddIndex q p).symm

def generator {h : ℕ} (t : Fin h × Fin 3) : Fin (h + h) × Fin 5 → K :=
  ![Pi.single (evenIndex t.1, 0) 1,
    Pi.single (evenIndex t.1, 1) 1 + Pi.single (oddIndex t.1, 0) 1,
    Pi.single (oddIndex t.1, 1) 1] t.2

def cyclicFamily {h : ℕ} (s : (Fin h × Fin 3) × Fin 3) : Fin (h + h) × Fin 5 → K :=
  ![generator s.1, ((1 : Matrix (Fin (h + h)) (Fin (h + h)) K) ⊗ₖ arrowFirst) *ᵥ generator s.1,
    ((1 : Matrix (Fin (h + h)) (Fin (h + h)) K) ⊗ₖ arrowSecond) *ᵥ generator s.1] s.2

def coordinate {ι : Type*} (i : ι) : Module.Dual K (ι → K) :=
  LinearMap.proj i

theorem coordinate_apply {ι : Type*} (i : ι) (v : ι → K) : coordinate i v = v i :=
  rfl

def coordinateFunctional {h : ℕ} (t : (Fin h × Fin 3) × Fin 3) :
    Module.Dual K (Fin (h + h) × Fin 5 → K) :=
  ![![coordinate (evenIndex t.1.1, 0), coordinate (evenIndex t.1.1, 2),
      coordinate (evenIndex t.1.1, 3) - coordinate (oddIndex t.1.1, 2)],
    ![coordinate (evenIndex t.1.1, 1), coordinate (oddIndex t.1.1, 2),
      coordinate (evenIndex t.1.1, 4)],
    ![coordinate (oddIndex t.1.1, 1),
      coordinate (oddIndex t.1.1, 3) - coordinate (evenIndex t.1.1, 4),
      coordinate (oddIndex t.1.1, 4)]] t.1.2 t.2

theorem coordinateFunctional_cyclicFamily {h : ℕ} (s t : (Fin h × Fin 3) × Fin 3) :
    coordinateFunctional t (cyclicFamily s) =
      (Pi.single s 1 : (Fin h × Fin 3) × Fin 3 → K) t := by
  obtain ⟨⟨p', i'⟩, j'⟩ := s
  obtain ⟨⟨p, i⟩, j⟩ := t
  by_cases hp : p' = p
  · subst hp
    fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
      simp [coordinateFunctional, cyclicFamily, generator, mulVec_add, coordinate_apply,
        evenIndex_ne_oddIndex, oddIndex_ne_evenIndex, arrowFirst, arrowSecond]
  · fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
      simp [coordinateFunctional, cyclicFamily, generator, mulVec_add, coordinate_apply,
        evenIndex_inj, oddIndex_inj, evenIndex_ne_oddIndex, oddIndex_ne_evenIndex, Ne.symm hp]

theorem linearIndependent_cyclicFamily {h : ℕ} :
    LinearIndependent K (cyclicFamily (K := K) (h := h)) := by
  refine LinearIndependent.of_comp (LinearMap.pi coordinateFunctional) ?_
  have e : (LinearMap.pi coordinateFunctional) ∘ cyclicFamily (K := K) (h := h) =
      ⇑(Pi.basisFun K ((Fin h × Fin 3) × Fin 3)) := by
    funext s
    rw [Function.comp_apply, Pi.basisFun_apply]
    funext t
    exact coordinateFunctional_cyclicFamily s t
  rw [e]
  exact (Pi.basisFun K _).linearIndependent

theorem pow_mul_pow_eq_zero {R : Type*} [MonoidWithZero R] {y z : R} (hyy : y * y = 0)
    (hyz : y * z = 0) (hzz : z * z = 0) : ∀ j k : ℕ, 2 ≤ j + k → y ^ j * z ^ k = 0
  | j + 2, k, _ => by rw [pow_add, pow_two, hyy, mul_zero, zero_mul]
  | 1, k + 1, _ => by rw [pow_one, pow_succ', ← mul_assoc, hyz, zero_mul]
  | 0, k + 2, _ => by rw [pow_zero, one_mul, pow_add, pow_two, hzz, mul_zero]
  | 1, 0, h => by omega
  | 0, 1, h => by omega
  | 0, 0, h => by omega

def cyclicBlock {h : ℕ} (t : Fin h × Fin 3) : Submodule K (Fin (h + h) × Fin 5 → K) :=
  Submodule.span K (Set.range fun j : Fin 3 => cyclicFamily (t, j))

theorem cyclicBlock_eq {h : ℕ} (t : Fin h × Fin 3) :
    cyclicBlock t = Submodule.span K (Set.range fun e : ℕ × ℕ × ℕ =>
      ((0 : Matrix (Fin (h + h) × Fin 5) (Fin (h + h) × Fin 5) K) ^ e.1 *
        ((1 : Matrix (Fin (h + h)) (Fin (h + h)) K) ⊗ₖ arrowFirst) ^ e.2.1 *
        ((1 : Matrix (Fin (h + h)) (Fin (h + h)) K) ⊗ₖ arrowSecond) ^ e.2.2) *ᵥ generator t) := by
  obtain ⟨h₁, h₂, h₃⟩ := kronecker_arrow_mul_eq_zero (K := K) (m := h + h)
  apply le_antisymm
  · rw [cyclicBlock, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    fin_cases j
    · exact Submodule.subset_span ⟨(0, 0, 0), by simp [cyclicFamily]⟩
    · exact Submodule.subset_span ⟨(0, 1, 0), by simp [cyclicFamily]⟩
    · exact Submodule.subset_span ⟨(0, 0, 1), by simp [cyclicFamily]⟩
  · rw [Submodule.span_le]
    rintro _ ⟨⟨i, j, k⟩, rfl⟩
    dsimp only
    by_cases hi : i = 0
    · subst hi
      by_cases hjk : 2 ≤ j + k
      · rw [mul_assoc, pow_mul_pow_eq_zero h₁ h₂ h₃ j k hjk, mul_zero, zero_mulVec]
        exact Submodule.zero_mem _
      · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
            (j = 0 ∧ k = 0) ∨ (j = 1 ∧ k = 0) ∨ (j = 0 ∧ k = 1) := by omega
        · exact Submodule.subset_span ⟨0, by simp [cyclicFamily]⟩
        · exact Submodule.subset_span ⟨1, by simp [cyclicFamily]⟩
        · exact Submodule.subset_span ⟨2, by simp [cyclicFamily]⟩
    · rw [zero_pow hi, zero_mul, zero_mul, zero_mulVec]
      exact Submodule.zero_mem _

theorem cyclicBlock_eq_span_image {h : ℕ} (t : Fin h × Fin 3) :
    cyclicBlock t = Submodule.span K (cyclicFamily '' {s | s.1 = t}) := by
  rw [cyclicBlock]
  congr 1
  ext x
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨(t, j), rfl, rfl⟩
  · rintro ⟨⟨t', j⟩, hs, rfl⟩
    simp only [Set.mem_ofPred_eq] at hs
    subst hs
    exact ⟨j, rfl⟩

theorem iSupIndep_cyclicBlock {h : ℕ} : iSupIndep (cyclicBlock (K := K) (h := h)) := by
  rw [iSupIndep_def]
  intro t
  rw [cyclicBlock_eq_span_image]
  refine (linearIndependent_cyclicFamily.disjoint_span_image (s := {s | s.1 = t})
    (t := {s | s.1 ≠ t}) (Set.disjoint_left.2 fun _ h₁ h₂ => h₂ h₁)).mono_right ?_
  refine iSup₂_le fun t' ht' => ?_
  rw [cyclicBlock_eq_span_image]
  refine Submodule.span_mono (Set.image_mono fun s (hs : s.1 = t') => ?_)
  show s.1 ≠ t
  rw [hs]
  exact ht'

theorem iSup_cyclicBlock {h : ℕ} :
    ⨆ t, cyclicBlock t = Submodule.span K (Set.range (cyclicFamily (K := K) (h := h))) := by
  simp only [cyclicBlock]
  rw [← Submodule.span_iUnion]
  congr 1
  ext x
  simp [Prod.exists]

theorem preprojective_attainment (m : ℕ) (hm : Even m) :
    ∃ (k : ℕ) (C : Fin k → Submodule K (Fin m × Fin 5 → K)), iSupIndep C ∧
      (∀ i, Statements.IsCyclicSubmodule 0 ((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ arrowFirst)
        ((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ arrowSecond) (C i)) ∧
      2 * finrank K ↥(⨆ i, C i) = 9 * m := by
  obtain ⟨h, rfl⟩ := hm
  refine ⟨h * 3, fun i => cyclicBlock (finProdFinEquiv.symm i),
    iSupIndep_cyclicBlock.comp finProdFinEquiv.symm.injective,
    fun i => ⟨generator (finProdFinEquiv.symm i), cyclicBlock_eq _⟩, ?_⟩
  rw [Equiv.iSup_comp (g := cyclicBlock) finProdFinEquiv.symm, iSup_cyclicBlock,
    finrank_span_eq_card linearIndependent_cyclicFamily]
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

theorem preprojective_decomposition_bound :
    ∀ (K : Type u) [Field K] (m : ℕ),
      let y₀ : Matrix (Fin m × Fin 5) (Fin m × Fin 5) K := (1 : Matrix (Fin m) (Fin m) K) ⊗ₖ
        !![0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 0, 0, 0]
      let z₀ : Matrix (Fin m × Fin 5) (Fin m × Fin 5) K := (1 : Matrix (Fin m) (Fin m) K) ⊗ₖ
        !![0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 1, 0, 0, 0, 0; 0, 1, 0, 0, 0]
      (∀ a y z : Matrix (Fin m × Fin 5) (Fin m × Fin 5) K,
        a * y = y * a → a * z = z * a → y * z = z * y →
        ∀ (k : ℕ) (C : Fin k → Submodule K (Fin m × Fin 5 → K)), iSupIndep C →
          let r := (y - y₀).rank + (z - z₀).rank
          ((∀ i, Statements.IsCyclicSubmodule a y z (C i)) →
            10 * finrank K ↥(⨆ i, C i) ≤ 45 * m + 25 * r) ∧
          ((∀ i, Statements.IsCocyclicSubmodule a y z (C i)) →
            10 * finrank K ↥(⨆ i, C i) ≤ 45 * m + 40 * r)) ∧
      (Even m → ∃ (k : ℕ) (C : Fin k → Submodule K (Fin m × Fin 5 → K)), iSupIndep C ∧
        (∀ i, Statements.IsCyclicSubmodule 0 y₀ z₀ (C i)) ∧ 2 * finrank K ↥(⨆ i, C i) = 9 * m) :=
  fun _ _ m => ⟨fun a y z hay haz hyz k C hC => preprojective_bounds a y z hay haz hyz k C hC,
    fun hm => preprojective_attainment m hm⟩

end

end B0134
