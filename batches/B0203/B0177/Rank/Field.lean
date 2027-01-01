module

public import B0177.Rank.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

namespace B0177

open Matrix Module

universe u v

section Comap

variable {R : Type u} {S : Type v} [Ring R] [Ring S]

theorem map_directSum (f : R →+* S) {m n s t : ℕ} (A : RM R m n) (B : RM R s t) :
    (directSum A B).map f = directSum (A.map f) (B.map f) := by
  rw [directSum, directSum, ← Matrix.submatrix_map, Matrix.fromBlocks_map]
  simp only [Matrix.map_zero _ (map_zero f)]

theorem map_upperTriangular (f : R →+* S) {m n s t : ℕ} (A : RM R m n) (C : RM R m t)
    (B : RM R s t) :
    (upperTriangular A C B).map f = upperTriangular (A.map f) (C.map f) (B.map f) := by
  rw [upperTriangular, upperTriangular, ← Matrix.submatrix_map, Matrix.fromBlocks_map]
  simp only [Matrix.map_zero _ (map_zero f)]

def SylvesterRank.comap (s : SylvesterRank S) (f : R →+* S) : SylvesterRank R where
  rank A := s.rank (A.map f)
  rank_nonneg A := s.rank_nonneg _
  rank_zero m n := by
    rw [Matrix.map_zero _ (map_zero f)]
    exact s.rank_zero m n
  rank_one := by
    rw [Matrix.map_one _ (map_zero f) (map_one f)]
    exact s.rank_one
  rank_mul_le_left A B := by
    rw [Matrix.map_mul]
    exact s.rank_mul_le_left _ _
  rank_mul_le_right A B := by
    rw [Matrix.map_mul]
    exact s.rank_mul_le_right _ _
  rank_directSum A B := by
    rw [map_directSum]
    exact s.rank_directSum _ _
  le_rank_upperTriangular A C B := by
    rw [map_upperTriangular]
    exact s.le_rank_upperTriangular _ _ _

theorem SylvesterRank.comap_inducedBy (s : SylvesterRank S) (f : R →+* S) :
    (s.comap f).InducedBy f s :=
  fun _ => rfl

end Comap

section Field

variable {K : Type u} [Field K] {m n s t : Type} [Fintype n] [Fintype t]

theorem rank_eq_card_sub_finrank_ker (A : Matrix m n K) :
    (A.rank : ℤ) = Fintype.card n - finrank K (LinearMap.ker A.mulVecLin) := by
  have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at h
  have e : A.rank = finrank K (LinearMap.range A.mulVecLin) := rfl
  omega

theorem fromBlocks_mulVec_inl (A : Matrix m n K) (C : Matrix m t K) (D : Matrix s n K)
    (B : Matrix s t K) (v : n ⊕ t → K) (i : m) :
    (fromBlocks A C D B *ᵥ v) (Sum.inl i) =
      (A *ᵥ (fun j => v (Sum.inl j)) + C *ᵥ (fun j => v (Sum.inr j))) i := by
  rw [Matrix.fromBlocks_mulVec]
  rfl

theorem fromBlocks_mulVec_inr (A : Matrix m n K) (C : Matrix m t K) (D : Matrix s n K)
    (B : Matrix s t K) (v : n ⊕ t → K) (i : s) :
    (fromBlocks A C D B *ᵥ v) (Sum.inr i) =
      (D *ᵥ (fun j => v (Sum.inl j)) + B *ᵥ (fun j => v (Sum.inr j))) i := by
  rw [Matrix.fromBlocks_mulVec]
  rfl

theorem finrank_ker_fromBlocks_le (A : Matrix m n K) (C : Matrix m t K) (B : Matrix s t K) :
    finrank K (LinearMap.ker (fromBlocks A C 0 B).mulVecLin) ≤
      finrank K (LinearMap.ker A.mulVecLin) + finrank K (LinearMap.ker B.mulVecLin) := by
  let kT := LinearMap.ker (fromBlocks A C 0 B).mulVecLin
  change finrank K kT ≤ _
  have hT : ∀ v ∈ kT, A *ᵥ (fun j => v (Sum.inl j)) + C *ᵥ (fun j => v (Sum.inr j)) = 0 ∧
      B *ᵥ (fun j => v (Sum.inr j)) = 0 := by
    intro v hv
    have hv' : fromBlocks A C 0 B *ᵥ v = 0 := hv
    constructor
    · funext i
      have := fromBlocks_mulVec_inl A C 0 B v i
      rw [hv'] at this
      exact this.symm
    · funext i
      have := fromBlocks_mulVec_inr A C 0 B v i
      rw [hv', Matrix.zero_mulVec, zero_add] at this
      exact this.symm
  let φ : kT →ₗ[K] (t → K) := LinearMap.funLeft K K Sum.inr ∘ₗ kT.subtype
  have hφ : LinearMap.range φ ≤ LinearMap.ker B.mulVecLin := by
    intro y hy
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hy
    exact (hT v.1 v.2).2
  let θ : LinearMap.ker φ →ₗ[K] (n → K) :=
    LinearMap.funLeft K K Sum.inl ∘ₗ kT.subtype ∘ₗ (LinearMap.ker φ).subtype
  have hθinj : Function.Injective θ := by
    intro v w hvw
    have hv : φ v.1 = 0 := v.2
    have hw : φ w.1 = 0 := w.2
    apply Subtype.ext
    apply Subtype.ext
    funext x
    rcases x with j | j
    · exact congrFun hvw j
    · exact (congrFun hv j).trans (congrFun hw j).symm
  have hθ : LinearMap.range θ ≤ LinearMap.ker A.mulVecLin := by
    intro y hy
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hy
    have hv : (fun j => v.1.1 (Sum.inr j)) = 0 := v.2
    have h := (hT v.1.1 v.1.2).1
    rw [hv, Matrix.mulVec_zero, add_zero] at h
    exact h
  have h1 := LinearMap.finrank_range_add_finrank_ker φ
  have h2 := Submodule.finrank_mono hφ
  have h3 := LinearMap.finrank_range_of_inj hθinj
  have h4 := Submodule.finrank_mono hθ
  omega

theorem finrank_ker_le_fromBlocks (A : Matrix m n K) (B : Matrix s t K) :
    finrank K (LinearMap.ker A.mulVecLin) + finrank K (LinearMap.ker B.mulVecLin) ≤
      finrank K (LinearMap.ker (fromBlocks A 0 0 B).mulVecLin) := by
  let ψ : (LinearMap.ker A.mulVecLin) × (LinearMap.ker B.mulVecLin) →ₗ[K] (n ⊕ t → K) :=
    { toFun := fun p => Sum.elim p.1.1 p.2.1
      map_add' := by
        rintro ⟨a, b⟩ ⟨c, d⟩
        funext x
        rcases x with j | j <;> rfl
      map_smul' := by
        rintro r ⟨a, b⟩
        funext x
        rcases x with j | j <;> rfl }
  have hinj : Function.Injective ψ := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    have ha : a.1 = c.1 := funext fun j => congrFun h (Sum.inl j)
    have hb : b.1 = d.1 := funext fun j => congrFun h (Sum.inr j)
    rw [Prod.mk.injEq]
    exact ⟨Subtype.ext ha, Subtype.ext hb⟩
  have hle : LinearMap.range ψ ≤ LinearMap.ker (fromBlocks A 0 0 B).mulVecLin := by
    intro y hy
    obtain ⟨⟨a, b⟩, rfl⟩ := LinearMap.mem_range.mp hy
    have ha : A *ᵥ a.1 = 0 := a.2
    have hb : B *ᵥ b.1 = 0 := b.2
    change fromBlocks A 0 0 B *ᵥ Sum.elim a.1 b.1 = 0
    funext x
    rcases x with i | i
    · rw [fromBlocks_mulVec_inl]
      change (A *ᵥ (a.1 : n → K) + (0 : Matrix m t K) *ᵥ (b.1 : t → K) : m → K) i = 0
      rw [ha, Matrix.zero_mulVec, add_zero]
      rfl
    · rw [fromBlocks_mulVec_inr]
      change ((0 : Matrix s n K) *ᵥ (a.1 : n → K) + B *ᵥ (b.1 : t → K) : s → K) i = 0
      rw [hb, Matrix.zero_mulVec, add_zero]
      rfl
  have h1 := LinearMap.finrank_range_of_inj hinj
  have h2 := Submodule.finrank_mono hle
  rw [Module.finrank_prod] at h1
  omega

theorem rank_fromBlocks_le (A : Matrix m n K) (C : Matrix m t K) (B : Matrix s t K) :
    A.rank + B.rank ≤ (fromBlocks A C 0 B).rank := by
  have hA := rank_eq_card_sub_finrank_ker A
  have hB := rank_eq_card_sub_finrank_ker B
  have hT := rank_eq_card_sub_finrank_ker (fromBlocks A C 0 B)
  have hk := finrank_ker_fromBlocks_le A C B
  rw [Fintype.card_sum] at hT
  omega

theorem rank_fromBlocks_zero (A : Matrix m n K) (B : Matrix s t K) :
    (fromBlocks A 0 0 B).rank = A.rank + B.rank := by
  have hA := rank_eq_card_sub_finrank_ker A
  have hB := rank_eq_card_sub_finrank_ker B
  have hT := rank_eq_card_sub_finrank_ker (fromBlocks A 0 0 B)
  have hk := finrank_ker_fromBlocks_le A 0 B
  have hk' := finrank_ker_le_fromBlocks A B
  rw [Fintype.card_sum] at hT
  omega

theorem eq_zero_of_rank_eq_zero [DecidableEq n] (A : Matrix m n K) (h : A.rank = 0) : A = 0 := by
  have e : finrank K (LinearMap.range A.mulVecLin) = 0 := h
  rw [Submodule.finrank_eq_zero] at e
  ext i j
  have hv : A *ᵥ Pi.single j 1 ∈ LinearMap.range A.mulVecLin := ⟨Pi.single j 1, rfl⟩
  rw [e, Submodule.mem_bot] at hv
  have := congrFun hv i
  simpa [Matrix.mulVec_single] using this

noncomputable def fieldRank (K : Type u) [Field K] : SylvesterRank K where
  rank A := (A.rank : ℝ)
  rank_nonneg A := Nat.cast_nonneg _
  rank_zero m n := by simp
  rank_one := by simp
  rank_mul_le_left A B := by exact_mod_cast Matrix.rank_mul_le_left A B
  rank_mul_le_right A B := by exact_mod_cast Matrix.rank_mul_le_right A B
  rank_directSum A B := by
    rw [directSum, Matrix.rank_submatrix, rank_fromBlocks_zero]
    push_cast
    rfl
  le_rank_upperTriangular A C B := by
    rw [upperTriangular, Matrix.rank_submatrix]
    exact_mod_cast rank_fromBlocks_le A C B

theorem fieldRank_rank {m n : ℕ} (A : RM K m n) : (fieldRank K).rank A = (A.rank : ℝ) :=
  rfl

theorem fieldRank_isFaithful : (fieldRank K).IsFaithful := by
  intro m n A h
  have h' : (A.rank : ℝ) = 0 := h
  exact eq_zero_of_rank_eq_zero A (by exact_mod_cast h')

end Field

end B0177
