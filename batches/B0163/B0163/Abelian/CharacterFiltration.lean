module

public import B0163.Powers.Eigenprojection
public import B0163.Rank.Extension
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Polynomial.Basic

@[expose] public section

namespace B0163

open Matrix Module

variable {k : Type*} [Field k] {m : ℕ} {α : Type*}

def diagonalBlock (M : Matrix (Fin m × α) (Fin m × α) k) (i : Fin m) : Matrix α α k :=
  M.submatrix (fun x => (i, x)) (fun x => (i, x))

omit [Field k] in
theorem diagonalBlock_apply (M : Matrix (Fin m × α) (Fin m × α) k) (i : Fin m) (x y : α) :
    diagonalBlock M i x y = M (i, x) (i, y) :=
  rfl

theorem diagonalBlock_mul [Fintype α] {M N : Matrix (Fin m × α) (Fin m × α) k}
    (hM : M.BlockTriangular Prod.fst) (hN : N.BlockTriangular Prod.fst) (i : Fin m) :
    diagonalBlock (M * N) i = diagonalBlock M i * diagonalBlock N i := by
  ext x y
  rw [diagonalBlock_apply, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Finset.sum_eq_single i]
  · rfl
  · intro l _ hl
    refine Finset.sum_eq_zero fun z _ => ?_
    rcases lt_or_gt_of_ne hl with h | h
    · rw [hM (show Prod.fst (l, z) < Prod.fst (i, x) from h), zero_mul]
    · rw [hN (show Prod.fst (i, y) < Prod.fst (l, z) from h), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem entry_pow_sub {F : Type*} [Field F] (t a : F) (ht : t ≠ 0) {i j : ℕ} (h : i ≤ j) :
    a * t ^ (j - i) = (t ^ i)⁻¹ * a * t ^ j := by
  rw [pow_sub₀ t ht h]
  ring

theorem rank_blockDiagonalPart_le [Fintype α] [DecidableEq α]
    (M : Matrix (Fin m × α) (Fin m × α) k) (hM : M.BlockTriangular Prod.fst) :
    (Matrix.of fun z w : Fin m × α => if z.1 = w.1 then M z w else 0).rank ≤ M.rank := by
  classical
  set N' : Matrix (Fin m × α) (Fin m × α) (Polynomial k) := Matrix.of fun z w =>
    if z.1 ≤ w.1 then Polynomial.C (M z w) * Polynomial.X ^ ((w.1 : ℕ) - z.1) else 0 with hN'
  have hev : N'.map (Polynomial.evalRingHom 0) =
      Matrix.of fun z w : Fin m × α => if z.1 = w.1 then M z w else 0 := by
    ext ⟨i, x⟩ ⟨j, y⟩
    simp only [hN', Matrix.map_apply, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · by_cases hle : i ≤ j
      · have hlt : (i : ℕ) < j := (lt_of_le_of_ne hle hij : i < j)
        have hpos : (j : ℕ) - i ≠ 0 := by omega
        simp [hle, hij, zero_pow hpos]
      · simp [hle, hij]
  have hsec := rank_map_le_of_section (Polynomial.C : k →+* Polynomial k)
    (Polynomial.evalRingHom 0) (fun x => by simp)
    (algebraMap (Polynomial k) (FractionRing (Polynomial k)))
    (IsFractionRing.injective (Polynomial k) (FractionRing (Polynomial k))) N'
  rw [hev] at hsec
  refine hsec.trans (le_of_eq ?_)
  have ht : algebraMap (Polynomial k) (FractionRing (Polynomial k)) Polynomial.X ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 Polynomial.X_ne_zero
  have e : N'.map (algebraMap (Polynomial k) (FractionRing (Polynomial k))) =
      Matrix.diagonal (fun z : Fin m × α =>
        (algebraMap (Polynomial k) (FractionRing (Polynomial k)) Polynomial.X ^ (z.1 : ℕ))⁻¹) *
        M.map ((algebraMap (Polynomial k) (FractionRing (Polynomial k))).comp Polynomial.C) *
        Matrix.diagonal (fun z : Fin m × α =>
          algebraMap (Polynomial k) (FractionRing (Polynomial k)) Polynomial.X ^ (z.1 : ℕ)) := by
    ext ⟨i, x⟩ ⟨j, y⟩
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [hN', Matrix.map_apply, Matrix.of_apply]
    by_cases hle : i ≤ j
    · rw [ite_eq_left hle, map_mul, map_pow]
      exact entry_pow_sub _ _ ht (show (i : ℕ) ≤ j from hle)
    · rw [ite_eq_right hle, map_zero,
        hM (show Prod.fst (j, y) < Prod.fst (i, x) from not_le.1 hle), map_zero, mul_zero,
        zero_mul]
  rw [e, Matrix.rank_mul_eq_left_of_isUnit_det, Matrix.rank_mul_eq_right_of_isUnit_det,
    rank_map_eq]
  all_goals
    rw [Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun z _ => by simp [ht])

theorem sum_rank_diagonalBlock_le [Fintype α] [DecidableEq α]
    (M : Matrix (Fin m × α) (Fin m × α) k) (hM : M.BlockTriangular Prod.fst) :
    ∑ i, (diagonalBlock M i).rank ≤ M.rank := by
  classical
  set Δ : Matrix (Fin m × α) (Fin m × α) k :=
    Matrix.of fun z w : Fin m × α => if z.1 = w.1 then M z w else 0 with hΔ
  set E : Fin m → Matrix (Fin m × α) (Fin m × α) k :=
    fun i => Matrix.diagonal fun z => if z.1 = i then 1 else 0 with hE
  have hPP : ∀ i l, E i * E l = if i = l then E i else 0 := by
    intro i l
    simp only [hE, Matrix.diagonal_mul_diagonal]
    split_ifs with h
    · subst h
      congr 1
      funext z
      split_ifs <;> simp
    · rw [← Matrix.diagonal_zero]
      congr 1
      funext z
      split_ifs with h1 h2 <;> simp_all
  have hN : ∀ i, Δ * E i = E i * Δ := by
    intro i
    ext z w
    simp only [hE, hΔ, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply]
    by_cases h : z.1 = w.1
    · rw [h, mul_comm]
    · simp [h]
  refine le_trans ?_ ((sum_rank_mul_le E hPP Δ hN).trans (rank_blockDiagonalPart_le M hM))
  refine Finset.sum_le_sum fun i _ => ?_
  have e : diagonalBlock M i = (Δ * E i).submatrix (fun x => (i, x)) (fun x => (i, x)) := by
    ext x y
    simp [diagonalBlock_apply, hE, hΔ, Matrix.mul_diagonal]
  rw [e]
  exact Matrix.rank_submatrix_le _ _ _

section Filtration

variable {n : Type*} [Fintype n] [DecidableEq n]

variable (k n) in
def blockFiltration (t : ℕ) : Submodule k (Fin m × n → k) where
  carrier := {v | ∀ j : Fin m, t ≤ (j : ℕ) → ∀ x, v (j, x) = 0}
  add_mem' := by
    intro a b ha hb j hj x
    simp [ha j hj x, hb j hj x]
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := by
    intro c v hv j hj x
    simp [hv j hj x]

omit [Fintype n] [DecidableEq n] in
theorem mem_blockFiltration {t : ℕ} {v : Fin m × n → k} :
    v ∈ blockFiltration k n t ↔ ∀ j : Fin m, t ≤ (j : ℕ) → ∀ x, v (j, x) = 0 :=
  Iff.rfl

variable (n) in
def blockRestriction (i : Fin m) : (Fin m × n → k) →ₗ[k] (n → k) :=
  LinearMap.funLeft k k (fun x : n => (i, x))

omit [Fintype n] [DecidableEq n] in
theorem blockRestriction_apply (i : Fin m) (v : Fin m × n → k) (x : n) :
    blockRestriction n i v x = v (i, x) :=
  rfl

def gradedPiece (S : Submodule k (Fin m × n → k)) (i : Fin m) : Submodule k (n → k) :=
  (S ⊓ blockFiltration k n ((i : ℕ) + 1)).map (blockRestriction n i)

omit [DecidableEq n] in
theorem finrank_inf_blockFiltration_succ (S : Submodule k (Fin m × n → k)) (t : ℕ)
    (ht : t < m) :
    finrank k ↥(S ⊓ blockFiltration k n (t + 1)) =
      finrank k ↥(S ⊓ blockFiltration k n t) + finrank k (gradedPiece S ⟨t, ht⟩) := by
  set G₁ := S ⊓ blockFiltration k n (t + 1)
  set G₀ := S ⊓ blockFiltration k n t
  set φ := blockRestriction n (⟨t, ht⟩ : Fin m) ∘ₗ G₁.subtype
  have hle : G₀ ≤ G₁ := fun v hv => Submodule.mem_inf.2 ⟨(Submodule.mem_inf.1 hv).1,
    mem_blockFiltration.2 fun j hj x =>
      mem_blockFiltration.1 (Submodule.mem_inf.1 hv).2 j (by omega) x⟩
  have hker : LinearMap.ker φ = G₀.comap G₁.subtype := by
    ext ⟨v, hv⟩
    rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply]
    have hv' := Submodule.mem_inf.1 hv
    constructor
    · intro h
      refine Submodule.mem_inf.2 ⟨hv'.1, mem_blockFiltration.2 fun j hj x => ?_⟩
      rcases Nat.lt_or_ge (j : ℕ) (t + 1) with hj' | hj'
      · have hji : j = ⟨t, ht⟩ := Fin.ext (show (j : ℕ) = t by omega)
        subst hji
        exact congrFun h x
      · exact mem_blockFiltration.1 hv'.2 j hj' x
    · intro h
      funext x
      exact mem_blockFiltration.1 (Submodule.mem_inf.1 h).2 ⟨t, ht⟩ le_rfl x
  have hrange : LinearMap.range φ = gradedPiece S ⟨t, ht⟩ := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
    rfl
  have h := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange, hker, (Submodule.comapSubtypeEquivOfLe hle).finrank_eq] at h
  omega

omit [DecidableEq n] in
theorem finrank_inf_blockFiltration (S : Submodule k (Fin m × n → k)) :
    ∀ t ≤ m, finrank k ↥(S ⊓ blockFiltration k n t) =
      ∑ i : Fin m, if (i : ℕ) < t then finrank k (gradedPiece S i) else 0 := by
  intro t
  induction t with
  | zero =>
    intro _
    have h0 : S ⊓ blockFiltration k n 0 = ⊥ := by
      rw [eq_bot_iff]
      intro v hv
      rw [Submodule.mem_bot]
      funext z
      exact mem_blockFiltration.1 (Submodule.mem_inf.1 hv).2 z.1 (Nat.zero_le _) z.2
    rw [h0, finrank_bot]
    simp
  | succ t ih =>
    intro ht
    have ht' : t < m := ht
    rw [finrank_inf_blockFiltration_succ S t ht', ih (le_of_lt ht')]
    have e : ∀ i : Fin m, (if (i : ℕ) < t + 1 then finrank k (gradedPiece S i) else 0) =
        (if (i : ℕ) < t then finrank k (gradedPiece S i) else 0) +
          if i = ⟨t, ht'⟩ then finrank k (gradedPiece S i) else 0 := by
      intro i
      by_cases h1 : (i : ℕ) < t
      · have h2 : i ≠ ⟨t, ht'⟩ := fun h => by rw [h] at h1; exact lt_irrefl _ h1
        rw [ite_eq_left (by omega), ite_eq_left h1, ite_eq_right h2, add_zero]
      · by_cases h2 : i = ⟨t, ht'⟩
        · rw [ite_eq_left (by rw [h2]; exact Nat.lt_succ_self t), ite_eq_right h1,
            ite_eq_left h2, zero_add]
        · have h3 : ¬ (i : ℕ) < t + 1 := fun h => h2 (Fin.ext (show (i : ℕ) = t by omega))
          rw [ite_eq_right h3, ite_eq_right h1, ite_eq_right h2]
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp

omit [DecidableEq n] in
theorem sum_finrank_gradedPiece (S : Submodule k (Fin m × n → k)) :
    ∑ i : Fin m, finrank k (gradedPiece S i) = finrank k S := by
  have h := finrank_inf_blockFiltration S m le_rfl
  have htop : (blockFiltration k n m : Submodule k (Fin m × n → k)) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    exact mem_blockFiltration.2 fun j hj _ => absurd j.2 (by omega)
  rw [htop, inf_top_eq] at h
  rw [h]
  exact Finset.sum_congr rfl fun i _ => (ite_eq_left i.2).symm

omit [DecidableEq n] in
theorem rank_le_finrank_of_col_mem {A : Matrix n n k} (C : Submodule k (n → k))
    (hA : ∀ y, (fun x => A x y) ∈ C) : A.rank ≤ finrank k C := by
  unfold Matrix.rank
  rw [Matrix.range_mulVecLin]
  exact Submodule.finrank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 fun y => hA y))

theorem exists_kernel_blockTriangular {s : Type*} [Fintype s] (T : Matrix s (Fin m × n) k) :
    ∃ P : Matrix (Fin m × n) (Fin m × n) k, T * P = 0 ∧ P.BlockTriangular Prod.fst ∧
      ∑ i, (1 - diagonalBlock P i).rank ≤ T.rank := by
  classical
  have hrn := LinearMap.finrank_range_add_finrank_ker T.mulVecLin
  set S := LinearMap.ker T.mulVecLin
  choose C hC using fun i : Fin m => Submodule.exists_isCompl (gradedPiece S i)
  have hlift : ∀ (i : Fin m) (y : n), ∃ v ∈ S ⊓ blockFiltration k n ((i : ℕ) + 1),
      blockRestriction n i v = (gradedPiece S i).projection (C i) (hC i) (Pi.single y 1) :=
    fun i y => Submodule.mem_map.1
      (Submodule.projection_apply_mem (hC i) (Pi.single y 1))
  choose v hv hvπ using hlift
  refine ⟨Matrix.of fun z w => v w.1 w.2 z, ?_, ?_, ?_⟩
  · ext c w
    have h := LinearMap.mem_ker.1 (Submodule.mem_inf.1 (hv w.1 w.2)).1
    exact congrFun h c
  · intro z w hzw
    have hzw' : (w.1 : ℕ) < z.1 := hzw
    exact mem_blockFiltration.1 (Submodule.mem_inf.1 (hv w.1 w.2)).2 z.1 (by omega) z.2
  · have hcol : ∀ i : Fin m, (1 - diagonalBlock (Matrix.of fun z w => v w.1 w.2 z) i).rank ≤
        Fintype.card n - finrank k (gradedPiece S i) := by
      intro i
      have hcompl := Submodule.finrank_add_eq_of_isCompl (hC i)
      rw [Module.finrank_fintype_fun_eq_card] at hcompl
      refine (rank_le_finrank_of_col_mem (C i) fun y => ?_).trans (by omega)
      have e : (fun x => (1 - diagonalBlock (Matrix.of fun z w => v w.1 w.2 z) i) x y) =
          Pi.single y 1 - (gradedPiece S i).projection (C i) (hC i) (Pi.single y 1) := by
        funext x
        simp only [Matrix.sub_apply, diagonalBlock_apply, Matrix.of_apply, Pi.sub_apply,
          Matrix.one_apply, Pi.single_apply]
        rw [← hvπ i y, blockRestriction_apply]
      rw [e]
      exact Submodule.sub_projection_mem (hC i) _
    have hsum := sum_finrank_gradedPiece S
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin] at hrn
    have hle : ∀ i : Fin m, finrank k (gradedPiece S i) ≤ Fintype.card n := fun i =>
      (Submodule.finrank_le _).trans (by rw [Module.finrank_fintype_fun_eq_card])
    have hsub : ∑ i : Fin m, (Fintype.card n - finrank k (gradedPiece S i)) +
        ∑ i : Fin m, finrank k (gradedPiece S i) = m * Fintype.card n := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hle i),
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    refine (Finset.sum_le_sum fun i _ => hcol i).trans ?_
    unfold Matrix.rank
    omega

theorem exists_cokernel_blockTriangular {s : Type*} [Fintype s] (J : Matrix (Fin m × n) s k) :
    ∃ Q : Matrix (Fin m × n) (Fin m × n) k, Q * J = 0 ∧ Q.BlockTriangular Prod.fst ∧
      ∑ i, (1 - diagonalBlock Q i).rank ≤ J.rank := by
  classical
  set e : Fin m × n ≃ Fin m × n := Fin.revPerm.prodCongr (Equiv.refl n)
  obtain ⟨P, hP, hPt, hPr⟩ := exists_kernel_blockTriangular (Jᵀ.submatrix id e)
  refine ⟨(P.submatrix e e)ᵀ, ?_, ?_, ?_⟩
  · have h : (Jᵀ.submatrix id e * P).submatrix id e = 0 := by
      rw [hP]
      ext
      simp
    rw [← Matrix.submatrix_mul_equiv _ _ id e e] at h
    have he : (Jᵀ.submatrix id e).submatrix id e = Jᵀ := by
      ext c ⟨i, x⟩
      simp [e, Fin.rev_rev]
    rw [he] at h
    rw [← Matrix.transpose_transpose ((P.submatrix e e)ᵀ * J), Matrix.transpose_mul,
      Matrix.transpose_transpose, h, Matrix.transpose_zero]
  · intro z w hzw
    have hzw' : w.1 < z.1 := hzw
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply]
    exact hPt (show Prod.fst (e z) < Prod.fst (e w) from by
      simp only [e, Equiv.prodCongr_apply, Prod.map_fst, Fin.revPerm_apply]
      exact Fin.rev_lt_rev.2 hzw')
  · have hdiag : ∀ i, diagonalBlock (P.submatrix e e)ᵀ i = (diagonalBlock P (Fin.rev i))ᵀ := by
      intro i
      ext x y
      simp [diagonalBlock_apply, e]
    have hrank : (Jᵀ.submatrix id e).rank = J.rank := by
      rw [show Jᵀ.submatrix id e = Jᵀ.submatrix (Equiv.refl s) e from rfl, Matrix.rank_submatrix,
        Matrix.rank_transpose]
    rw [hrank] at hPr
    refine le_trans (le_of_eq ?_) hPr
    rw [← Equiv.sum_comp Fin.revPerm (fun i => (1 - diagonalBlock P i).rank)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hdiag, Fin.revPerm_apply, ← Matrix.rank_transpose (1 - (diagonalBlock P (Fin.rev i))ᵀ),
      Matrix.transpose_sub,
      Matrix.transpose_transpose, Matrix.transpose_one]

end Filtration

variable {n : Type*} [Fintype n] [DecidableEq n]

def blockHankel {Γ : Type*} [Add Γ] (Z : Γ → Matrix n n k) (Q : Finset Γ) :
    Matrix (Q × n) (Q × n) k :=
  Matrix.of fun z w => Z (z.1.1 + w.1.1) z.2 w.2

theorem exists_sum_rank_blockHankel_le {Γ : Type*} [Add Γ] (Q : Finset Γ) {V s : Type*}
    [Fintype V] [Fintype s] (Y : Γ → Matrix (Fin m × n) (Fin m × n) k)
    (hY : ∀ u, (Y u).BlockTriangular Prod.fst)
    (Lf : Γ → Matrix (Fin m × n) V k) (Rt : Γ → Matrix V (Fin m × n) k)
    (T : Matrix s (Fin m × n) k) (J : Matrix (Fin m × n) s k)
    (hfac : ∀ a ∈ Q, ∀ b ∈ Q, ∃ (E : Matrix (Fin m × n) s k) (F : Matrix s (Fin m × n) k),
      Y (a + b) = Lf a * Rt b + E * T + J * F) :
    ∃ p q : Fin m → Matrix n n k, ∑ i, (1 - p i).rank ≤ T.rank ∧
      ∑ i, (1 - q i).rank ≤ J.rank ∧
      ∑ i, (blockHankel (fun u => q i * diagonalBlock (Y u) i * p i) Q).rank ≤
        Fintype.card V := by
  classical
  obtain ⟨P, hP, hPt, hPr⟩ := exists_kernel_blockTriangular T
  obtain ⟨R, hR, hRt, hRr⟩ := exists_cokernel_blockTriangular J
  refine ⟨fun i => diagonalBlock P i, fun i => diagonalBlock R i, hPr, hRr, ?_⟩
  set N : Matrix (Fin m × (Q × n)) (Fin m × (Q × n)) k := Matrix.of fun z w =>
    (R * Y (z.2.1.1 + w.2.1.1) * P) (z.1, z.2.2) (w.1, w.2.2) with hN
  have htri : ∀ u, (R * Y u * P).BlockTriangular Prod.fst := fun u =>
    (hRt.mul (hY u)).mul hPt
  have hNt : N.BlockTriangular Prod.fst := fun z w hzw =>
    htri _ (show Prod.fst (w.1, w.2.2) < Prod.fst (z.1, z.2.2) from hzw)
  have hdiag : ∀ i, diagonalBlock N i =
      blockHankel (fun u => diagonalBlock R i * diagonalBlock (Y u) i * diagonalBlock P i) Q := by
    intro i
    ext x y
    simp only [diagonalBlock_apply, hN, blockHankel, Matrix.of_apply]
    rw [← diagonalBlock_apply (R * Y (x.1.1 + y.1.1) * P) i x.2 y.2,
      diagonalBlock_mul (hRt.mul (hY _)) hPt, diagonalBlock_mul hRt (hY _)]
  have hfacN : N = (Matrix.of fun (z : Fin m × (Q × n)) (v : V) =>
      (R * Lf z.2.1.1) (z.1, z.2.2) v) *
      Matrix.of fun (v : V) (w : Fin m × (Q × n)) => (Rt w.2.1.1 * P) v (w.1, w.2.2) := by
    ext z w
    obtain ⟨E, F, hEF⟩ := hfac z.2.1.1 z.2.1.2 w.2.1.1 w.2.1.2
    have e2 : R * Y (z.2.1.1 + w.2.1.1) * P = (R * Lf z.2.1.1) * (Rt w.2.1.1 * P) := by
      rw [hEF, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
        Matrix.mul_assoc R (E * T), Matrix.mul_assoc E T P, hP, ← Matrix.mul_assoc R J, hR]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.mul_assoc]
    rw [hN, Matrix.of_apply, e2]
    simp only [Matrix.mul_apply, Matrix.of_apply]
  have hrank : N.rank ≤ Fintype.card V := by
    rw [hfacN]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)
  refine le_trans (le_of_eq ?_) ((sum_rank_diagonalBlock_le N hNt).trans hrank)
  exact Finset.sum_congr rfl fun i _ => by rw [hdiag]

end B0163
