module

public import B0114.Polynomial.Multiplicity
public import B0114.Rank.Basic
public import B0114.Statements.Main
public import Mathlib.LinearAlgebra.Dimension.Finite

@[expose] public section

namespace B0114

open MvPolynomial Matrix Module

variable {F : Type*} [Field F]

theorem totalDegree_affineMatrix_le {m ρ : ℕ} (H : Fin (m + 1) → Matrix (Fin ρ) (Fin ρ) F)
    (i j : Fin ρ) : ((affineMatrix H) i j).totalDegree ≤ 1 := by
  have he : (affineMatrix H) i j = C (H 0 i j) + ∑ t : Fin m, X t * C (H t.succ i j) := by
    simp [affineMatrix, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.map_apply]
  rw [he]
  refine (totalDegree_add _ _).trans (max_le (by rw [totalDegree_C]; omega) ?_)
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun t _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, totalDegree_X]

theorem totalDegree_det_le {m ρ : ℕ} (M : Matrix (Fin ρ) (Fin ρ) (MvPolynomial (Fin m) F))
    (h : ∀ i j, (M i j).totalDegree ≤ 1) : M.det.totalDegree ≤ ρ := by
  rw [det_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun τ _ => ?_)
  rw [Units.smul_def, zsmul_eq_mul]
  refine (totalDegree_mul _ _).trans ?_
  have h0 : ((((Equiv.Perm.sign τ : ℤˣ) : ℤ) : MvPolynomial (Fin m) F)).totalDegree = 0 := by
    rw [show ((((Equiv.Perm.sign τ : ℤˣ) : ℤ) : MvPolynomial (Fin m) F)) =
      C (((Equiv.Perm.sign τ : ℤˣ) : ℤ) : F) by simp, totalDegree_C]
  rw [h0, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i, (M (τ i) i).totalDegree ≤ ∑ _i : Fin ρ, 1 := Finset.sum_le_sum fun i _ => h _ _
    _ = ρ := by simp

theorem affineMatrix_map {m k k' : ℕ} (A : Fin (m + 1) → Matrix (Fin k) (Fin k') F) {ρ : ℕ}
    (e : Fin ρ → Fin k) (f : Fin ρ → Fin k') :
    (affineMatrix fun t => (A t).submatrix e f).map
        (algebraMap (MvPolynomial (Fin m) F) (FractionRing (MvPolynomial (Fin m) F))) =
      ((A 0).map (algebraMap F (FractionRing (MvPolynomial (Fin m) F))) +
        ∑ t : Fin m, (algebraMap (MvPolynomial (Fin m) F)
          (FractionRing (MvPolynomial (Fin m) F)) (X t)) •
            (A t.succ).map (algebraMap F (FractionRing (MvPolynomial (Fin m) F)))).submatrix
        e f := by
  refine Matrix.ext fun i j => ?_
  simp only [affineMatrix, Matrix.map_apply, Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.submatrix_apply, smul_eq_mul, map_add, map_sum, map_mul]
  congr 1

theorem affineAverageRank :
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (m k k' : ℕ)
      (A : Fin (m + 1) → Matrix (Fin k) (Fin k') F),
      (1 - 1 / (Fintype.card F : ℝ)) *
          ((A 0).map (algebraMap F (FractionRing (MvPolynomial (Fin m) F))) +
            ∑ t : Fin m, (algebraMap (MvPolynomial (Fin m) F)
              (FractionRing (MvPolynomial (Fin m) F)) (MvPolynomial.X t)) •
                (A t.succ).map (algebraMap F (FractionRing (MvPolynomial (Fin m) F)))).rank ≤
        (∑ y : Fin m → F, ((A 0 + ∑ t, y t • A t.succ).rank : ℝ)) / (Fintype.card F : ℝ) ^ m := by
  intro F _ _ _ m k k' A
  set Lf := FractionRing (MvPolynomial (Fin m) F)
  set Ψ := algebraMap (MvPolynomial (Fin m) F) Lf
  set G : Matrix (Fin k) (Fin k') Lf := (A 0).map (algebraMap F Lf) +
    ∑ t : Fin m, (Ψ (X t)) • (A t.succ).map (algebraMap F Lf)
  obtain ⟨e, f, hdet⟩ := exists_submatrix_det_ne_zero G
  let ρ := G.rank
  let H : Fin (m + 1) → Matrix (Fin ρ) (Fin ρ) F := fun t => (A t).submatrix e f
  have hP : (affineMatrix H).det ≠ 0 := by
    intro h0
    apply hdet
    have key : (affineMatrix H).map Ψ = G.submatrix e f := affineMatrix_map A e f
    rw [← key, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
  have hdeg : (affineMatrix H).det.totalDegree ≤ ρ :=
    totalDegree_det_le _ (totalDegree_affineMatrix_le H)
  set q := Fintype.card F
  have hDK := sum_vanishing_le (affineMatrix H).det hP (fun a => ρ - (evalAffine H a).rank)
    (vanishesTo_translate_det H)
  have hrank : ∀ a : Fin m → F, ρ - (ρ - (evalAffine H a).rank) ≤
      (A 0 + ∑ t, a t • A t.succ).rank := by
    intro a
    have hsub : evalAffine H a = (A 0 + ∑ t, a t • A t.succ).submatrix e f := by
      refine Matrix.ext fun i j => ?_
      simp [evalAffine, H, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply]
    have h1 : (evalAffine H a).rank ≤ (A 0 + ∑ t, a t • A t.succ).rank := by
      rw [hsub]
      exact rank_submatrix_le _ _ _
    omega
  have hq : (0 : ℝ) < q := by exact_mod_cast Fintype.card_pos
  have hqm : (0 : ℝ) < (q : ℝ) ^ m := pow_pos hq m
  rw [le_div_iff₀ hqm]
  have hDKr : (q : ℝ) * ∑ a, ((ρ - (evalAffine H a).rank : ℕ) : ℝ) ≤ ρ * (q : ℝ) ^ m := by
    have := hDK.trans (Nat.mul_le_mul_right _ hdeg)
    exact_mod_cast this
  have hsum : ∑ a : Fin m → F, ((ρ : ℝ) - ((ρ - (evalAffine H a).rank : ℕ) : ℝ)) ≤
      ∑ y : Fin m → F, ((A 0 + ∑ t, y t • A t.succ).rank : ℝ) := by
    refine Finset.sum_le_sum fun a _ => ?_
    have h := hrank a
    have hle : ρ - (evalAffine H a).rank ≤ ρ := Nat.sub_le _ _
    have : ((ρ - (ρ - (evalAffine H a).rank) : ℕ) : ℝ) =
        (ρ : ℝ) - ((ρ - (evalAffine H a).rank : ℕ) : ℝ) := by push_cast [hle]; ring
    rw [← this]
    exact_mod_cast h
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  push_cast at hsum
  have hc : ∑ a, ((ρ - (evalAffine H a).rank : ℕ) : ℝ) ≤ ρ * (q : ℝ) ^ m / q := by
    rw [le_div_iff₀ hq]
    linarith
  have hfin : (1 - 1 / (q : ℝ)) * ρ * (q : ℝ) ^ m = ρ * (q : ℝ) ^ m - ρ * (q : ℝ) ^ m / q := by
    field_simp
  rw [hfin]
  linarith

theorem det_affineMatrix_cons_one_ne_zero {m k : ℕ} (B : Fin m → Matrix (Fin k) (Fin k) F) :
    (affineMatrix (Fin.cons 1 B : Fin (m + 1) → Matrix (Fin k) (Fin k) F)).det ≠ 0 := by
  intro h0
  have h1 := congrArg (MvPolynomial.eval (0 : Fin m → F)) h0
  rw [RingHom.map_det, map_zero] at h1
  have h2 : (MvPolynomial.eval (0 : Fin m → F)).mapMatrix
      (affineMatrix (Fin.cons 1 B : Fin (m + 1) → Matrix (Fin k) (Fin k) F)) = 1 := by
    refine Matrix.ext fun i j => ?_
    simp [affineMatrix, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.map_apply, Matrix.one_apply]
  rw [h2, det_one] at h1
  exact one_ne_zero h1

theorem linearSpaceAverageRank :
    (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (k : ℕ)
        (L : Submodule F (Matrix (Fin k) (Fin k) F)) [Fintype L],
      (1 - 1 / (Fintype.card F : ℝ)) * k ≤
        (∑ A : L, ((1 + (A : Matrix (Fin k) (Fin k) F)).rank : ℝ)) / Fintype.card L) ∧
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (k : ℕ),
      (∑ c : F, ((1 + c • (1 : Matrix (Fin k) (Fin k) F)).rank : ℝ)) / Fintype.card F =
        (1 - 1 / (Fintype.card F : ℝ)) * k := by
  constructor
  · intro F _ _ _ k L _
    set m := finrank F L
    let b := Module.finBasis F L
    let A : Fin (m + 1) → Matrix (Fin k) (Fin k) F :=
      Fin.cons 1 fun t => (b t : Matrix (Fin k) (Fin k) F)
    have hmain := affineAverageRank F m k k A
    have hG : ((A 0).map (algebraMap F (FractionRing (MvPolynomial (Fin m) F))) +
        ∑ t : Fin m, (algebraMap (MvPolynomial (Fin m) F)
          (FractionRing (MvPolynomial (Fin m) F)) (X t)) •
            (A t.succ).map (algebraMap F (FractionRing (MvPolynomial (Fin m) F)))).rank = k := by
      have h := affineMatrix_map A (id : Fin k → Fin k) (id : Fin k → Fin k)
      simp only [Matrix.submatrix_id_id] at h
      rw [← h]
      have hne := det_affineMatrix_cons_one_ne_zero (F := F)
        fun t => ((b t : L) : Matrix (Fin k) (Fin k) F)
      have hne' : ((affineMatrix fun t => A t).map
          (algebraMap (MvPolynomial (Fin m) F) (FractionRing (MvPolynomial (Fin m) F)))).det ≠
          0 := by
        rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
        intro h0
        apply hne
        apply IsFractionRing.injective (MvPolynomial (Fin m) F)
          (FractionRing (MvPolynomial (Fin m) F))
        rw [map_zero]
        first
          | exact h0
      rw [rank_of_det_ne_zero hne', Fintype.card_fin]
    rw [hG] at hmain
    have hsum : ∑ y : Fin m → F, ((A 0 + ∑ t, y t • A t.succ).rank : ℝ) =
        ∑ X : L, ((1 + (X : Matrix (Fin k) (Fin k) F)).rank : ℝ) := by
      refine Fintype.sum_equiv b.equivFun.symm _ _ fun y => ?_
      first
        | (simp [A, Basis.equivFun_symm_apply]; done)
        | (simp [A, Basis.equivFun_symm_apply]; rfl)
    have hcard : (Fintype.card L : ℝ) = (Fintype.card F : ℝ) ^ m := by
      exact_mod_cast Module.card_eq_pow_finrank (K := F) (V := L)
    rw [hsum, ← hcard] at hmain
    exact hmain
  · intro F _ _ _ k
    have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
    have hval : ∀ c : F, ((1 + c • (1 : Matrix (Fin k) (Fin k) F)).rank : ℝ) =
        k - if c = -1 then (k : ℝ) else 0 := by
      intro c
      have he : 1 + c • (1 : Matrix (Fin k) (Fin k) F) = (1 + c) • 1 := by
        rw [add_smul, one_smul]
      rw [he]
      split_ifs with hc
      · rw [hc, add_neg_cancel, zero_smul, rank_zero]
        simp
      · have hne : 1 + c ≠ 0 := fun h => hc (eq_neg_of_add_eq_zero_right h)
        rw [rank_of_det_ne_zero (by rw [det_smul, det_one, mul_one]; exact pow_ne_zero _ hne),
          Fintype.card_fin]
        simp
    simp only [hval, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    field_simp

end B0114
