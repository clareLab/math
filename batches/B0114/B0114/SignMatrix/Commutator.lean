module

public import B0114.Rank.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Polynomial.Basic

@[expose] public section

namespace B0114

open Matrix Module

section Commutator

variable {L : Type*} [Field L] {α : Type*}

def commutator {m n : Type*} (ξ : α → L) (ρr : m → α) (ρc : n → α) (Y : Matrix m n L) :
    Matrix m n L :=
  Matrix.of fun i j => (ξ (ρr i) - ξ (ρc j)) * Y i j

theorem commutator_mul {m n o : Type*} [Fintype n] (ξ : α → L) (ρ₁ : m → α) (ρ₂ : n → α)
    (ρ₃ : o → α) (Y : Matrix m n L) (Z : Matrix n o L) :
    commutator ξ ρ₁ ρ₃ (Y * Z) = commutator ξ ρ₁ ρ₂ Y * Z + Y * commutator ξ ρ₂ ρ₃ Z := by
  ext i j
  simp only [commutator, Matrix.of_apply, Matrix.mul_apply, Matrix.add_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem commutator_sub {m n : Type*} (ξ : α → L) (ρr : m → α) (ρc : n → α)
    (Y Z : Matrix m n L) :
    commutator ξ ρr ρc (Y - Z) = commutator ξ ρr ρc Y - commutator ξ ρr ρc Z := by
  ext i j
  simp only [commutator, Matrix.of_apply, Matrix.sub_apply]
  ring

theorem commutator_eq_zero {m n : Type*} (ξ : α → L) (ρr : m → α) (ρc : n → α)
    (Y : Matrix m n L) (h : ∀ i j, Y i j ≠ 0 → ρr i = ρc j) : commutator ξ ρr ρc Y = 0 := by
  ext i j
  simp only [commutator, Matrix.of_apply, Matrix.zero_apply]
  by_cases hY : Y i j = 0
  · simp [hY]
  · simp [h i j hY]

theorem commutator_commutator_eq_zero {β : Type*} {m n : Type*} (ξ : α → L) (η : β → L)
    (ρr : m → α) (ρc : n → α) (σr : m → β) (σc : n → β) (Y : Matrix m n L)
    (h : ∀ i j, Y i j ≠ 0 → ρr i = ρc j ∨ σr i = σc j) :
    commutator ξ ρr ρc (commutator η σr σc Y) = 0 := by
  ext i j
  simp only [commutator, Matrix.of_apply, Matrix.zero_apply]
  by_cases hY : Y i j = 0
  · simp [hY]
  · rcases h i j hY with h' | h' <;> simp [h']

theorem rank_commutator_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (ξ : α → L) (ρr : m → α) (ρc : n → α) (Y : Matrix m n L) :
    (commutator ξ ρr ρc Y).rank ≤ 2 * Y.rank := by
  have h : commutator ξ ρr ρc Y =
      diagonal (fun i => ξ (ρr i)) * Y + Y * diagonal (fun j => -ξ (ρc j)) := by
    ext i j
    simp only [commutator, Matrix.of_apply, Matrix.add_apply, Matrix.diagonal_mul,
      Matrix.mul_diagonal]
    ring
  rw [h, two_mul]
  exact (rank_add_le _ _).trans (Nat.add_le_add (rank_mul_le_right _ _) (rank_mul_le_left _ _))

end Commutator

section Generic

variable {F : Type*} [Field F]

def restrictRows {m n β R : Type*} [Zero R] (σr : m → β) (p : β → Prop) [DecidablePred p]
    (Y : Matrix m n R) : Matrix m n R :=
  Matrix.of fun i j => if p (σr i) then Y i j else 0

theorem sum_rank_restrictRows_le {L : Type*} [Field L] {m n β : Type*} [Fintype m] [Fintype n]
    [Fintype β] [DecidableEq β] (Y : Matrix m n L) (σr : m → β) (σc : n → β)
    (hY : ∀ i j, σr i ≠ σc j → Y i j = 0) :
    ∑ t, (restrictRows σr (· = t) Y).rank ≤ Y.rank := by
  have key : ∀ s : Finset β, ∑ t ∈ s, (restrictRows σr (· = t) Y).rank ≤
      (restrictRows σr (· ∈ s) Y).rank := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert t s ht ih =>
      rw [Finset.sum_insert ht]
      have hb := rank_add_rank_le_of_block (restrictRows σr (· ∈ insert t s) Y)
        (fun i => σr i = t) (fun j => σc j = t) (by
          intro i j hij
          simp only [restrictRows, Matrix.of_apply]
          split_ifs with hs
          · by_cases hi : σr i = t
            · exact hY i j fun h => hij.mp hi (h.symm.trans hi)
            · exact hY i j fun h => hi (h.trans (not_not.mp (mt hij.mpr hi)))
          · rfl)
      have e1 : (Matrix.of fun i j => if σr i = t then
          restrictRows σr (· ∈ insert t s) Y i j else 0) = restrictRows σr (· = t) Y := by
        ext i j
        simp only [restrictRows, Matrix.of_apply, Finset.mem_insert]
        split_ifs <;> simp_all
      have e2 : (Matrix.of fun i j => if σr i = t then 0 else
          restrictRows σr (· ∈ insert t s) Y i j) = restrictRows σr (· ∈ s) Y := by
        ext i j
        simp only [restrictRows, Matrix.of_apply, Finset.mem_insert]
        split_ifs <;> simp_all
      rw [e1, e2] at hb
      omega
  have h := key Finset.univ
  have e : restrictRows σr (· ∈ (Finset.univ : Finset β)) Y = Y := by
    ext i j
    simp [restrictRows]
  rwa [e] at h

theorem rank_le_rank_commutator {m n α β ι : Type*} [Fintype m] [Fintype n] [Fintype β]
    [DecidableEq β] (C : Matrix m n F) (ρr : m → α) (ρc : n → α) (σr : m → β) (σc : n → β)
    (hsupp : ∀ i j, C i j ≠ 0 → σr i = σc j) (hdisj : ∀ i j, σr i = σc j → ρr i ≠ ρc j)
    (v : α → ι) (hv : Function.Injective v) :
    C.rank ≤ (commutator (fun p => algebraMap (MvPolynomial ι F)
      (FractionRing (MvPolynomial ι F)) (MvPolynomial.X (v p))) ρr ρc
      (C.map (algebraMap F (FractionRing (MvPolynomial ι F))))).rank := by
  classical
  set Lf := FractionRing (MvPolynomial ι F)
  set Ψ := algebraMap (MvPolynomial ι F) Lf
  set A := commutator (fun p => Ψ (MvPolynomial.X (v p))) ρr ρc (C.map (algebraMap F Lf))
  have hΨ : Function.Injective Ψ := IsFractionRing.injective (MvPolynomial ι F) Lf
  have hdec : C = ∑ t, restrictRows σr (· = t) C := by
    ext i j
    simp [restrictRows, Matrix.sum_apply]
  have hA : ∀ i j, σr i ≠ σc j → A i j = 0 := by
    intro i j h
    have : C i j = 0 := by
      by_contra hc
      exact h (hsupp i j hc)
    simp [A, commutator, this]
  have step : ∀ t, (restrictRows σr (· = t) C).rank ≤ (restrictRows σr (· = t) A).rank := by
    intro t
    obtain ⟨e, f, hdet⟩ := exists_submatrix_det_ne_zero (restrictRows σr (· = t) C)
    refine (Fintype.card_fin _).symm.le.trans (card_le_rank_of_det_ne_zero _ e f ?_)
    let P : Matrix (Fin (restrictRows σr (· = t) C).rank) (Fin (restrictRows σr (· = t) C).rank)
        (MvPolynomial ι F) := Matrix.of fun i j => if σr (e i) = t then
          (MvPolynomial.X (v (ρr (e i))) - MvPolynomial.X (v (ρc (f j)))) *
            MvPolynomial.C (C (e i) (f j)) else 0
    have hP : (restrictRows σr (· = t) A).submatrix e f = Ψ.mapMatrix P := by
      refine Matrix.ext fun i j => ?_
      change (if σr (e i) = t then (Ψ (MvPolynomial.X (v (ρr (e i)))) -
          Ψ (MvPolynomial.X (v (ρc (f j))))) * algebraMap F Lf (C (e i) (f j)) else 0) =
        Ψ (if σr (e i) = t then (MvPolynomial.X (v (ρr (e i))) -
          MvPolynomial.X (v (ρc (f j)))) * MvPolynomial.C (C (e i) (f j)) else 0)
      split_ifs
      · rw [map_mul, map_sub, ← MvPolynomial.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply]
      · exact (map_zero Ψ).symm
    rw [hP, ← RingHom.map_det]
    intro h0
    apply hdet
    have h1 : P.det = 0 := hΨ (h0.trans (map_zero Ψ).symm)
    let x0 : ι → F := fun w => if ∃ i, σr i = t ∧ v (ρr i) = w then 1 else 0
    have hev : (MvPolynomial.eval x0).mapMatrix P = (restrictRows σr (· = t) C).submatrix e f := by
      refine Matrix.ext fun i j => ?_
      change MvPolynomial.eval x0 (if σr (e i) = t then (MvPolynomial.X (v (ρr (e i))) -
          MvPolynomial.X (v (ρc (f j)))) * MvPolynomial.C (C (e i) (f j)) else 0) =
        (if σr (e i) = t then C (e i) (f j) else 0)
      split_ifs with hi
      · rw [map_mul, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_X, MvPolynomial.eval_C]
        by_cases hc : C (e i) (f j) = 0
        · rw [hc, mul_zero]
        · have hcj : σc (f j) = t := (hsupp _ _ hc).symm.trans hi
          have h1 : x0 (v (ρr (e i))) = 1 := ite_eq_left ⟨e i, hi, rfl⟩
          have h2 : x0 (v (ρc (f j))) = 0 := by
            refine ite_eq_right ?_
            rintro ⟨i', hi', hv'⟩
            exact hdisj i' (f j) (hi'.trans hcj.symm) (hv hv')
          rw [h1, h2, sub_zero, one_mul]
      · rw [map_zero]
    rw [← hev, ← RingHom.map_det, h1, map_zero]
  calc C.rank = (∑ t, restrictRows σr (· = t) C).rank := by rw [← hdec]
    _ ≤ ∑ t, (restrictRows σr (· = t) C).rank := rank_sum_le _ _
    _ ≤ ∑ t, (restrictRows σr (· = t) A).rank := Finset.sum_le_sum fun t _ => step t
    _ ≤ A.rank := sum_rank_restrictRows_le A σr σc hA

end Generic

end B0114
