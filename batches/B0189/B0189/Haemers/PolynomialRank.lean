module

public import B0189.Haemers.Coefficient
public import Mathlib.Algebra.Polynomial.Div

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix
open scoped ComplexOrder Kronecker

open Polynomial

namespace PolynomialRank

variable {m n h r : ℕ} {ι : Type} [Fintype ι]

theorem rank_lower (U V : Fin r → Fin m → ℂ[X]) (W : Matrix (Fin m) (Fin m) ℂ[X])
    (c : ℂ) (hc : c ≠ 0) (hw : ∀ i j, constantCoeff (W i j) = if i = j then c else 0)
    (he : ∀ i j, ∑ a, U a i * V a j = X ^ h * W i j) : m ≤ r := by
  let A : Matrix (Fin m) (Fin r) ℂ[X] := of fun i a => U a i
  let B : Matrix (Fin r) (Fin m) ℂ[X] := of fun a j => V a j
  have heq : A * B = (X : ℂ[X]) ^ h • W := Matrix.ext fun i j => he i j
  have hw' : (constantCoeff : ℂ[X] →+* ℂ).mapMatrix W = c • (1 : Matrix (Fin m) (Fin m) ℂ) := by
    ext i j
    change constantCoeff (W i j) = _
    simp [hw, Matrix.smul_apply, Matrix.one_apply]
  have hdet : W.det ≠ 0 := by
    intro hz
    have hu := (constantCoeff : ℂ[X] →+* ℂ).map_det W
    rw [hz, map_zero, hw', det_smul, det_one, mul_one] at hu
    exact (pow_ne_zero _ hc) hu.symm
  have hn : (A * B).det ≠ 0 := by
    rw [heq, det_smul]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ X_ne_zero)) hdet
  have hle := (rank_mul_le_left A B).trans A.rank_le_card_width
  rwa [rank_of_det_ne_zero hn, Fintype.card_fin, Fintype.card_fin] at hle

def HasDecomposition (h r : ℕ) (D : ι → Fin m → Fin m → ℂ[X]) : Prop :=
  ∃ (U V : Fin r → Fin m → ℂ[X]) (W : Matrix (Fin m) (Fin m) ℂ[X]) (c : ℂ),
    c ≠ 0 ∧ (∀ i j, constantCoeff (W i j) = if i = j then c else 0) ∧
    ∀ i j, (∑ v, D v i j) + ∑ a, U a i * V a j = X ^ h * W i j

theorem exists_entry {D : ι → Fin m → Fin m → ℂ[X]} (hd : HasDecomposition h r D)
    (hr : r < m) : ∃ v i j, ¬ X ^ (h + 1) ∣ D v i j := by
  obtain ⟨U, V, W, c, hc, hw, he⟩ := hd
  by_contra! hn
  have hs : ∀ i j, X ^ (h + 1) ∣ ∑ v, D v i j :=
    fun i j => Finset.dvd_sum fun v _ => hn v i j
  choose T ht using hs
  let W' : Matrix (Fin m) (Fin m) ℂ[X] := of fun i j => W i j - X * T i j
  refine hr.not_ge (rank_lower (h := h) U V W' c hc (fun i j => ?_) (fun i j => ?_))
  · simpa [W'] using hw i j
  · have hh := he i j
    rw [ht, pow_succ] at hh
    simp only [W', Matrix.of_apply]
    linear_combination hh

theorem exists_pivot {D : ι → Fin m → Fin m → ℂ[X]} (hd : HasDecomposition h r D)
    (hr : r < m) :
    ∃ (d : ℕ) (v : ι) (i j : Fin m) (q : ℂ[X]), d ≤ h ∧ D v i j = X ^ d * q ∧
      constantCoeff q ≠ 0 ∧ ∀ a b, X ^ d ∣ D v a b := by
  classical
  obtain ⟨v, i, j, hn⟩ := exists_entry hd hr
  let P := fun t : ℕ => ∃ a b, ¬ X ^ (t + 1) ∣ D v a b
  have hp : ∃ t, P t := ⟨h, i, j, hn⟩
  let d := Nat.find hp
  have hdvd : ∀ a b, X ^ d ∣ D v a b := by
    intro a b
    cases he : d with
    | zero => simp
    | succ t =>
      by_contra hno
      exact Nat.find_min hp (show t < d by omega) ⟨a, b, hno⟩
  obtain ⟨a, b, hab⟩ := Nat.find_spec hp
  obtain ⟨q, hq⟩ := hdvd a b
  refine ⟨d, v, a, b, q, Nat.find_min' hp ⟨i, j, hn⟩, hq, ?_, hdvd⟩
  intro hz
  obtain ⟨u, hu⟩ := Polynomial.X_dvd_iff.mpr (show q.coeff 0 = 0 from hz)
  exact hab ⟨u, by rw [hq, hu, pow_succ, mul_assoc]⟩

theorem HasDecomposition.step {D D' : ι → Fin m → Fin m → ℂ[X]}
    (hd : HasDecomposition h r D) (q : ℂ[X]) (hq : constantCoeff q ≠ 0)
    (u v : Fin m → ℂ[X]) (he : ∀ i j, (∑ a, D' a i j) + u i * v j = q * ∑ a, D a i j) :
    HasDecomposition h (r + 1) D' := by
  obtain ⟨U, V, W, c, hc, hw, hs⟩ := hd
  refine ⟨Fin.cons u (fun a i => q * U a i), Fin.cons v V, q • W, constantCoeff q * c,
    mul_ne_zero hq hc, fun i j => ?_, fun i j => ?_⟩
  · rw [Matrix.smul_apply, smul_eq_mul, map_mul, hw]
    split <;> simp
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Matrix.smul_apply, smul_eq_mul, mul_assoc,
      ← Finset.mul_sum]
    rw [← add_assoc, he, ← mul_add, hs]
    ring

end PolynomialRank

end B0189

end
