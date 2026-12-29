module

public import B0183.Series.MatrixEvaluation
public import B0176.Series.FieldKernel
public import B0176.Series.Map
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

@[expose] public section

open B0176 B0176.Series

noncomputable section

namespace B0183.Series

open IsLocalRing Submodule.IsPrincipal

universe u v w z l

variable {R : Type u} [CommRing R] [IsLocalRing R] {X : Type v} {n : ℕ}

theorem lift_residue_series (f : Series (ResidueField R) X) :
    ∃ g : Series R X, mapRingHom (residue R) g = f := by
  choose g hg using fun w => residue_surjective (R := R) (f.coeff w)
  exact ⟨⟨g⟩, Series.ext fun w => hg w⟩

theorem exists_residue_factorization (F : Mat (Series R X) n n) {s : R}
    (hs : ∀ a ∈ maximalIdeal R, s ∣ a) :
    ∃ (r : ℕ) (D : Mat (Series R X) n n) (P : Mat (Series R X) n r)
      (Q : Mat (Series R X) r n), innerRank (F.map (mapRingHom (residue R))) = r ∧
        ∀ i j, F i j = C s * D i j + (P * Q) i j := by
  let ρ := mapRingHom (X := X) (residue R)
  obtain ⟨A, B, hAB, -⟩ := exists_eq_mul_injective (F.map ρ)
  choose p hp using fun i j => lift_residue_series (A i j)
  choose q hq using fun i j => lift_residue_series (B i j)
  let P := Matrix.of p
  let Q := Matrix.of q
  have he : F.map ρ = (P * Q).map ρ := by
    rw [Matrix.map_mul, show P.map ρ = A from Matrix.ext hp,
      show Q.map ρ = B from Matrix.ext hq]
    exact hAB
  have hd : ∀ i j w, s ∣ (F i j - (P * Q) i j).coeff w := by
    intro i j w
    apply hs
    rw [← residue_eq_zero_iff]
    have hz : ρ (F i j - (P * Q) i j) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr (congrFun (congrFun he i) j)
    exact congrArg (fun z => z.coeff w) hz
  choose d hd using hd
  refine ⟨_, Matrix.of (fun i j => ⟨d i j⟩), P, Q, rfl, fun i j => ?_⟩
  apply sub_eq_iff_eq_add.mp
  exact Series.ext fun w => by rw [coeff_C_mul]; exact hd i j w

variable {K : Type w} [CommRing K] [IsDomain K] {ι : Type z} [Fintype ι] [DecidableEq ι]

theorem exists_full_residue_matrix (φ : Series R X →+* Matrix ι ι K) {s : R} {t : K}
    (hs : ∀ a ∈ maximalIdeal R, s ∣ a) (he : φ (C s) = t • 1) (ht : t ≠ 0)
    (h : ℕ) (F : Mat (Series R X) n n) (hn : 0 < n)
    {α : Type z} [Fintype α] [DecidableEq α] (i j : α → Fin n × ι)
    (hc : (n - 1) * Fintype.card ι < Fintype.card α)
    (hd : ¬ t ^ h ∣ ((matrixEvaluation φ F).submatrix i j).det) :
    ∃ (d : ℕ) (B : Mat (Series R X) (n + d) (n + d)),
      innerRank (B.map (mapRingHom (residue R))) = n + d ∧
      ∀ {L : Type u} [Field L] {β : Type l} [Fintype β] [DecidableEq β]
        (ψ : Series R X →+* Matrix β β L) (a : L), ψ (C s) = a • 1 → a ≠ 0 →
          (matrixEvaluation ψ B).rank ≤ (matrixEvaluation ψ F).rank + d * Fintype.card β := by
  induction h generalizing n α with
  | zero => exact (hd (by rw [pow_zero]; exact one_dvd _)).elim
  | succ h ih =>
    obtain ⟨r, D, P, Q, hr, hF⟩ := exists_residue_factorization F hs
    have hrn : r ≤ n := hr ▸ innerRank_le_width _
    rcases hrn.eq_or_lt with heq | hlt
    · exact ⟨0, F, hr.trans heq, fun ψ a _ _ => by simp⟩
    have hc' : r * Fintype.card ι < Fintype.card α :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hc
    let k := borderEquiv n r ι
    let i' := k ∘ Sum.map i (id : Fin r × ι → Fin r × ι)
    let j' := k ∘ Sum.map j (id : Fin r × ι → Fin r × ι)
    let M := borderedMatrix s D P Q
    have hd' : ¬ t ^ h ∣ ((matrixEvaluation φ M).submatrix i' j').det := by
      intro hx
      apply hd
      rw [pow_succ']
      exact (mul_dvd_mul_left t hx).trans (det_borderedMatrix_submatrix φ he D P Q ht hF i j hc')
    have hcard : (n + r - 1) * Fintype.card ι < Fintype.card (α ⊕ Fin r × ι) := by
      rw [show n + r - 1 = n - 1 + r by omega, add_mul, Fintype.card_sum, Fintype.card_prod,
        Fintype.card_fin]
      exact Nat.add_lt_add_right hc _
    obtain ⟨d, B, hb, hB⟩ := ih M (by omega) i' j' hcard hd'
    refine ⟨r + d, ?_⟩
    rw [← Nat.add_assoc]
    refine ⟨B, hb, fun ψ a hψ ha => ?_⟩
    rw [add_mul, ← Nat.add_assoc]
    exact (hB ψ a hψ ha).trans (Nat.add_le_add_right
      (rank_borderedMatrix D P Q ψ hψ ha hF) _)

end B0183.Series
