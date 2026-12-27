module

public import B0105.Gowers.Fourier
public import Mathlib.LinearAlgebra.Multilinear.Basic

@[expose] public section

namespace B0161

open B0055 B0055.Statements
open Finset Function
open scoped BigOperators

noncomputable section

theorem isNonclassicalPoly_succ_iff_fwdDiff {V G : Type*} [AddCommGroup V] [AddCommGroup G]
    {D : ℕ} (P : V → G) :
    IsNonclassicalPoly (D + 1) P ↔ ∀ v, IsNonclassicalPoly D (fwdDiff v P) := by
  constructor
  · intro hP v h x
    rw [← cubeDiff_cons]
    exact hP _ _
  · intro hP h x
    rw [← Fin.cons_self_tail h, cubeDiff_cons]
    exact hP _ _ _

theorem isNonclassicalPoly_add {V G : Type*} [AddCommGroup V]
    [AddCommGroup G] {D : ℕ} {P Q : V → G} (hP : IsNonclassicalPoly D P)
    (hQ : IsNonclassicalPoly D Q) : IsNonclassicalPoly D (fun x => P x + Q x) := by
  have h := hP.sub (hQ.zsmul (-1))
  simpa [sub_eq_add_neg] using h

variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]

theorem isNonclassicalPoly_multilinear_affine {j : ℕ}
    (M : (Fin j → V) →ₘₗ[ZMod p] ZMod p) :
    ∀ (m : ℕ) (A : Finset (Fin j)) (a : Fin j → V), A.card ≤ m →
      IsNonclassicalPoly m (fun x => M (fun i => a i + if i ∈ A then x else 0)) := by
  intro m
  induction m with
  | zero =>
    intro A a hA
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hA)]
    simpa using B0105.isNonclassicalPoly_const (Z := V) 0 (M a)
  | succ m ih =>
    intro A a hA
    refine (isNonclassicalPoly_succ_iff_fwdDiff _).2 fun v => ?_
    have key : fwdDiff v (fun x => M (fun i => a i + if i ∈ A then x else 0)) =
        fun x => ∑ B ∈ A.powerset.erase ∅,
          M (fun i => (if i ∈ B then v else a i) + if i ∈ A \ B then x else 0) := by
      funext x
      have hm : (fun i => a i + if i ∈ A then x + v else 0) =
          (fun i => if i ∈ A then v else 0) + (fun i => a i + if i ∈ A then x else 0) := by
        funext i
        by_cases hi : i ∈ A
        · simp only [hi, Pi.add_apply]
          simp only [↓reduceIte]
          abel
        · simp [hi]
      show M (fun i => a i + if i ∈ A then x + v else 0) -
        M (fun i => a i + if i ∈ A then x else 0) = _
      rw [hm, M.map_add_univ, ← sum_subset (subset_univ A.powerset) ?_,
        ← add_sum_erase _ _ (empty_mem_powerset A), piecewise_empty, add_sub_cancel_left]
      · refine sum_congr rfl fun B hB => ?_
        have hBA : B ⊆ A := mem_powerset.1 (mem_of_mem_erase hB)
        congr 1
        funext i
        by_cases hiB : i ∈ B
        · simp [Finset.piecewise, hiB, hBA hiB]
        · by_cases hiA : i ∈ A <;> simp [Finset.piecewise, hiB, hiA]
      · intro s _ hs
        obtain ⟨i, his, hiA⟩ := not_subset.1 fun h => hs (mem_powerset.2 h)
        exact M.map_coord_zero i (by simp [Finset.piecewise, his, hiA])
    rw [key]
    refine IsNonclassicalPoly.sum _ fun B hB => ih _ _ ?_
    have hBA : B ⊆ A := mem_powerset.1 (mem_of_mem_erase hB)
    have hB0 : 0 < B.card := card_pos.2 (nonempty_iff_ne_empty.2 (ne_of_mem_erase hB))
    have := card_sdiff_add_card_eq_card hBA
    omega

theorem isNonclassicalPoly_diagonal_add_sub {j : ℕ} (M : (Fin j → V) →ₘₗ[ZMod p] ZMod p)
    (a : Fin j → V) :
    IsNonclassicalPoly (j - 1) (fun x => M ((fun _ => x) + a) - M (fun _ => x)) := by
  classical
  have key : (fun x => M ((fun _ => x) + a) - M (fun _ => x)) = fun x =>
      ∑ B ∈ (univ : Finset (Finset (Fin j))).erase univ,
        M (fun i => (if i ∈ B then 0 else a i) + if i ∈ B then x else 0) := by
    funext x
    rw [M.map_add_univ, ← add_sum_erase _ _ (mem_univ univ), piecewise_univ,
      add_sub_cancel_left]
    refine sum_congr rfl fun B _ => ?_
    congr 1
    funext i
    by_cases hi : i ∈ B <;> simp [Finset.piecewise, hi]
  rw [key]
  refine IsNonclassicalPoly.sum _ fun B hB => isNonclassicalPoly_multilinear_affine M _ B _ ?_
  have h1 := (Finset.card_lt_iff_ne_univ _).2 (ne_of_mem_erase hB)
  rw [Fintype.card_fin] at h1
  omega

omit [Module (ZMod p) V] in
theorem expect_toCircle_addMonoidHom [Fintype V] (φ : V →+ ZMod p) :
    𝔼 w, (AddCircle.toCircle (toCircle p (φ w)) : ℂ) = if ∀ w, φ w = 0 then 1 else 0 := by
  classical
  let ψ : AddChar V ℂ :=
    { toFun := fun w => (AddCircle.toCircle (toCircle p (φ w)) : ℂ)
      map_zero_eq_one' := by
        simp only [map_zero, toCircle_zero]
        exact B0057.coe_toCircle_zero
      map_add_eq_mul' := fun a b => by
        simp only [map_add, toCircle_add]
        exact B0057.coe_toCircle_add _ _ }
  have hψ : ∀ w, ψ w = (AddCircle.toCircle (toCircle p (φ w)) : ℂ) := fun w => rfl
  simp only [← hψ]
  split_ifs with hφ
  · have h1 : ∀ w, ψ w = 1 := fun w => by
      rw [hψ, hφ w, toCircle_zero]
      exact B0057.coe_toCircle_zero
    simp only [h1]
    exact Finset.expect_const univ_nonempty _
  · push Not at hφ
    obtain ⟨w₀, hw₀⟩ := hφ
    have hne : ψ ≠ 0 := by
      intro h1
      have h2 : ψ w₀ = 1 := by rw [h1]; rfl
      rw [hψ, ← B0057.coe_toCircle_zero] at h2
      have h3 := AddCircle.injective_toCircle one_ne_zero (Subtype.ext h2)
      exact hw₀ ((toCircle_eq_zero_iff _).1 h3)
    rw [Finset.expect_eq_sum_div_card, AddChar.sum_eq_zero_iff_ne_zero.2 hne, zero_div]

end

end B0161
