module

public import B0138.Bias.Jensen
public import Mathlib.LinearAlgebra.Multilinear.Curry
public import Mathlib.LinearAlgebra.Quotient.Card
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace B0138

open Finset

variable {K W U : Type} [Field K] [Fintype K] [AddCommGroup W] [Module K W] [Fintype W]
  [AddCommGroup U] [Module K U]

omit [Fintype K] in
theorem card_field_le_card_of_ne_zero {M : Type} [AddCommGroup M] [Module K M] [Finite M]
    {v : M} (hv : v ≠ 0) : Nat.card K ≤ Nat.card M := by
  refine Nat.card_le_card_of_injective (fun c : K => c • v) fun c c' h => ?_
  by_contra hne
  apply hv
  have h1 : (c - c') • v = 0 := by
    rw [sub_smul]
    exact sub_eq_zero.2 h
  calc v = (c - c')⁻¹ • ((c - c') • v) := by
        rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hne), one_smul]
    _ = 0 := by rw [h1, smul_zero]

theorem card_mul_card_submodule_le {S : Submodule K W} (hS : S ≠ ⊤) :
    Fintype.card K * Nat.card S ≤ Fintype.card W := by
  obtain ⟨w, hw⟩ : ∃ w : W, w ∉ S := by
    by_contra h
    push Not at h
    exact hS (eq_top_iff.2 fun w _ => h w)
  have hq : (Submodule.Quotient.mk w : W ⧸ S) ≠ 0 := by
    rwa [Ne, Submodule.Quotient.mk_eq_zero]
  have _ : Finite (W ⧸ S) := Finite.of_surjective S.mkQ (Submodule.mkQ_surjective S)
  have h1 := card_field_le_card_of_ne_zero (K := K) hq
  have h2 := Submodule.card_eq_card_quotient_mul_card S
  rw [← Nat.card_eq_fintype_card (α := W), h2, ← Nat.card_eq_fintype_card (α := K)]
  rw [mul_comm (Nat.card S)]
  exact Nat.mul_le_mul_right _ h1

theorem card_mul_card_zero_le [DecidableEq U] :
    ∀ (k : ℕ) (M : (Fin k → W) →ₘₗ[K] U), M ≠ 0 →
      Fintype.card K * #(univ.filter fun h : Fin k → W => M h = 0) ≤
        k * Fintype.card W ^ k
  | 0, M, hM => by
    have h0 : (univ.filter fun h : Fin 0 → W => M h = 0) = ∅ := by
      refine filter_false_of_mem fun h _ hh => hM ?_
      ext x
      rw [show x = h from Subsingleton.elim _ _, hh]
      rfl
    rw [h0, card_empty, mul_zero]
    exact Nat.zero_le _
  | k + 1, M, hM => by
    classical
    let S := LinearMap.ker M.curryLeft
    have hS : S ≠ ⊤ := by
      intro hS
      apply hM
      ext h
      have hx : h 0 ∈ S := hS ▸ Submodule.mem_top
      have h1 : M.curryLeft (h 0) = 0 := LinearMap.mem_ker.1 hx
      rw [← Fin.cons_self_tail h, ← MultilinearMap.curryLeft_apply, h1]
      rfl
    have hcount : #(univ.filter fun h : Fin (k + 1) → W => M h = 0) =
        ∑ x : W, #(univ.filter fun h' : Fin k → W => M (Fin.cons x h') = 0) := by
      rw [← card_filter_prod_eq_sum (fun (h' : Fin k → W) (x : W) => M (Fin.cons x h') = 0)]
      let e : (Fin (k + 1) → W) ≃ (Fin k → W) × W :=
        { toFun := fun h => (Fin.tail h, h 0)
          invFun := fun q => Fin.cons q.2 q.1
          left_inv := fun h => Fin.cons_self_tail h
          right_inv := fun q => by simp }
      refine card_equiv e fun h => ?_
      simp only [mem_filter, mem_univ, true_and]
      show M h = 0 ↔ M (Fin.cons (h 0) (Fin.tail h)) = 0
      rw [Fin.cons_self_tail]
    rw [hcount, mul_sum]
    have hsplit := sum_filter_add_sum_filter_not (univ : Finset W) (fun x => x ∈ S)
      (fun x => Fintype.card K * #(univ.filter fun h' : Fin k → W => M (Fin.cons x h') = 0))
    rw [← hsplit]
    have hin : ∑ x ∈ univ.filter (fun x => x ∈ S),
        Fintype.card K * #(univ.filter fun h' : Fin k → W => M (Fin.cons x h') = 0) ≤
          Fintype.card W * Fintype.card W ^ k := by
      calc _ ≤ ∑ _x ∈ univ.filter (fun x => x ∈ S), Fintype.card K * Fintype.card W ^ k := by
            refine sum_le_sum fun x _ => Nat.mul_le_mul_left _ ?_
            calc _ ≤ Fintype.card (Fin k → W) := card_le_univ _
              _ = Fintype.card W ^ k := by simp
        _ = Fintype.card K * #(univ.filter fun x => x ∈ S) * Fintype.card W ^ k := by
            rw [sum_const, smul_eq_mul]
            ring
        _ ≤ Fintype.card W * Fintype.card W ^ k := by
            refine Nat.mul_le_mul_right _ ?_
            have h3 := card_mul_card_submodule_le hS
            rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at h3
    have hout : ∑ x ∈ univ.filter (fun x => x ∉ S),
        Fintype.card K * #(univ.filter fun h' : Fin k → W => M (Fin.cons x h') = 0) ≤
          Fintype.card W * (k * Fintype.card W ^ k) := by
      calc _ ≤ ∑ _x ∈ univ.filter (fun x => x ∉ S), k * Fintype.card W ^ k := by
            refine sum_le_sum fun x hx => ?_
            have hx' : M.curryLeft x ≠ 0 := fun h0 => (mem_filter.1 hx).2 h0
            have h4 := card_mul_card_zero_le k (M.curryLeft x) hx'
            exact h4
        _ ≤ ∑ _x : W, k * Fintype.card W ^ k := sum_le_sum_of_subset (filter_subset _ _)
        _ = Fintype.card W * (k * Fintype.card W ^ k) := by rw [sum_const, card_univ, smul_eq_mul]
    calc _ ≤ Fintype.card W * Fintype.card W ^ k + Fintype.card W * (k * Fintype.card W ^ k) :=
          Nat.add_le_add hin hout
      _ = (k + 1) * Fintype.card W ^ (k + 1) := by ring

theorem card_mul_kernelCount_le [DecidableEq K] (T : (Fin 4 → W) →ₘₗ[K] K) (hT : T ≠ 0) :
    Fintype.card K * #(univ.filter fun h : Fin 3 → W => ∀ y, T (Fin.snoc h y) = 0) ≤
      3 * Fintype.card W ^ 3 := by
  classical
  have hM : T.curryRight ≠ 0 := by
    intro h0
    apply hT
    ext h
    rw [← Fin.snoc_init_self h, ← MultilinearMap.curryRight_apply, h0]
    rfl
  have h1 := card_mul_card_zero_le 3 T.curryRight hM
  have h2 : (univ.filter fun h : Fin 3 → W => ∀ y, T (Fin.snoc h y) = 0) =
      univ.filter fun h : Fin 3 → W => T.curryRight h = 0 := by
    ext h
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro hh
      ext y
      exact hh y
    · intro hh y
      have := LinearMap.congr_fun hh y
      rwa [MultilinearMap.curryRight_apply] at this
  rw [h2]
  convert h1

end B0138
