module

public import B0057.Difference
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace B0133

open Finset B0057 B0057.Statements
open scoped BigOperators

theorem cubeDiff_fin_zero {V G : Type*} [AddCommGroup V] [AddCommGroup G] (P : V → G)
    (h : Fin 0 → V) (x : V) : cubeDiff P h x = P x := by
  rw [cubeDiff_eq_mixedDiff, univ_eq_empty, mixedDiff_empty]

theorem cubeDiff_sub_fun {V G : Type*} [AddCommGroup V] [AddCommGroup G] {k : ℕ} (P Q : V → G)
    (h : Fin k → V) (x : V) : cubeDiff (P - Q) h x = cubeDiff P h x - cubeDiff Q h x := by
  simp only [cubeDiff, Pi.sub_apply, smul_sub, sum_sub_distrib]

theorem eq_zero_of_cubeDiff_single {q r : ℕ} [NeZero q] {G : Type*} [AddCommGroup G] :
    ∀ (D : ℕ) (P : (Fin r → ZMod q) → G), IsNonclassicalPoly D P →
      (∀ d, d ≤ D → ∀ τ : Fin d → Fin r,
        cubeDiff P (fun i => Pi.single (τ i) (1 : ZMod q)) 0 = 0) → P = 0 := by
  intro D
  induction D with
  | zero =>
    intro P hP h0
    funext x
    rw [eq_of_isNonclassicalPoly_zero hP x 0]
    have := h0 0 le_rfl Fin.elim0
    rwa [cubeDiff_fin_zero] at this
  | succ D ih =>
    intro P hP h0
    have hinv : ∀ i : Fin r, ∀ x, P (x + Pi.single i 1) = P x := by
      intro i
      have hQ := ih (fwdDiff (Pi.single i 1) P) ((isNonclassicalPoly_succ_iff P).1 hP _) (by
        intro d hd τ
        rw [← cubeDiff_cons]
        have e : (Fin.cons (Pi.single i (1 : ZMod q)) (fun j => Pi.single (τ j) (1 : ZMod q)) :
            Fin (d + 1) → Fin r → ZMod q) =
            fun l => Pi.single ((Fin.cons i τ : Fin (d + 1) → Fin r) l) 1 := by
          funext l
          refine Fin.cases ?_ (fun l => ?_) l <;> simp
        rw [e]
        exact h0 (d + 1) (by omega) (Fin.cons i τ))
      intro x
      have := congrFun hQ x
      simp only [fwdDiff, Pi.zero_apply] at this
      exact sub_eq_zero.1 this
    have hnat : ∀ i : Fin r, ∀ (m : ℕ) x, P (x + m • Pi.single i 1) = P x := by
      intro i m
      induction m with
      | zero => intro x; simp
      | succ m ihm => intro x; rw [succ_nsmul, ← add_assoc, hinv, ihm]
    have hsum : ∀ (S : Finset (Fin r)) (u : Fin r → ℕ),
        P (∑ i ∈ S, u i • Pi.single i (1 : ZMod q)) = P 0 := by
      intro S u
      induction S using Finset.induction_on with
      | empty => simp
      | insert j S hj ihS => rw [sum_insert hj, add_comm, hnat, ihS]
    funext x
    have hx : x = ∑ i, (x i).val • (Pi.single i (1 : ZMod q) : Fin r → ZMod q) := by
      funext l
      rw [Finset.sum_apply, Finset.sum_eq_single l]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · simp
    rw [Pi.zero_apply, hx, hsum]
    have := h0 0 (Nat.zero_le _) Fin.elim0
    rwa [cubeDiff_fin_zero] at this

end B0133
