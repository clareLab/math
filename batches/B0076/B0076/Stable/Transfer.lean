module

public import B0076.Stable.Evaluation

@[expose] public section

namespace B0076

open Polynomial

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]

theorem evalAt_pderiv_eq_sum {F : MvPolynomial σ ℂ[X]} {G : MvPolynomial τ ℂ[X]} (φ : ℂ → ℂ)
    (ψ : ℂ → (τ → ℂ) → σ → ℂ) (i : τ) (w : σ → ℂ)
    (hψ : ∀ x z (s : ℂ), ψ x (fun k => z k + s * (Pi.single i (1 : ℂ) : τ → ℂ) k) =
      fun k => ψ x z k + s * w k)
    (h : ∀ x z, evalAt F (φ x) (ψ x z) = evalAt G x z) (x : ℂ) (z : τ → ℂ) :
    evalAt (MvPolynomial.pderiv i G) x z =
      ∑ k, w k * evalAt (MvPolynomial.pderiv k F) (φ x) (ψ x z) := by
  have hline : restrictLine F (φ x) (ψ x z) w = restrictLine G x z (Pi.single i 1) := by
    refine Polynomial.funext fun s => ?_
    rw [eval_restrictLine, eval_restrictLine, ← h, hψ]
  have hd := congrArg (fun p => (derivative p).eval 0) hline
  simp only [derivative_restrictLine_single] at hd
  simp only [derivative_restrictLine, eval_finsetSum, eval_smul, eval_restrictLine, zero_mul,
    add_zero, smul_eq_mul] at hd
  exact hd.symm

theorem evalAt_prodOneSubPderiv_eq_of_mem {F : MvPolynomial σ ℂ[X]} {G : MvPolynomial τ ℂ[X]}
    (φ : ℂ → ℂ) (ψ : ℂ → (τ → ℂ) → σ → ℂ) (e : τ → σ) (L : List τ)
    (hψ : ∀ i ∈ L, ∀ x z (s : ℂ), ψ x (fun k => z k + s * (Pi.single i (1 : ℂ) : τ → ℂ) k) =
      fun k => ψ x z k + s * (Pi.single (e i) (1 : ℂ) : σ → ℂ) k)
    (h : ∀ x z, evalAt F (φ x) (ψ x z) = evalAt G x z) (x : ℂ) (z : τ → ℂ) :
    evalAt (prodOneSubPderiv (L.map e) F) (φ x) (ψ x z) = evalAt (prodOneSubPderiv L G) x z := by
  induction L generalizing x z with
  | nil => exact h x z
  | cons i L ih =>
    have ih' := ih fun j hj => hψ j (List.mem_cons_of_mem i hj)
    rw [List.map_cons, prodOneSubPderiv_cons, prodOneSubPderiv_cons, evalAt_sub, evalAt_sub,
      ih', evalAt_pderiv_eq_sum φ ψ i _ (hψ i List.mem_cons_self) ih' x z]
    congr 1
    rw [Finset.sum_eq_single (e i)]
    · simp
    · intro k _ hk
      simp [hk]
    · intro h'
      exact absurd (Finset.mem_univ _) h'

omit [Fintype σ] [DecidableEq σ] in
theorem prodOneSubPderiv_perm {L₁ L₂ : List σ} (hL : L₁.Perm L₂) (Q : MvPolynomial σ ℂ[X]) :
    prodOneSubPderiv L₁ Q = prodOneSubPderiv L₂ Q := by
  have : LeftCommutative (fun (i : σ) (p : MvPolynomial σ ℂ[X]) => p - MvPolynomial.pderiv i p) :=
    ⟨fun i j p => by
      simp only [map_sub, MvPolynomial.pderiv_comm i j]
      abel⟩
  exact hL.foldr_eq Q

end B0076
