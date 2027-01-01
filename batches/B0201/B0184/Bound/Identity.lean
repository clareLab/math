module

public import B0184.Bound.Divergence

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

theorem sum_mul_log_law {Ω α : Type} [Fintype Ω] {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (f : Ω → α) :
    ∑ ω, μ ω * log (law μ f (f ω)) = -entropy μ f := by
  rw [entropy_eq hμ, ← sum_neg_distrib]
  exact sum_congr rfl fun ω _ => by ring

variable {A : Type} [Fintype A] {P : Table A A} (r : Extension P)

omit [Fintype A] in
theorem deficit_eq_parts :
    r.ingletonDeficit =
      ∑ ω, r.μ ω * (log (rowLaw r r.C (r.X ω) (r.C ω)) -
        log (recMass r r.C (r.X ω, r.Y ω) (r.C ω)) + log (colLaw r r.C (r.Y ω) (r.C ω)) -
        log (recMass r r.C (r.X ω, r.Y ω) (r.C ω))) +
      ∑ ω, r.μ ω * (log (rowLaw r r.D (r.X ω) (r.D ω)) -
        log (recMass r r.D (r.X ω, r.Y ω) (r.D ω)) + log (colLaw r r.D (r.Y ω) (r.D ω)) -
        log (recMass r r.D (r.X ω, r.Y ω) (r.D ω))) -
      ∑ ω, r.μ ω * (log (law r.μ r.X (r.X ω)) - log (P (r.X ω, r.Y ω)) +
        log (law r.μ r.Y (r.Y ω)) - log (P (r.X ω, r.Y ω))) -
      ∑ ω, r.μ ω * (log (law r.μ (fun ω => (r.C ω, r.D ω)) (r.C ω, r.D ω)) -
        log (recMass r r.C (r.X ω, r.Y ω) (r.C ω)) - log (recMass r r.D (r.X ω, r.Y ω) (r.D ω)) +
        log (P (r.X ω, r.Y ω))) := by
  have hμ := r.isLaw.1
  have hZ : ∀ ω, P (r.X ω, r.Y ω) =
      law r.μ (fun ω => (r.X ω, r.Y ω)) (r.X ω, r.Y ω) := fun ω =>
    (congrFun r.marginal _).symm
  simp only [hZ, rowLaw, colLaw, recMass, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  rw [sum_mul_log_law hμ (fun ω => (r.X ω, r.C ω)),
    sum_mul_log_law hμ (fun ω => ((r.X ω, r.Y ω), r.C ω)),
    sum_mul_log_law hμ (fun ω => (r.Y ω, r.C ω)),
    sum_mul_log_law hμ (fun ω => (r.X ω, r.D ω)),
    sum_mul_log_law hμ (fun ω => ((r.X ω, r.Y ω), r.D ω)),
    sum_mul_log_law hμ (fun ω => (r.Y ω, r.D ω)),
    sum_mul_log_law hμ r.X, sum_mul_log_law hμ r.Y,
    sum_mul_log_law hμ (fun ω => (r.X ω, r.Y ω)),
    sum_mul_log_law hμ (fun ω => (r.C ω, r.D ω))]
  have e1 : entropy r.μ (fun ω => (r.X ω, r.Y ω, r.C ω)) =
      entropy r.μ (fun ω => ((r.X ω, r.Y ω), r.C ω)) :=
    entropy_congr hμ fun _ _ _ _ => by simp only [Prod.mk.injEq, and_assoc]
  have e2 : entropy r.μ (fun ω => (r.X ω, r.Y ω, r.D ω)) =
      entropy r.μ (fun ω => ((r.X ω, r.Y ω), r.D ω)) :=
    entropy_congr hμ fun _ _ _ _ => by simp only [Prod.mk.injEq, and_assoc]
  simp only [Extension.ingletonDeficit, Extension.costT, mutualInfo, condMutualInfo, e1, e2]
  ring

end B0184
