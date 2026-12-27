module

public import B0151.Game.FinDim
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

namespace B0151

open B0040 B0064

theorem apply_apply_eq_zero_of_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {P Q : H →L[ℂ] H} (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hPQ : Commute P Q) {ψ : H} (h : inner ℂ ψ (P (Q ψ)) = 0) : P (Q ψ) = 0 := by
  have hs : ∀ (T : H →L[ℂ] H), IsStarProjection T → ∀ u v, inner ℂ (T u) v = inner ℂ u (T v) := by
    intro T hT u v
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      hT.isSelfAdjoint.star_eq]
  have hi : ∀ (T : H →L[ℂ] H), IsStarProjection T → ∀ u, T (T u) = T u := fun T hT u =>
    congrArg (fun S : H →L[ℂ] H => S u) hT.isIdempotentElem.eq
  have hc : ∀ u, P (Q u) = Q (P u) := fun u => congrArg (fun S : H →L[ℂ] H => S u) hPQ.eq
  rw [← inner_self_eq_zero (𝕜 := ℂ), hs P hP, hi P hP, hc, hs Q hQ, hi Q hQ, ← hc]
  exact h

namespace HasPerfectCommutingStrategy

variable {m : ℕ} {X : Instance m}

theorem hasOpSol (hm : 0 < m) (h : HasPerfectCommutingStrategy X) : X.toLin.HasOpSol := by
  obtain ⟨H, _, _, _, ψ, A, B, hψ, hA, hAs, hB, hBs, hcomm, hvan⟩ := h
  let T : AlgebraicStrategy X H :=
    { A := fun i y => (A i y : H →ₗ[ℂ] H)
      B := fun x a => (B x a : H →ₗ[ℂ] H)
      ψ := ψ
      sum_A := fun i => LinearMap.ext fun v => by
        have := congrArg (fun S : H →L[ℂ] H => S v) (hAs i)
        simpa [LinearMap.sum_apply] using this
      sum_B := fun x => LinearMap.ext fun v => by
        have := congrArg (fun S : H →L[ℂ] H => S v) (hBs x)
        simpa [LinearMap.sum_apply] using this
      comm := fun i y x a => LinearMap.ext fun v =>
        congrArg (fun S : H →L[ℂ] H => S v) (hcomm i y x a).eq
      vanish := fun i y x a hl =>
        apply_apply_eq_zero_of_inner (hA i y) (hB x a) (hcomm i y x a) (hvan i y x a hl) }
  have hψ0 : ψ ≠ 0 := fun h0 => by simp [h0] at hψ
  have : Nontrivial T.span :=
    ⟨⟨⟨ψ, T.ψ_mem_span⟩, 0, fun h => hψ0 (congrArg Subtype.val h)⟩⟩
  exact LinList.hasOpSol_of_isSol_units hm X.toLin (T.isSol hm)

end HasPerfectCommutingStrategy

end B0151
