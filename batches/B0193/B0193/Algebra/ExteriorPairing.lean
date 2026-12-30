module

public import B0193.Algebra.CommutatorPairing
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic.FinCases

public section

namespace B0193

variable {V M : Type} [AddCommGroup V] [AddCommGroup M]
  [TopologicalSpace V] [TopologicalSpace M] [T2Space M]
  (p : ℕ) [Fact p.Prime] [Module (PadicInt p) V] [Module (PadicInt p) M]
  [ContinuousSMul (PadicInt p) V] [ContinuousSMul (PadicInt p) M]

theorem exterior_pairing (B : V → V → M) (hs : ∀ u v, B v u = -B u v)
    (hz : ∀ v, B v v = 0) (ha : ∀ u v w, B (u + v) w = B u w + B v w)
    (hc : ∀ w, Continuous (fun v => B v w)) :
    ∃ f : (⋀[PadicInt p]^2 V) →ₗ[PadicInt p] M,
      ∀ v : Fin 2 → V, f (exteriorPower.ιMulti (PadicInt p) 2 v) = B (v 0) (v 1) := by
  have hl (c : PadicInt p) (v w : V) : B (c • v) w = c • B v w := by
    let l : V →+ M := AddMonoidHom.mk' (fun x => B x w) (fun x y => ha x y w)
    refine DenseRange.induction_on PadicInt.denseRange_natCast c ?_ ?_
    · exact isClosed_eq ((hc w).comp (continuous_id.smul continuous_const))
        (continuous_id.smul continuous_const)
    · intro n
      simp only [Nat.cast_smul_eq_nsmul]
      exact map_nsmul l n v
  have hr (c : PadicInt p) (v w : V) : B v (c • w) = c • B v w := by
    rw [hs (c • w), hl, hs v w, smul_neg, neg_neg]
  have hb (u v w : V) : B u (v + w) = B u v + B u w := by
    rw [hs (v + w), ha, hs u v, hs u w, ← neg_add, neg_neg]
  let F : V [⋀^Fin 2]→ₗ[PadicInt p] M :=
    { toFun := fun v => B (v 0) (v 1)
      map_update_add' := by
        intro _ v i x y
        fin_cases i <;> simp [ha, hb]
      map_update_smul' := by
        intro _ v i c x
        fin_cases i <;> simp [hl, hr]
      map_eq_zero_of_eq' := by
        intro v i j h hn
        have hv : v 0 = v 1 := by
          fin_cases i <;> fin_cases j <;> first | exact h | exact h.symm | exact (hn rfl).elim
        rw [hv, hz] }
  exact ⟨exteriorPower.alternatingMapLinearEquiv F,
    fun v => exteriorPower.alternatingMapLinearEquiv_apply_ιMulti F v⟩

end B0193
