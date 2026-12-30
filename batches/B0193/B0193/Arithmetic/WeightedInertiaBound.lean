module

public import B0193.Arithmetic.OrdinaryDescentKernel
public import B0193.Arithmetic.RelativeInertiaRepresentatives
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

public section

open scoped Pointwise

namespace B0193

theorem continuous_module_eq (p : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M]
    [TopologicalSpace M] [T2Space M] :
    ∀ μ : Module (PadicInt p) M, letI := μ
      ContinuousSMul (PadicInt p) M →
      ∀ ν : Module (PadicInt p) M, letI := ν
        ContinuousSMul (PadicInt p) M → μ = ν := by
  intro μ hμ ν hν
  let := μ
  let : ContinuousSMul (PadicInt p) M := hμ
  let := ν
  let : ContinuousSMul (PadicInt p) M := hν
  apply Module.ext'
  intro a x
  induction a using PadicInt.denseRange_intCast.induction_on
  · apply isClosed_eq <;> fun_prop
  · rename_i n
    simp only [Int.cast_smul_eq_zsmul]

theorem weighted_inertia_bound : Statements.WeightedInertiaBound := by
  intro p d hp K Ω _ _ _ _ _ π cπ D _ _ _ _ q cq sq ℓ eq n ι _ P G B hP hQ W Y μ cμ ν cν
  let J := q.ker
  let : T2Space (Multiplicative (PadicInt p)) := inferInstanceAs (T2Space (PadicInt p))
  have cJ : IsClosed (J : Set G) := isClosed_eq cq (continuous_const (y := 1))
  let : CompactSpace J := isCompact_iff_compactSpace.mp cJ.isCompact
  let δ := (MonoidHom.snd (Multiplicative (PadicInt p)) D).comp q
  have cδ : Continuous δ := continuous_snd.comp cq
  have hJ (g : G) : g ∈ J ↔ ℓ (π g).toAdd = 0 ∧ δ g = 1 := by
    rw [← eq]
    change q g = 1 ↔ (q g).1 = 1 ∧ (q g).2 = 1
    exact Prod.ext_iff
  obtain ⟨R, hR, hcover⟩ := relative_inertia_representatives p d K Ω π D q cq sq n ι P
    (fun i => ⟨(hP i).1, (hP i).2.1, (hP i).2.2.1⟩) hQ
  let A := Σ i, Fin (B i).index
  have he (a : A) : latticeImage π ((R a).inertia G) = latticeImage π ((P a.1).inertia G) := by
    have e (H : Subgroup G) : latticeImage π H =
        Submodule.span (PadicInt p) (Multiplicative.toAdd '' (H.map π : Set _)) := by
      change latticeImage π H = Submodule.span (PadicInt p)
        (Multiplicative.toAdd '' (π '' (H : Set G)))
      rw [Set.image_image]
      rfl
    rw [e, e, (hR a).2.2.2]
  have hr (a : A) : (R a).IsMaximal ∧ (p : integralClosure ℤ Ω) ∈ R a ∧
      ∃ g ∈ (R a).inertia G, ℓ (π g).toAdd ≠ 0 := by
    obtain ⟨g, hg, hn⟩ := (hP a.1).2.2.2
    have hm : π g ∈ ((R a).inertia G).map π := by
      rw [(hR a).2.2.2]
      exact ⟨g, hg, rfl⟩
    obtain ⟨t, ht, et⟩ := hm
    refine ⟨(hR a).1, (hR a).2.1, t, ht, ?_⟩
    rw [et, ← eq]
    exact hn
  obtain ⟨μ', cμ', hu⟩ :=
    ordinary_descent_kernel p d K Ω π cπ D δ cδ ℓ J cJ hJ A R hr hcover
  let N := abelianProPKernel p (relativeRelations π J)
  let : TotallySeparatedSpace (J ⧸ N) :=
    (abelian_pro_p_quotient p J (relativeRelations π J)).2.2.2.1
  let : T2Space W := inferInstanceAs (T2Space (J ⧸ N))
  have hμ : μ' = μ := continuous_module_eq p W μ' cμ' μ cμ
  subst μ'
  obtain ⟨f, cf, sf, hf, _, fg, h⟩ := hu ν cν
  refine ⟨f, cf, sf, hf, fg, h.trans ?_⟩
  unfold A
  rw [Fintype.sum_sigma]
  refine Finset.sum_le_sum fun i _ => ?_
  let k := Module.finrank (PadicInt p) (latticeImage π ((P i).inertia G)) - 1
  refine le_of_eq (Eq.trans (b := ∑ _j : Fin (B i).index, k) ?_ ?_)
  · apply Finset.sum_congr rfl
    intro j _
    rw [he ⟨i, j⟩]
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

end B0193
