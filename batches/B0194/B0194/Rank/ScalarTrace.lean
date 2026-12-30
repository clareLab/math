module

public import B0194.Rank.CenterInduction

@[expose] public noncomputable section

namespace B0194

open scoped InnerProductSpace InnerProduct Classical

variable {ι κ G : Type*} [Group G] [Fintype ι] [Fintype κ] {k : Subfield ℂ}

theorem centerTrace_one (x : L2 G) : (centerTrace x : G → ℂ) 1 = (x : G → ℂ) 1 := by
  simpa using sum_centerTrace {1} (by simp) x

theorem centerRank_one (A : Matrix ι κ (MonoidAlgebra ℂ G)) :
    (centerRank A : G → ℂ) 1 = (vnRank A : ℂ) := by
  rw [centerRank, centerDimension, lp.coeFn_sum, Finset.sum_apply, vnRank_eq_vnDim,
    opRange_eq_range, vnDim, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [centerTrace_one]
  let X := (convolveCLM A).range.topologicalClosure
  let v : L2 (ι × G) := lp.single 2 (i, (1 : G)) (1 : ℂ)
  have he := X.starProjection_inner_eq_zero v _ (X.starProjection_apply_mem v)
  rw [inner_sub_left, sub_eq_zero] at he
  change (X.starProjection v : ι × G → ℂ) (i, 1) = ((‖X.starProjection v‖ ^ 2 : ℝ) : ℂ)
  rw [← inner_single_one_left, he, inner_self_eq_norm_sq_to_K]
  simp

def HasInfiniteConjugacyClasses (G : Type*) [Group G] : Prop :=
  ∀ g : G, g ≠ 1 → (Set.range fun h : G => h * g * h⁻¹).Infinite

theorem eq_of_infinite_conjugacy_classes (h : HasInfiniteConjugacyClasses G) {v w : L2 G}
    (hv : ∀ g y : G, (v : G → ℂ) (g * y * g⁻¹) = (v : G → ℂ) y)
    (hw : ∀ g y : G, (w : G → ℂ) (g * y * g⁻¹) = (w : G → ℂ) y)
    (he : (v : G → ℂ) 1 = (w : G → ℂ) 1) : v = w := by
  rw [← sub_eq_zero]
  apply eq_zero_of_conj_invariant
  · intro g y
    simp only [lp.coeFn_sub, Pi.sub_apply, hv, hw]
  · intro S hs
    refine Finset.sum_eq_zero fun g hg => ?_
    have hg' : g = 1 := by
      by_contra hn
      exact h g hn (S.finite_toSet.subset (by rintro _ ⟨b, rfl⟩; exact hs b g hg))
    subst g
    exact sub_eq_zero.mpr he

theorem centerRank_of_infinite_conjugacy_classes (h : HasInfiniteConjugacyClasses G)
    (A : Matrix ι κ (MonoidAlgebra ℂ G)) :
    centerRank A = (vnRank A : ℂ) • centerTrace (lp.single 2 (1 : G) (1 : ℂ)) := by
  apply eq_of_infinite_conjugacy_classes h (centerDimension_invariant _)
  · intro g y
    simp only [lp.coeFn_smul, Pi.smul_apply, centerTrace_invariant]
  · refine (centerRank_one A).trans ?_
    rw [lp.coeFn_smul, Pi.smul_apply, centerTrace_one]
    simp

theorem average_idempotent (F : Subgroup G) [Fintype F] (k : Subfield ℂ) :
    average F k * average F k = average F k := by
  have he (f : F) : MonoidAlgebra.single (f : G) (1 : k) * average F k = average F k := by
    rw [average, Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft f) _ _ fun a => by
      rw [MonoidAlgebra.single_mul_single, one_mul]
      rfl
  have hm (f : F) :
      MonoidAlgebra.single (f : G) (Fintype.card F : k)⁻¹ * average F k =
        (Fintype.card F : k)⁻¹ • average F k := by
    conv_rhs => rw [← he f, ← smul_mul_assoc, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  conv_lhs => lhs; unfold average
  rw [Finset.sum_mul, Finset.sum_congr rfl fun f _ => hm f, Finset.sum_const,
    Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul, mul_inv_cancel₀, one_smul]
  exact_mod_cast Fintype.card_ne_zero

theorem centerValuedAtiyah_of_infinite_conjugacy_classes (h : HasInfiniteConjugacyClasses G)
    (hr : rankGroup k G = finiteOrderGroup G) : CenterValuedAtiyah k G := by
  let e := centerTrace (lp.single 2 (1 : G) (1 : ℂ))
  let f : ℝ →+ L2 G :=
    { toFun := fun x => (x : ℂ) • e
      map_zero' := by simp
      map_add' := by intros; simp [add_smul] }
  have hl : finiteOrderGroup G ≤ (centerTraceGroup k G).comap f := by
    rw [finiteOrderGroup, AddSubgroup.closure_le]
    rintro _ ⟨H, hH, rfl⟩
    let := Fintype.ofFinite H
    change ((1 / (Nat.card H : ℝ) : ℝ) : ℂ) • e ∈ centerTraceGroup k G
    rw [Nat.card_eq_fintype_card]
    let M : Mat (MonoidAlgebra ℂ G) 1 1 := fun _ _ => average H ℂ
    rw [← vnRank_average M (F := H) rfl]
    change (vnRank M : ℂ) • centerTrace _ ∈ _
    rw [← centerRank_of_infinite_conjugacy_classes h]
    apply AddSubgroup.subset_closure
    refine ⟨H, average H k, hH, ?_, average_idempotent H k, ?_, ?_⟩
    · intro g hg
      by_contra hn
      exact Finsupp.mem_support_iff.mp hg (by rw [average_coeff, ite_eq_right hn])
    · intro g
      by_cases hg : g ∈ H <;> simp [average_coeff, hg]
    · have he : centerRank M = centerDimension (opRange M).topologicalClosure.starProjection := by
        unfold centerRank
        rw [opRange_eq_range]
      rw [he, centerDimension, Fin.sum_univ_one,
        starProjection_averageVector M (F := H) rfl,
        toComplex_average]
      apply congrArg centerTrace
      refine lp.ext (funext fun g => ?_)
      rw [vectorOf_apply]
      rfl
  rw [centerValuedAtiyah_iff]
  intro m n A
  rw [centerRank_of_infinite_conjugacy_classes h]
  apply hl
  rw [← hr]
  exact AddSubgroup.subset_closure ⟨m, n, A, rfl⟩

end B0194
