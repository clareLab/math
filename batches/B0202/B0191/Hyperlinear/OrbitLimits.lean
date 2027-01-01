module

public import NonSoficSlice.Part1

@[expose] public section

namespace B0191

noncomputable section

open Filter Topology SoficGroups SoficGroups.KunRootedIndicatorCrossing
open scoped InnerProductSpace

variable {G : Type} [Group G] {H : ℕ → Type*}
  [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℂ (H n)]

def HasInvariantGram (v : ∀ n, G → H n) : Prop :=
  ∀ a g h : G, Tendsto (fun n => ⟪v n (a * g), v n (a * h)⟫_ℂ - ⟪v n g, v n h⟫_ℂ)
    (hyperfilter ℕ) (𝓝 0)

theorem exists_orbit_limit (v : ∀ n, G → H n) (B : G → ℝ)
    (hb : ∀ n g, ‖v n g‖ ≤ B g) (hi : HasInvariantGram v) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (_ : CompleteSpace E)
      (π : UnitaryRepresentation G E) (x : E),
      ∀ g h : G, Tendsto (fun n => ⟪v n g, v n h⟫_ℂ) (hyperfilter ℕ)
        (𝓝 ⟪π g x, π h x⟫_ℂ) := by
  obtain ⟨K, hp, ht⟩ := exists_hyperfilter_positive_gram_kernel_of_pointwise_bound
    (fun n (q : G × G) => v n q.1) (fun q => B q.1) (fun n q => hb n q.1)
  have he (a g h u w : G) : K (a * g, a * h) (a * u, a * w) = K (g, h) (u, w) := by
    exact sub_eq_zero.mp (tendsto_nhds_unique
      ((ht (a * g, a * h) (a * u, a * w)).sub (ht (g, h) (u, w))) (hi a g u))
  obtain ⟨R⟩ := exists_equivariantHilbertKernelRealization K hp he
  refine ⟨R.realization.carrier, inferInstance, inferInstance, inferInstance,
    R.representation, R.realization.vector (1, 1), ?_⟩
  intro g h
  rw [R.equivariant, R.equivariant, R.realization.gram, mul_one, mul_one]
  exact ht (g, g) (h, h)

theorem hasInvariantGram_of_action (v : ∀ n, G → H n)
    (U : ∀ n, G → (H n ≃ₗᵢ[ℂ] H n)) (B : ℝ)
    (hb : ∀ n g, ‖v n g‖ ≤ B)
    (ht : ∀ g h, Tendsto (fun n => ‖v n (g * h) - U n g (v n h)‖) (hyperfilter ℕ) (𝓝 0)) :
    HasInvariantGram v := by
  intro a g h
  have he := ((ht a g).mul_const B).add ((ht a h).const_mul B)
  rw [zero_mul, mul_zero, add_zero] at he
  apply squeeze_zero_norm' _ he
  filter_upwards with n
  let T := U n a
  let x := v n (a * g)
  let y := v n (a * h)
  let z := T (v n g)
  let w := T (v n h)
  have hx : ⟪x, y⟫_ℂ - ⟪v n g, v n h⟫_ℂ = ⟪x - z, y⟫_ℂ + ⟪z, y - w⟫_ℂ := by
    rw [inner_sub_left, inner_sub_right, sub_add_sub_cancel, T.inner_map_map]
  rw [hx]
  refine (norm_add_le _ _).trans (add_le_add
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hb n _) (norm_nonneg _)))
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))))
  exact (T.norm_map _).le.trans (hb n g)

end

end B0191
