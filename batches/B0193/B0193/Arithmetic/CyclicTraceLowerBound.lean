module

public import B0193.Arithmetic.CoinvariantTraceOrders
public import B0193.Arithmetic.UnramifiedCyclotomicCriterion
public import B0193.Arithmetic.CyclicCoordinateLift
public import B0193.Arithmetic.TraceLift

public section

namespace B0193

open scoped Pointwise

theorem cyclic_trace_lower_bound : Statements.CyclicTraceLowerBound := by
  intro p d hp K Ω _ _ _ _ _ π cπ sπ G X j R
  obtain ⟨ν, cν, μ, cμ, ha, hi, fg, one, _⟩ :=
    unramified_cyclotomic_criterion p d K Ω π cπ sπ
  let : Module (PadicInt p) X := ν
  let : ContinuousSMul (PadicInt p) X := cν
  let : Module R X := μ
  refine ⟨ν, μ, cν, cμ, ha, hi, fg, ?_⟩
  intro hn m D _ _ q cq sq hk n hw hI τ hτ hd β B
  obtain ⟨f, h, u, _, _, hh, hf, _, he⟩ :=
    cyclic_coordinate_lift p d m G π q cπ sπ cq sq hk
  let ℓ := (LinearMap.fst (PadicInt p) (PadicInt p) (PadicInt p)).comp f
  have eq (g : G) : (q g).1.toAdd = ℓ (π g).toAdd := by
    rw [hf]
    rfl
  obtain ⟨σ, hσ⟩ := sπ (.ofAdd ((p ^ m) • h))
  have hs : q σ = q τ := by
    rw [hf, hσ, toAdd_ofAdd, map_nsmul, hh, hτ]
    apply Prod.ext
    · simp [planeReduction]
    · simp [planeReduction, nsmul_eq_mul]
  have hd' (P : Ideal (integralClosure ℤ Ω)) (hP : P.IsMaximal)
      (hp' : (p : integralClosure ℤ Ω) ∈ P) :
      (P.inertia G ⊓ q.ker).map π = ⊥ ∨ q σ ∈ (MulAction.stabilizer G P).map q := by
    rw [hs]
    exact hd P hP hp'
  have hu (P : Ideal (integralClosure ℤ Ω)) (hP : P.IsMaximal)
      (hn' : (P.inertia G).map q ≠ ⊥) : (axisHom p D n).range ≤ (P.inertia G).map q := by
    apply hI P hP
    intro hz
    apply hn'
    apply bot_unique
    rintro _ ⟨g, hg, rfl⟩
    have hg' : π g ∈ (P.inertia G).map π := ⟨g, hg, rfl⟩
    rw [hz] at hg'
    exact hk (show g ∈ π.ker from hg')
  have hc := (coinvariant_trace_orders p (d + 2) K Ω π cπ D q cq sq hk ℓ eq n hw hI σ p
    hp.out.pos hd' ν cν).1
  have hq : (QuotientGroup.mk τ : G ⧸ q.ker) = QuotientGroup.mk σ := by
    apply QuotientGroup.eq.mpr
    rw [MonoidHom.mem_ker, map_mul, map_inv, hs, inv_mul_cancel]
  have hy : Infinite (traceCokernel p p q.ker β) := by
    unfold β traceCokernel
    rw [trace_lift p p q.ker τ σ hq]
    apply not_finite_iff_infinite.mp
    intro hy
    have hz := hc.mpr ((axis_trace_orders p K Ω D q cq sq n hw hu σ p).1.mp hy)
    rw [he] at hz
    exact hn (one.mpr ⟨u, h, m, σ, hσ, hz⟩)
  exact ⟨hy, (axis_trace_orders p K Ω D q cq sq n hw hu τ p).2.2 hy⟩

end B0193
