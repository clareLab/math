module

public import B0193.Arithmetic.CoinvariantTraceOrders
public import B0193.Arithmetic.UnramifiedCyclotomicCriterion

public section

namespace B0193

private theorem ker_le_lattice_preimage {p d : ℕ} [Fact p.Prime] {G : Type} [Group G]
    (π : G →* Multiplicative (Fin d → PadicInt p))
    (U : Submodule (PadicInt p) (Fin d → PadicInt p)) :
    π.ker ≤ latticePreimage π U := by
  intro g hg
  change (π g).toAdd ∈ U
  rw [MonoidHom.mem_ker.mp hg]
  exact U.zero_mem

theorem cyclotomic_trace_growth : Statements.CyclotomicTraceGrowth := by
  intro p d hp K Ω _ _ _ _ _ π cπ sπ G V X j R T
  obtain ⟨ν, cν, μ, cμ, ha, hi, fg, one, all⟩ :=
    unramified_cyclotomic_criterion p d K Ω π cπ sπ
  let : Module (PadicInt p) X := ν
  let : ContinuousSMul (PadicInt p) X := cν
  let : Module R X := μ
  refine ⟨ν, μ, cν, cμ, ha, hi, fg, ?_, ?_⟩
  · intro hn u h m D _ _ _ _ q cq sq he ℓ eq n hw hI τ hτ hd
    have hk : π.ker ≤ q.ker := by
      rw [he]
      exact ker_le_lattice_preimage π _
    apply (coinvariant_trace_orders p (d + 2) K Ω π cπ D q cq sq hk ℓ eq n hw hI τ p
      hp.out.pos hd ν cν).2
    apply not_finite_iff_infinite.mp
    intro hf
    rw [he] at hf
    exact hn (one.mpr ⟨u, h, m, τ, hτ, hf⟩)
  · intro hn
    obtain ⟨b, hb, m₀, hm⟩ := all.mp hn
    refine ⟨b, hb, m₀, ?_⟩
    intro m h D _ _ _ _ q cq sq he ℓ eq n hw hI τ hτ hd
    have hk : π.ker ≤ q.ker := by
      rw [he]
      exact ker_le_lattice_preimage π _
    apply (coinvariant_trace_orders p (d + 2) K Ω π cπ D q cq sq hk ℓ eq n hw hI τ p
      hp.out.pos hd ν cν).1.mp
    rw [he]
    exact hm m h τ hτ

end B0193
