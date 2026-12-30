module

public import B0193.Arithmetic.CoinvariantTraceComparison
public import B0193.Arithmetic.RelativeTraceOrders

public section

namespace B0193

theorem coinvariant_trace_orders : Statements.CoinvariantTraceOrders := by
  intro p d hp K Ω _ _ _ _ _ π cπ D _ _ _ _ q cq sq hπ ℓ eq n G hw hI τ r hr hτ μ cμ B C
  let : T2Space (Multiplicative (PadicInt p)) := inferInstanceAs (T2Space (PadicInt p))
  have cJ : IsClosed (q.ker : Set G) := isClosed_eq cq continuous_const
  have hc := coinvariant_trace_comparison p d K Ω π cπ q.ker cJ hπ τ r hr μ cμ
  obtain ⟨hu, hl⟩ :=
    relative_trace_orders p d K Ω π cπ D q cq sq hπ ℓ eq n hw hI τ r hr hτ
  exact ⟨hc.trans hu, fun h => hl (not_finite_iff_infinite.mp
    (fun z => (not_finite_iff_infinite.mpr h) (hc.mpr z)))⟩

end B0193
