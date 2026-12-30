module

public import B0193.Arithmetic.OrdinaryTraceStabilization
public import B0193.Arithmetic.OrdinaryQuotientGrowth

public section

namespace B0193

private theorem trace_image_eq {p r : ℕ} {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    (H : Subgroup (Ω ≃ₐ[K] Ω)) (α : (Ω ≃ₐ[K] Ω) →* (Ω ≃ₐ[K] Ω)) :
    let Y := unramifiedModule K Ω p H
    let j := fun x : H => (Additive.ofMul (QuotientGroup.mk x) : Y)
    ∀ P : Y →+ Y, (∀ x : H, ∃ y : ℕ → H,
      (∀ i, (y i).val = α^[i] x.val) ∧ P (j x) = ∑ i ∈ Finset.range r, j (y i)) →
      traceImage p r H α = P.range := by
  intro Y j P hP
  apply le_antisymm
  · unfold traceImage
    rw [AddSubgroup.closure_le]
    rintro _ ⟨x, y, hy, rfl⟩
    obtain ⟨w, hw, he⟩ := hP x
    have h : w = y := funext fun i => Subtype.ext ((hw i).trans (hy i).symm)
    subst w
    exact ⟨j x, he⟩
  · rintro _ ⟨z, rfl⟩
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective z.toMul
    have e : j x = z := congrArg Additive.ofMul hx
    rw [← e]
    exact AddSubgroup.subset_closure ⟨x, hP x⟩

theorem procyclic_trace_orders : Statements.ProcyclicTraceOrders := by
  intro p hp K Ω _ _ _ _ _ π cπ sπ G hw hI τ α ha hπ r
  obtain ⟨h, f, P, Q, cp, ep, hf, hs, ht⟩ :=
    ordinary_trace_stabilization p K Ω π cπ sπ hw hI τ α ha hπ r
  let L := fun j : ℕ => procyclicLayer π (p ^ j)
  have he (j : ℕ) : traceImage p r (L j) α = (Q j).range :=
    trace_image_eq _ _ _ (hf j).2.2.2.2.1
  have heq (j : ℕ) : traceImage p r (procyclicLayer π (p ^ j)) α = (Q j).range := he j
  unfold traceCokernel
  simp only [trace_image_eq (p := p) (r := r) π.ker α P ep, heq]
  refine ⟨hs, ?_, ?_⟩
  · intro n hn j hj
    obtain ⟨e, _⟩ := ht n hn j hj
    have hy := hs.mpr ⟨n, hn⟩
    exact ⟨Finite.of_surjective e e.surjective, Nat.card_congr e.symm.toEquiv⟩
  · let C := Multiplicative (PadicInt p)
    let : T2Space C := inferInstanceAs (T2Space (PadicInt p))
    have hH : IsClosed (π.ker : Set G) := (isClosed_singleton (x := (1 : C))).preimage cπ
    let Y := unramifiedModule K Ω p π.ker
    obtain ⟨h₁, h₂, _⟩ := unramified_module p K Ω π.ker hH
    let : CompactSpace Y := h₁
    let : T2Space Y := h₂
    have hz : IsClosed (P.range : Set Y) := (isCompact_range cp).isClosed
    have hm (j : ℕ) : P.range.map (f j) = (Q j).range := by
      have e := (hf j).2.2.2.2.2
      apply le_antisymm
      · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨f j x, (e x).symm⟩
      · rintro _ ⟨y, rfl⟩
        obtain ⟨x, rfl⟩ := (hf j).2.1 y
        exact ⟨P x, ⟨x, rfl⟩, e x⟩
    have hg := ordinary_quotient_growth p K Ω π cπ sπ hw hI P.range hz
      (fun g _ => trace_conjugation (r := r) π α hπ P ep g) h f (fun j => (hf j).2.2.2.1)
    simpa only [hm] using hg

end B0193
