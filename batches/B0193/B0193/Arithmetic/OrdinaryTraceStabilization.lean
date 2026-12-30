module

public import B0193.Arithmetic.AbsoluteTransport
public import B0193.Arithmetic.TraceConjugation
public import B0193.Arithmetic.OrdinaryQuotientStabilization

public section

namespace B0193
private theorem transport_quotient_equiv {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (Z : AddSubgroup M) (f : M →+ N) {U V : AddSubgroup N} (h : U = V)
    (he : ∃ e : (M ⧸ Z) ≃+ N ⧸ U, ∀ y, e (QuotientAddGroup.mk y) = QuotientAddGroup.mk (f y)) :
    ∃ e : (M ⧸ Z) ≃+ N ⧸ V, ∀ y, e (QuotientAddGroup.mk y) = QuotientAddGroup.mk (f y) := by
  subst V
  exact he


theorem ordinary_trace_stabilization : Statements.OrdinaryTraceStabilization := by
  intro p hp K Ω _ _ _ _ _ π cπ sπ G hw hI τ α ha hπ r Y L A j
  obtain ⟨ca, hi, hr⟩ := absolute_transport K K Ω τ α ha
  have hα : Set.MapsTo α (ordinaryRelations K Ω) (ordinaryRelations K Ω) :=
    fun x hx => (or_congr (hi x) (hr x)).mpr hx
  obtain ⟨P, cp, ep⟩ := ordinary_trace p r α ca hα π.ker fun x =>
    (hπ x.val).trans (MonoidHom.mem_ker.mp x.property)
  have hl (n : ℕ) (x : L n) : α x.val ∈ L n := by
    obtain ⟨a, ha⟩ := x.property
    exact ⟨a, by rw [hπ]; exact ha⟩
  choose Q cq eq using fun n => ordinary_trace p r α ca hα (L n) (hl n)
  obtain ⟨h, f, hf, _⟩ := ordinary_quotient_limit p K Ω π cπ sπ hw hI
  have he (n : ℕ) (x : Y) : f n (P x) = Q n (f n x) := by
    obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective x.toMul
    have e : j π.ker a = x := congrArg Additive.ofMul ha
    obtain ⟨y, hy, ey⟩ := ep a
    obtain ⟨w, hw, ew⟩ := eq n (Subgroup.inclusion (h n) a)
    have ef (z : π.ker) : f n (j π.ker z) = j (L n) (Subgroup.inclusion (h n) z) :=
      (hf n).2.2 z
    rw [← e, ef]
    rw [show P (j π.ker a) = ∑ i ∈ Finset.range r, j π.ker (y i) from ey, map_sum,
      show Q n (j (L n) (Subgroup.inclusion (h n) a)) =
        ∑ i ∈ Finset.range r, j (L n) (w i) from ew]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ef]
    exact congrArg (j (L n)) (Subtype.ext ((hy i).trans (hw i).symm))
  refine ⟨h, f, P, Q, cp, ep, fun n =>
    ⟨(hf n).1, (hf n).2.1, cq n, (hf n).2.2, eq n, he n⟩, ?_⟩
  let C := Multiplicative (PadicInt p)
  let : T2Space C := inferInstanceAs (T2Space (PadicInt p))
  have hH : IsClosed (π.ker : Set G) := (isClosed_singleton (x := (1 : C))).preimage cπ
  obtain ⟨h₁, h₂, _⟩ := unramified_module p K Ω π.ker hH
  let : CompactSpace Y := h₁
  let : T2Space Y := h₂
  have hz : IsClosed (P.range : Set Y) := (isCompact_range cp).isClosed
  have hm (n : ℕ) : P.range.map (f n) = (Q n).range := by
    apply le_antisymm
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨f n x, (he n x).symm⟩
    · rintro _ ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := (hf n).2.1 y
      exact ⟨P x, ⟨x, rfl⟩, he n x⟩
  have hs := ordinary_quotient_stabilization p K Ω π cπ sπ hw hI P.range hz
    (fun g _ => trace_conjugation (r := r) π α hπ P ep g) h f (fun n => (hf n).2.2)
  refine ⟨by simpa only [hm] using hs.1, ?_⟩
  intro n hn m hmn
  have heq := hs.2 n (by simpa only [hm] using hn) m hmn
  exact transport_quotient_equiv P.range (f m) (hm m) heq

end B0193
