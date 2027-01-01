module

public import B0198.Moment.Means.PrefixCondition
public import B0198.Moment.Means.RowDerivative
public import B0198.Moment.Means.MajorantSplit

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment B0198.Moment.Cube B0198.Sums

variable {D : Datum}

theorem prefixCondition_rect (fr : CubeFrame D) {x y : Points fr.prefixAxes}
    {a a' : fr.axisA.carrier} {b b' : fr.axisB.carrier} (h : prefixCondition fr x y a b)
    (h' : prefixCondition fr x y a' b') : prefixCondition fr x y a b' := by
  obtain ⟨t, Q, ht, hQ, hsol, hspl⟩ := h
  obtain ⟨t', Q', ht', hQ', -, hspl'⟩ := h'
  rw [tupleAt_eq_some_iff] at ht ht'
  have e1 : t'.1 = t.1 := funext fun i => Option.some_injective _ ((ht'.1 i).symm.trans (ht.1 i))
  have e2 : Q' = Q := funext fun i => Option.some_injective _ ((hQ' i).symm.trans (hQ i))
  refine ⟨(t.1, t.2.1, t'.2.2), Q, (tupleAt_eq_some_iff fr x a b' _).mpr ⟨ht.1, ht.2.1, ht'.2.2⟩,
    hQ, hsol, fun f hf => ⟨(hspl f hf).1, ?_⟩⟩
  rw [e1, e2] at hspl'
  exact (hspl' f hf).2

theorem restriction_rectangle (fr : CubeFrame D) (x z y : Points fr.prefixAxes) :
    ∃ (R : Finset fr.axisA.carrier) (C : Finset fr.axisB.carrier), ∀ a b,
      (∀ ε, prefixCondition fr (vertex fr.prefixAxes ε x z) y a b) ↔ a ∈ R ∧ b ∈ C := by
  classical
  let G : fr.axisA.carrier → fr.axisB.carrier → Prop := fun a b =>
    ∀ ε, prefixCondition fr (vertex fr.prefixAxes ε x z) y a b
  refine ⟨Finset.univ.filter fun a => ∃ b, G a b, Finset.univ.filter fun b => ∃ a, G a b,
    fun a b => ⟨fun h => ?_, fun h => ?_⟩⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨⟨b, h⟩, ⟨a, h⟩⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    obtain ⟨⟨b₀, hb₀⟩, ⟨a₀, ha₀⟩⟩ := h
    exact fun ε => prefixCondition_rect fr (hb₀ ε) (ha₀ ε)

end B0198.Moment.Means
