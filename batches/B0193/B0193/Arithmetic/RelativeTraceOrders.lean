module

public import B0193.Arithmetic.RelativeTraceComparison
public import B0193.Arithmetic.AxisTraceOrders
public import B0193.Arithmetic.InertiaRepresentatives

public section

open NumberField
open scoped Pointwise

namespace B0193

theorem relative_trace_orders : Statements.RelativeTraceOrders := by
  intro p d hp K Ω _ _ _ _ _ π cπ D _ _ _ _ q cq sq hπ ℓ eq n G hw hI τ r hr hτ W B C
  let : T2Space (Multiplicative (PadicInt p)) := inferInstanceAs (T2Space (PadicInt p))
  let : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  let J := q.ker
  have cJ : IsClosed (J : Set G) := isClosed_eq cq continuous_const
  let : CompactSpace J := isCompact_iff_compactSpace.mp cJ.isCompact
  let V := {v : Ideal (𝓞 K) | ∃ P : Ideal (integralClosure ℤ Ω), P.IsMaximal ∧
    (p : integralClosure ℤ Ω) ∈ P ∧ P.comap (integerEmbedding K Ω) = v ∧
    (P.inertia G).map π ≠ ⊥}
  have hv : V.Finite := by
    refine (finite_contractions K (p : integralClosure ℤ Ω)
      (Nat.cast_ne_zero.mpr hp.out.ne_zero)).subset ?_
    rintro v ⟨P, _, h, e, _⟩
    exact ⟨P, e, h⟩
  let : Fintype V := hv.fintype
  choose P hm hp' he hn using fun i : V => i.property
  have hP (i : V) : (P i).IsMaximal ∧ (p : integralClosure ℤ Ω) ∈ P i ∧
      (axisHom p D n).range ≤ (MulAction.stabilizer G (P i)).map q ∧
      ∃ g ∈ (P i).inertia G, (q g).1 ≠ 1 := by
    let : (P i).IsMaximal := hm i
    have hu := hI (P i) (hm i) (hn i)
    have hd := (absolute_inertia K Ω (P i)).2.2.1
    refine ⟨hm i, hp' i, hu.trans (Subgroup.map_mono hd), ?_⟩
    let a : Multiplicative (PadicInt p) := .ofAdd 1
    obtain ⟨g, hg, eg⟩ := hu (show axisHom p D n a ∈ (axisHom p D n).range from ⟨a, rfl⟩)
    refine ⟨g, hg, ?_⟩
    rw [eg]
    intro h
    have hz : axisHom p D n a = 1 := Prod.ext h rfl
    have ha : a = 1 := axis_injective p D n (hz.trans (map_one _).symm)
    exact one_ne_zero (α := PadicInt p) (congrArg Multiplicative.toAdd ha)
  have hQ (Q : Ideal (integralClosure ℤ Ω)) (h : Q.IsMaximal) (ha : (p : integralClosure ℤ Ω) ∈ Q)
      (hb : (Q.inertia G).map π ≠ ⊥) : ∃ i : V, ∃ g : G, Q = g • P i := by
    let i : V := ⟨_, Q, h, ha, rfl, hb⟩
    let : Q.IsMaximal := h
    let : (P i).IsMaximal := hm i
    obtain ⟨g, hg, _⟩ := (contraction_conjugacy K Ω (P i) Q).mp (he i)
    exact ⟨i, g, hg⟩
  let S := relativeRelations π J
  obtain ⟨μ, ⟨cμ, _⟩, _⟩ := abelian_relation_kernel p J S S (Set.Subset.refl _)
  obtain ⟨_, _, _, ν, cν, _⟩ := unramified_module p K Ω J cJ
  obtain ⟨f, _, _, hf, fg, _⟩ :=
    weighted_inertia_bound p d K Ω π cπ D q cq sq ℓ eq n V P hP hQ μ cμ ν cν
  have hc : Finite C ↔ Finite (traceCokernel p r J (MulAut.conj τ).toMonoidHom) := by
    refine relative_trace_comparison p d K Ω π cπ J cJ τ r hr ?_ μ cμ ν cν f hf fg
    intro Q hQm hQp
    rcases hτ Q hQm hQp with hz | ⟨t, ht, et⟩
    · exact Or.inl hz
    · have hj : τ * t⁻¹ ∈ J := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, et, mul_inv_cancel]
      exact Or.inr ⟨⟨_, hj⟩, t, ht, (inv_mul_cancel_right τ t).symm⟩
  have hi (Q : Ideal (integralClosure ℤ Ω)) (hm' : Q.IsMaximal)
      (h : (Q.inertia G).map q ≠ ⊥) : (axisHom p D n).range ≤ (Q.inertia G).map q := by
    apply hI Q hm'
    intro hz
    apply h
    apply bot_unique
    rintro _ ⟨g, hg, rfl⟩
    have ht : π g ∈ (Q.inertia G).map π := ⟨g, hg, rfl⟩
    rw [hz] at ht
    exact hπ (show g ∈ π.ker from ht)
  obtain ⟨hu, _, hl⟩ := axis_trace_orders p K Ω D q cq sq n hw hi τ r
  exact ⟨hc.trans hu, fun h => hl (not_finite_iff_infinite.mp
    (fun z => (not_finite_iff_infinite.mpr h) (hc.mpr z)))⟩

end B0193
