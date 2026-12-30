module

public import B0193.Arithmetic.LineRamification
public import B0193.Arithmetic.AxisClassNumbers
public import B0193.Arithmetic.UnramifiedFiniteGeneration
public import B0193.Algebra.Parameters

public section

open scoped MvPowerSeries.WithPiTopology

namespace B0193

theorem pseudoNull_iff_finite {p : ℕ} [Fact p.Prime] (M : Type) [AddCommGroup M]
    [Module (Series p 1) M] [Module.Finite (Series p 1) M] :
    Statements.PseudoNull (Series p 1) M ↔ Finite M := by
  let R := Series p 1
  have he (f : Fin (1 - 1) → R) :
      Ideal.span (Set.range f) • (⊤ : Submodule R M) = ⊥ := by
    have hr : Set.range f = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro _ ⟨i, rfl⟩
      exact Fin.elim0 i
    rw [hr, Ideal.span_empty, Submodule.bot_smul]
  constructor
  · intro hm
    obtain ⟨f, _, hf⟩ := exists_finite_quotient p 1 le_rfl M hm
    exact Finite.of_equiv _ (Submodule.quotEquivOfEqBot _ (he f)).toEquiv
  · intro hm
    let f : Fin (1 - 1) → R := fun _ => 0
    exact pseudoNull_of_finite_quotient p 1 le_rfl M f (fun _ => Submodule.zero_mem _)
      (Finite.of_surjective _ (Submodule.mkQ_surjective _))

theorem line_class_criterion : Statements.LineClassCriterion := by
  intro p hp K Ω _ _ _ _ _ π cπ sπ q X j R
  let D := Multiplicative (ZMod 1)
  let : TopologicalSpace D := ⊥
  let : DiscreteTopology D := ⟨rfl⟩
  have cq : Continuous q :=
    (continuous_ofAdd.comp ((continuous_apply 0).comp (continuous_toAdd.comp cπ))).prodMk
      continuous_const
  have sq : Function.Surjective q := by
    rintro ⟨x, y⟩
    obtain ⟨g, hg⟩ := sπ (.ofAdd (fun _ => x.toAdd))
    refine ⟨g, Prod.ext ?_ (Subsingleton.elim _ _)⟩
    change Multiplicative.ofAdd ((π g).toAdd 0) = x
    rw [hg]
    rfl
  obtain ⟨hw, ht⟩ := line_ramification p K Ω π cπ sπ
  obtain ⟨h, ha⟩ := axis_class_numbers p K Ω D q cq sq hw
  obtain ⟨ν, cν, μ, ⟨cμ, hc, hi, fg⟩, _⟩ :=
    unramified_finite_generation p 1 K Ω π cπ sπ
  let : Module R X := μ
  let : Module.Finite R X := fg
  have he := pseudoNull_iff_finite (p := p) X
  refine ⟨h, ν, μ, cν, cμ, hc, hi, fg, he, ht, ?_⟩
  intro b hb
  obtain ⟨hf, hs, hg⟩ := ha b hb
  have hk : q.ker = π.ker := line_coordinate_ker π
  rw [hk] at hf hs hg
  exact ⟨he.trans hf, hs, fun hn => hg (not_finite_iff_infinite.mp (mt he.mpr hn))⟩

end B0193
