module

public import B0193.Arithmetic.AxisClassNumbers
public import B0193.Arithmetic.LatticeInertia
import all B0193.Arithmetic.AdjacentTraceCriterion

public section

namespace B0193

open scoped Pointwise

theorem cyclic_class_growth : Statements.CyclicClassGrowth := by
  intro p d hp K Ω _ _ _ _ _ π cπ sπ G X j R
  obtain ⟨ν, μ, cν, cμ, hc, hi, fg, lower⟩ := cyclic_trace_lower_bound p d K Ω π cπ sπ
  refine ⟨ν, μ, cν, cμ, hc, hi, fg, ?_⟩
  intro hn m D _ _ q cq sq hk
  have hf (k : ℕ) : FiniteDimensional K (axisField q k) :=
    (axis_fixed_field p K Ω D q cq k).2.1
  refine ⟨hf, ?_⟩
  intro A n hI hd
  have hw := lattice_inertia p (d + 2) K Ω π cπ sπ (by omega)
  have hq := finite_inertia_image π q n hw hI
  obtain ⟨τ, hτ⟩ := sq (1, .ofAdd ((p : ZMod (p ^ (m + 1))) ^ m))
  have ht := (lower hn m q cq sq hk n hq hI τ hτ (by rw [hτ]; exact hd)).1
  have hy : Infinite (unramifiedModule K Ω p q.ker) := by
    apply not_finite_iff_infinite.mp
    intro h
    apply (not_finite_iff_infinite.mpr ht)
    exact Finite.of_surjective _ (QuotientAddGroup.mk'_surjective _)
  have hb : axisRamification q n := by
    intro P hP h
    apply hI P hP
    intro hz
    apply h
    apply bot_unique
    rintro _ ⟨g, hg, rfl⟩
    exact hk (show g ∈ π.ker from hz.le (show π g ∈ (P.inertia G).map π from ⟨g, hg, rfl⟩))
  obtain ⟨_, ha⟩ := axis_class_numbers p K Ω D q cq sq hq
  exact (ha n hb).2.2 hy

end B0193
