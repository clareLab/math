module

public import B0198.Cohomology.Defs

public section

namespace B0198.Cohomology

theorem conjugate_boundary {X Y : DiscreteModule} {r s : Localization X Y}
    (σ : X.G) (hr : ∀ g, σ * s.res g = r.res g * σ)
    (hi : ∀ a, s.incl a = r.incl (σ • a))
    {c : X.Two} (hc : IsTwoCocycle c) (hb : IsBoundary (r.pull c)) :
    IsBoundary (s.pull c) := by
  obtain ⟨b, h, db⟩ := hb
  let t (g : Y.G) := c σ (s.res g) - c (r.res g) σ
  have ht : IsLocallyConstant t :=
    (hc.1.comp_continuous (continuous_const.prodMk s.continuous)).sub
      (hc.1.comp_continuous (r.continuous.prodMk continuous_const))
  refine ⟨fun g => b g + r.incl (t g), h.add (ht.comp r.incl), fun g j => ?_⟩
  have eq : σ • c (s.res g) (s.res j) =
      c (r.res g) (r.res j) + (t g + r.res g • t j - t (g * j)) := by
    have e₁ := hc.2 σ (s.res g) (s.res j)
    have e₂ := hc.2 (r.res g) σ (s.res j)
    have e₃ := hc.2 (r.res g) (r.res j) σ
    rw [hr] at e₁ e₂
    simp only [t, smul_sub, map_mul]
    grind
  change _ = s.incl (c (s.res g) (s.res j))
  rw [hi, eq, map_add, map_sub, map_add, r.equivariant, smul_add]
  have e : b g + g • b j - b (g * j) = r.incl (c (r.res g) (r.res j)) := db g j
  rw [← e]
  grind

end B0198.Cohomology
