module

public import B0198.Cohomology.QuotientCocycle
public import B0198.Cohomology.OddAverage
public import B0198.Cohomology.Normalization

public section

namespace B0198.Cohomology

theorem oddKernelInflation : Statements.OddKernelInflation := by
  intro G Q A _ _ _ _ _ _ _ _ _ _ _ _ _ π hp hs odd act orb n ha
  have : CompactSpace π.ker :=
    isCompact_iff_compactSpace.mp (isClosed_singleton.preimage hp).isCompact
  constructor
  · intro c hc
    obtain ⟨b, hb, db⟩ := odd_average π.ker odd ha hc
    let X : DiscreteModule := { G := G, A := A, orbit := orb }
    let a (g h : G) := c g h - (b g + g • b h - b (g * h))
    have h : IsTwoCocycle a := DiscreteModule.subtract_boundary (X := X) hc hb
    have hz (g : G) (t : π.ker) : a g t = 0 := sub_eq_zero.mpr (db g t).symm
    obtain ⟨d, hd, ed⟩ := descend_cocycle hp hs act h (fun e f =>
      (factors_left odd act ha h hz e _).trans (factors_right h hz _ f))
    refine ⟨d, hd, b, hb, fun g i => ?_⟩
    dsimp only
    simp only [ed, a, sub_sub_cancel]
  · intro d _ hd
    obtain ⟨b, hb, db⟩ := hd
    dsimp only at db
    have zero (u : π.ker) : b u - b 1 = 0 := by
      refine odd_character_zero odd ha (fun t => b t - b 1)
        ((hb.comp_continuous continuous_subtype_val).sub (IsLocallyConstant.const _)) ?_ u
      intro g h
      have e := db g.val h.val
      have e₁ := db 1 1
      rw [trivial_ker act g, MonoidHom.mem_ker.mp g.property,
        MonoidHom.mem_ker.mp h.property] at e
      simp only [one_smul, one_mul, map_one] at e₁
      change b (g.val * h.val) - _ = _
      grind
    have eq {g h : G} (e : π g = π h) : b g = b h := by
      let l : π.ker :=
        ⟨g⁻¹ * h, by rw [MonoidHom.mem_ker, map_mul, map_inv, e, inv_mul_cancel]⟩
      have t := db g l.val
      have t₁ := db g 1
      rw [sub_eq_zero.mp (zero l), MonoidHom.mem_ker.mp l.property,
        show g * l.val = h from mul_inv_cancel_left g h] at t
      rw [mul_one, map_one] at t₁
      grind
    choose s h using (show Function.Surjective π from hs)
    let f := b ∘ s
    have e (g : G) : f (π g) = b g := eq (h _)
    refine ⟨f, locallyConstant_of_compact_surjection hp hs ?_, ?_⟩
    · rwa [show f ∘ π = b from funext e]
    · intro a v
      obtain ⟨x, rfl⟩ := hs a
      obtain ⟨y, rfl⟩ := hs v
      rw [← map_mul, e, e, e, ← act]
      exact db _ _

end B0198.Cohomology
