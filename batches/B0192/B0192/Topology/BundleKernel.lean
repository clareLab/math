module

public import B0192.Topology.RealBundle
public import B0192.Topology.BundleLift
public import B0192.Topology.RealCover

public section

namespace B0192

open Bundle

universe u v w

variable {B : Type v} [TopologicalSpace B] {q : ℝ → B}

theorem fiber_exact_over_real_cover (hq : IsCoveringMap q) (F : Type w) [TopologicalSpace F]
    (E : B → Type u) [∀ b, TopologicalSpace (E b)] [∀ b, Nonempty (E b)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] (t : ℝ) (a : E (q t)) :
    let j := FundamentalGroup.map ⟨_, FiberBundle.continuous_totalSpaceMk F E (q t)⟩ a
    Function.Injective j ∧ j.range =
      (FundamentalGroup.map ⟨_, FiberBundle.continuous_proj F E⟩
        (TotalSpace.mk' F (q t) a)).ker := by
  let f : C(ℝ, B) := ⟨q, hq.continuous⟩
  let _ : FiberBundle F (q *ᵖ E) := FiberBundle.pullback (F := F) (E := E) f
  let x : TotalSpace F (q *ᵖ E) := ⟨t, a⟩
  let i := FundamentalGroup.map ⟨_, FiberBundle.continuous_totalSpaceMk F (q *ᵖ E) t⟩ x.snd
  let l := FundamentalGroup.map ⟨_, Pullback.continuous_lift F E q⟩ x
  let j := FundamentalGroup.map ⟨_, FiberBundle.continuous_totalSpaceMk F E (q t)⟩ a
  have he (g) : l (i g) = j g := by
    obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective g.asHom
    change l (i (FundamentalGroup.fromPath g.asHom)) = j (FundamentalGroup.fromPath g.asHom)
    rw [← hp]
    rfl
  have hi : Function.Bijective i := fiber_bijective_over_real F (q *ᵖ E) t x.snd
  change Function.Injective j ∧ j.range = _
  refine ⟨fun g k h => hi.1 (pullback_injective hq x ((he g).trans (h.trans (he k).symm))),
    Eq.trans ?_ (pullback_range hq x)⟩
  apply le_antisymm
  · rintro _ ⟨g, rfl⟩
    exact ⟨i g, he g⟩
  rintro _ ⟨y, rfl⟩
  obtain ⟨g, rfl⟩ := hi.2 y
  exact ⟨g, (he g).symm⟩

end B0192
