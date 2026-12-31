module

public import B0196.Identification.Faithful

@[expose] public section

namespace B0196

open B0190.Statements B0190.Statements.Diagram Statements

noncomputable section

namespace Identification

variable {α V : Type*} {G : α → Type*} [∀ s, Group (G s)] [∀ s, Subsingleton (G s)]
  {Q : Presentation α} {x z : α} {v : List α} [Inhabited V]

def wreathEquiv (hR : Rigid Q x z v) (e : V ≃ (ℕ → (Fin v.length → V)))
    (M : Diagram.Interpretation Q G V)
    (hM : Function.Injective ((M.diagramAction v).comp (pictureProduct Q G .planar v).subtype))
    {x₀ x₁ : Fin v.length → V} (hx : x₀ ≠ x₁) :
    restrictedWreath (pictureProduct Q G .planar v) ≃*
      pictureProduct (wreathPresentation Q x z v) G .planar [x, z] :=
  (MonoidHom.ofInjective (wreathHom_injective x z e M hR.nonempty_sides hM hx)).trans
    (MulEquiv.subgroupCongr (range_wreathHom hR))

end Identification

end

end B0196
