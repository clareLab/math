module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

namespace B0192

open SimpleGraph

variable {Z V : Type*} {Γ : SimpleGraph Z} {Δ : SimpleGraph V}

def IsLocallyInjective (f : Γ →g Δ) : Prop :=
  ∀ z a b, Γ.Adj z a → Γ.Adj z b → f a = f b → a = b

theorem isPath_map_of_isLocallyInjective (hΔ : Δ.IsAcyclic) (f : Γ →g Δ)
    (hf : IsLocallyInjective f) {u v : Z} (p : Γ.Walk u v) (hp : p.IsPath) :
    (p.map f).IsPath := by
  rw [hΔ.isPath_iff_isChain]
  induction p with
  | nil => simp
  | @cons u v' w h p ih =>
    rw [Walk.cons_isPath_iff] at hp
    have ih' := ih hp.1
    cases p with
    | nil => simp
    | @cons _ x _ h' p' =>
      have hx : x ∈ (Walk.cons h' p').support := by simp
      have hux : u ≠ x := fun e => hp.2 (by rw [e]; exact hx)
      simp only [Walk.map_cons, Walk.edges_cons] at ih' ⊢
      rw [List.isChain_cons_cons]
      refine ⟨fun heq => ?_, ih'⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact (f.map_adj h).ne h1
      · exact hux (hf v' u x h.symm h' h1)

theorem injective_of_isLocallyInjective (hΓ : Γ.Preconnected) (hΔ : Δ.IsAcyclic) (f : Γ →g Δ)
    (hf : IsLocallyInjective f) : Function.Injective f := by
  classical
  intro a b hab
  obtain ⟨p⟩ := hΓ a b
  have hq := isPath_map_of_isLocallyInjective hΔ f hf p.bypass p.bypass_isPath
  have hq' : ((p.bypass.map f).copy rfl hab.symm).IsPath := by
    rwa [Walk.isPath_copy]
  have h0 := Walk.length_eq_zero_iff.2 (Walk.isPath_iff_nil.1 hq')
  have hl : p.bypass.length = 0 := by
    simpa using h0
  exact Walk.eq_of_length_eq_zero hl

end B0192
