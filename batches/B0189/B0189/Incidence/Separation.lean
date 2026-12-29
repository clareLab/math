module

public import B0189.Incidence.Configuration
public import B0189.Haemers.IdempotentRepresentation

@[expose] public section

namespace B0189.Incidence.PlaneConfiguration

open Statements Matrix FittingPencil
open scoped ComplexOrder

variable {ι J : Type} {D : ι → ι → Prop} {c : PlaneConfiguration D} {G : Graph}

theorem Configuration.not_representable (a : Configuration c J)
    (u : ι → Fin G.n) (hu : ∀ i j, D i j → ¬ G.rel (u i) (u j)) :
    ¬ HasIdempotentRepresentation G 5 := by
  rintro ⟨R, _, _, d, P, left, right, hd, hp, h1, hz⟩
  have h : Representation D d (P ∘ u) := by
    refine ⟨by simpa using hd, fun _ => hp _, fun _ => h1 _, fun i j he => ?_⟩
    exact ⟨hz _ _ (hu _ _ he), hz _ _ (fun h => hu _ _ he (G.symm _ _ h))⟩
  exact a.impossible h left right

theorem Configuration.degeneration (a : Configuration c J)
    (u : ι → Fin G.n) (hu : ∀ i j, D i j → ¬ G.rel (u i) (u j)) :
    ∃ n m l, 0 < n ∧ 5 * n < m ∧ IsFittingPencilDegeneration G n m l := by
  exact degeneration_of_nonexistence (Fin.pos (u (c.axis 0))) (u ∘ c.axis)
    (fun i j he => hu _ _ (c.disjoint i j he)) (a.not_representable u hu)

theorem Configuration.separation (a : Configuration c J)
    (u : ι → Fin G.n) (hu : ∀ i j, D i j → ¬ G.rel (u i) (u j))
    {N : ℕ} (hG : G.n = 9630) (hN : N = 27494)
    (X Y : Fin N → Fin 5 → ℂ) (hxy : ∀ i, X i ⬝ᵥ Y i ≠ 0)
    (b : Fin 5 → Fin N) (hb : ∀ i j, i ≠ j → X (b i) ⬝ᵥ Y (b j) = 0)
    (f : Fin N → Fin G.n) (E : Fin N → Matrix (Fin 6) (Fin 6) ℂ)
    (hp : ∀ i, (E i).PosSemidef)
    (hs : ∀ v, ∑ i, (if f i = v then E i else 0) = 1)
    (ho : ∀ i j, ¬ G.rel (f i) (f j) → E i * E j ≠ 0 →
      X i ⬝ᵥ Y j = 0 ∧ X j ⬝ᵥ Y i = 0)
    (x : Fin G.n) (hx : ∀ i, f i ≠ x → IsIdempotentElem (E i))
    (e : Fin 4 ↪ Fin N) (he : ∀ i, (f i = x ∧ E i ≠ 0) ↔ i ∈ Set.range e)
    (hq : ∀ i, E (e i) * E (e i) = (3 / 4 : ℂ) • E (e i)) :
    HaemersSeparation ∧ SpectrumSeparation ∧ IndependenceSeparation ∧ CapacitySeparation := by
  obtain ⟨_, _, _, hn, hm, hd⟩ := a.degeneration u hu
  exact separations_of_pairings hG hN X Y hxy b hb f E hp hs ho x hx e he hq hn hm hd

end B0189.Incidence.PlaneConfiguration
