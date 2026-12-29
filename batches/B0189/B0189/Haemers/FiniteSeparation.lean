module

public import B0189.Haemers.PairingGraph

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix
open scoped ComplexOrder Kronecker

theorem separations_of_pairings {G : Graph} {N : ℕ} (hG : G.n = 9630) (hN : N = 27494)
    (X Y : Fin N → Fin 5 → ℂ) (hxy : ∀ i, X i ⬝ᵥ Y i ≠ 0)
    (a : Fin 5 → Fin N) (ha : ∀ i j, i ≠ j → X (a i) ⬝ᵥ Y (a j) = 0)
    (f : Fin N → Fin G.n) (E : Fin N → Matrix (Fin 6) (Fin 6) ℂ)
    (hp : ∀ i, (E i).PosSemidef)
    (hs : ∀ v, ∑ i, (if f i = v then E i else 0) = 1)
    (ho : ∀ i j, ¬ G.rel (f i) (f j) → E i * E j ≠ 0 →
      X i ⬝ᵥ Y j = 0 ∧ X j ⬝ᵥ Y i = 0)
    (x : Fin G.n) (hx : ∀ i, f i ≠ x → IsIdempotentElem (E i))
    (e : Fin 4 ↪ Fin N) (he : ∀ i, (f i = x ∧ E i ≠ 0) ↔ i ∈ Set.range e)
    (hq : ∀ i, E (e i) * E (e i) = (3 / 4 : ℂ) • E (e i))
    {n m k : ℕ} (hn : 0 < n) (hm : 5 * n < m) (hd : IsFittingPencilDegeneration G n m k) :
    HaemersSeparation ∧ SpectrumSeparation ∧ IndependenceSeparation ∧ CapacitySeparation := by
  have ht := labelledMeasurement_pairingGraph (G := G) (X := X) (Y := Y) f E hp hs ho x hx e he hq
  have hh : haemersBound (pairingGraph X Y) ≤ 5 := by
    simpa using haemersBound_pairingGraph X Y hxy
  exact separations_of_labelledMeasurement hG hN ht hh (classical_pairingGraph hxy a ha) hn hm hd

end B0189

end
