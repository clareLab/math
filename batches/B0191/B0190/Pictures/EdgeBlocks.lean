module

public import B0190.Pictures.RuleTables
public import B0190.Pictures.Subsets

@[expose] public section

namespace B0190.Statements.Diagram

noncomputable section

open scoped Classical

variable {α V : Type*} {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a : List α} (L : Diagram P G a a)

def edgeSign (s : L.Edge) := decide ((L.label s).2 ≠ 1)

def initialColours [Inhabited L.EdgeColour] : Values L.cells L.EdgeColour :=
  extendSites (fun s : L.Edge => (s, false))

def finalColours [Inhabited L.EdgeColour] : Values L.cells L.EdgeColour :=
  extendSites ((fun s : L.Edge => (s, L.edgeSign s)) ∘ L.edge.symm)

theorem coloured [Inhabited L.EdgeColour] :
    L.Coloured id L.initialColours L.finalColours := by
  refine ⟨source_colours id (fun s => (s, false)) (fun _ => rfl),
    target_colours id (fun s => (s, L.edgeSign s)) ?_⟩
  intro s
  simp [edgeSign]

def blockBase := 6 * Fintype.card L.Edge

variable [Fintype V] [DecidableEq V]

theorem exists_edge_blocks (z : L.Edge → ℕ) (hz : ∀ s, 0 < z s)
    (hd : L.blockBase ^ (Finset.univ.sup z) ∣ Fintype.card V)
    (p : L.Edge → Equiv.Perm V)
    (hp : ∀ s, (L.label s).2 = 1 → p s = 1)
    (hm : ∀ s, (L.label s).2 ≠ 1 →
      2 * (Finset.univ.filter fun x => p s x = x).card ≤ Fintype.card V) :
    ∃ A : L.EdgeColour → Set (L.Edge × V),
      (∀ i j x, x ∈ A i → x ∈ A j → i = j) ∧
      (∀ i, Nat.card (A i) * L.blockBase ^ z i.1 = Nat.card (L.Edge × V)) ∧
      ∀ s x, (x.1, p s x.2) ∈ A (s, L.edgeSign s) ↔ x ∈ A (s, false) := by
  have he (s : L.Edge) : L.blockBase ^ z s ∣ Fintype.card V :=
    dvd_trans (pow_dvd_pow _ (Finset.le_sup (f := z) (Finset.mem_univ s))) hd
  choose m hm₁ hm₂ using fun s => exists_block_size
    (show L.blockBase = 6 * Fintype.card L.Edge from rfl) (hz s) (he s)
  have he₁ (s) : L.edgeSign s = false → p s = 1 := by
    simpa [edgeSign] using hp s
  have he₂ (s) : L.edgeSign s = true →
      2 * (Finset.univ.filter fun x => p s x = x).card ≤ Fintype.card V := by
    simpa [edgeSign] using hm s
  choose B hB hdis hmap using fun s =>
    exists_pair_of_subsets (p s) (L.edgeSign s) (he₁ s) (he₂ s) (m s) (hm₁ s)
  refine ⟨fun i => fibre i.1 (B i.1 i.2), fibre_disjoint B hdis, ?_, ?_⟩
  · intro i
    rw [fibre_card, hB, hm₂, Nat.card_prod, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card]
  · intro s x
    exact and_congr_right fun _ => hmap s x.2

end

end B0190.Statements.Diagram
