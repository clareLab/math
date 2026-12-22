module

public import B0051.IntegerCertificates

@[expose] public section

namespace B0051
open B0017.Statements B0017.Z4Cube
open Finset

def offset : Fin 4 → Label → V :=
  ![![vec 0, vec 0, vec 0, vec 0, vec 2, vec 3, vec 1], ![vec 0, vec 0, vec 0, vec 0, vec 0, vec 1,
    vec 1], ![vec 0, vec 0, vec 0, vec 0, vec 0, vec 2, vec 1], ![vec 0, vec 0, vec 4, vec 0, vec
    2, vec 0, vec 0]]

def binaryForm (ρ : Fin 4) (i : Label) : V × V →+ Fin 2 × Fin 2 :=
  AddMonoidHom.mk' (fun m => (dot (normal i) m.1 + dot (offset ρ i) m.2, dot (normal i) m.2))
    (fun x y => by
      ext
      · simp only [Prod.fst_add, Prod.snd_add, dot_add]
        abel_nf
      · simp only [Prod.snd_add, dot_add])

theorem binary_counts : ∀ ρ : Fin 4, ∀ s : Finset Label,
    (univ.filter fun m : V × V => ∀ i ∈ s, binaryForm ρ i m = 0).card =
      2 ^ (6 - rankSum (orbitRepresentative (Fin.natAdd 4 ρ)) s) := by
  decide +kernel

theorem binary_representable (ρ : Fin 4) :
    IsRepresentable 2 (fun s => (rankSum (orbitRepresentative (Fin.natAdd 4 ρ)) s : ℝ)) := by
  have exp (x : V × V) : 2 • x = 0 := by
    rw [two_smul]
    exact Prod.ext (twice _) (twice _)
  convert of_exponent (p := 2) (fun i => (binaryForm ρ i).ker) exp using 1
  funext s
  refine (logIndex_of_card 2 6 _ (by norm_num) _ s ?_ ?_ (rankSum_le _ s)).symm
  · rw [Nat.card_eq_fintype_card]
    rfl
  · have e : ↥(s.inf fun i => (binaryForm ρ i).ker) ≃
        {m : V × V // ∀ i ∈ s, binaryForm ρ i m = 0} :=
      Equiv.subtypeEquivRight fun m => by
        rw [mem_meet]
        simp only [AddMonoidHom.mem_ker]
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype, binary_counts]

end B0051
