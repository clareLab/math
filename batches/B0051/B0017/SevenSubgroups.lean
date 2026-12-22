module

public import B0017.SixSubgroups

@[expose] public section

namespace B0017.Z4Cube
open B0017.Statements
open Finset
noncomputable section

variable {I J G E : Type} [AddCommGroup G] [AddCommGroup E]

theorem of_exponent [Finite G] {p : ℕ} (H : I → AddSubgroup G) (exp : ∀ t : G, p • t = 0) :
    IsRepresentable p (logIndex p H) := by
  let _ : Module (ZMod p) G := AddCommGroup.zmodModule exp
  exact ⟨G, _, inferInstance, _, fun i => AddSubgroup.toZModSubmodule p (H i), rfl⟩

theorem linear_pull {p : ℕ} {h : Finset I → ℝ} (lin : IsRepresentable p h) (e : J ↪ I) :
    IsRepresentable p (fun s => h (s.map e)) := by
  obtain ⟨M, add, fin, modu, U, rfl⟩ := lin
  refine ⟨M, add, fin, modu, U ∘ e, ?_⟩
  funext s
  rw [logIndex, logIndex, inf_map]
  rfl

variable [Finite E] (exp : ∀ t : E, t + t = 0)

include exp in
theorem binary_of_counts {H : I → AddSubgroup (W × E)}
    (U : I → AddSubgroup ((V × V) × E))
    (card : ∀ s : Finset I, Nat.card ↥(s.inf H) = Nat.card ↥(s.inf U)) :
    IsRepresentable 2 (logIndex 2 H) := by
  have eq : logIndex 2 H = logIndex 2 U := by
    have top := card ∅
    rw [inf_empty, inf_empty, AddSubgroup.card_top, AddSubgroup.card_top] at top
    funext s
    rw [logIndex, logIndex, card, top]
  rw [eq]
  apply of_exponent
  intro t
  rw [two_smul]
  exact Prod.ext (Prod.ext (twice _) (twice _)) (exp _)

theorem isRepresentable_of_linearization {H : I → AddSubgroup (W × E)} (r : GF2Linearizable H) :
    IsRepresentable 2 (logIndex 2 H) := by
  obtain ⟨modu, U, card⟩ := linearization_intersections r
  refine ⟨_, inferInstance, inferInstance, modu, U, ?_⟩
  funext s
  have eq : ∀ a : Finset I, a.inf (fun i => (U i).toAddSubgroup) = (a.inf U).toAddSubgroup := by
    classical
    intro a
    induction a using Finset.induction_on with
    | empty => rw [inf_empty, inf_empty]; rfl
    | @insert i a hi ih => rw [inf_insert, inf_insert, ih]; rfl
  rw [logIndex, logIndex, eq, card, Nat.card_congr (digits E 0)]
  rfl

end
end B0017.Z4Cube
