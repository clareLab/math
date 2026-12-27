module

public import B0017.KernelSplit
public import B0017.FanoModels
public import B0017.MissingPair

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

theorem mixed_pull {h : Finset I → ℝ} (mix : IsMixedRepresentable h) (e : J ↪ I) :
    IsMixedRepresentable (fun s => h (s.map e)) := by
  rcases mix with lin | ⟨f, g, a, b, rfl⟩
  · exact Or.inl (linear_pull lin e)
  exact Or.inr ⟨_, _, linear_pull a e,
    b.imp (fun h => linear_pull h e) (fun h => linear_pull h e), rfl⟩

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
  rw [logIndex, logIndex, eq, card, Nat.card_congr (code E 0)]
  rfl

include exp in
theorem aligned_mixed {H : Label → AddSubgroup (W × E)} (al : Aligned H) :
    IsMixedRepresentable (logIndex 2 H) := by
  by_cases full : FullPairs H
  · have bin := of_exponent (p := 2) (kerRestrict H)
      (by intro x; rw [two_smul]; exact kerRestrict_exponent exp x)
    rcases models (retained H) with ⟨v, ok⟩ | ⟨v, ok⟩
    · have eq := logIndex_split al full ok
      rw [Nat.card_eq_fintype_card, ZMod.card] at eq
      exact Or.inr ⟨_, _, bin, Or.inl (of_exponent _ (by
        intro x; rw [← Nat.cast_smul_eq_nsmul (ZMod 2), ZMod.natCast_self, zero_smul])), eq⟩
    · have eq := logIndex_split al full ok
      rw [Nat.card_eq_fintype_card, ZMod.card] at eq
      exact Or.inr ⟨_, _, bin, Or.inr (of_exponent _ (by
        intro x; rw [← Nat.cast_smul_eq_nsmul (ZMod 7), ZMod.natCast_self, zero_smul])), eq⟩
  obtain ⟨U, matchAll⟩ := exists_binary_of_not_fullPairs exp al full
  exact Or.inl (binary_of_counts exp U matchAll)

include exp in
theorem at_most_seven [Fintype I] (small : Fintype.card I ≤ 7)
    (H : I → AddSubgroup (W × E)) : IsMixedRepresentable (logIndex 2 H) := by
  by_cases hcov : CoversAllPlanes H
  · obtain ⟨e, he⟩ := hcov.label small
    have ok : Aligned (H ∘ e.symm) := by
      intro i
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using he (e.symm i)
    have h := mixed_pull (aligned_mixed exp ok) e.toEmbedding
    have eq : (fun s => logIndex 2 (H ∘ e.symm) (s.map e.toEmbedding)) = logIndex 2 H := by
      funext s
      simp only [logIndex, inf_map, Function.comp_def, Equiv.coe_toEmbedding,
        Equiv.symm_apply_apply]
    exact eq ▸ h
  exact Or.inl (isRepresentable_of_linearization (missing exp hcov))

end
end B0017.Z4Cube
