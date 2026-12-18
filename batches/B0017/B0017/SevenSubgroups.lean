module

public import B0017.KernelSplit
public import B0017.FanoModels
public import B0017.MissingPair

@[expose] public section

namespace B0017.Threshold
open B0017.Statements
open Finset
noncomputable section

variable {I J G E : Type} [AddCommGroup G] [AddCommGroup E]

theorem of_exponent [Finite G] {p : ℕ} (H : I → AddSubgroup G) (exp : ∀ t : G, p • t = 0) :
    IsProfile p (profile p H) := by
  let _ : Module (ZMod p) G := AddCommGroup.zmodModule exp
  exact ⟨G, _, inferInstance, _, fun i => AddSubgroup.toZModSubmodule p (H i), rfl⟩

theorem linear_pull {p : ℕ} {h : Finset I → ℝ} (lin : IsProfile p h) (e : J ↪ I) :
    IsProfile p (fun s => h (s.map e)) := by
  obtain ⟨M, add, fin, modu, U, rfl⟩ := lin
  refine ⟨M, add, fin, modu, U ∘ e, ?_⟩
  funext s
  rw [profile, profile, inf_map]
  rfl

theorem mixed_pull {h : Finset I → ℝ} (mix : IsMixedProfile h) (e : J ↪ I) :
    IsMixedProfile (fun s => h (s.map e)) := by
  rcases mix with lin | ⟨f, g, a, b, rfl⟩
  · exact Or.inl (linear_pull lin e)
  exact Or.inr ⟨_, _, linear_pull a e,
    b.imp (fun h => linear_pull h e) (fun h => linear_pull h e), rfl⟩

variable [Finite E] (exp : ∀ t : E, t + t = 0)

include exp in
theorem binary_of_counts {H : I → AddSubgroup (W × E)}
    (U : I → AddSubgroup ((V × V) × E))
    (card : ∀ s : Finset I, Nat.card ↥(s.inf H) = Nat.card ↥(s.inf U)) :
    IsProfile 2 (profile 2 H) := by
  have eq : profile 2 H = profile 2 U := by
    have top := card ∅
    rw [inf_empty, inf_empty, AddSubgroup.card_top, AddSubgroup.card_top] at top
    funext s
    rw [profile, profile, card, top]
  rw [eq]
  apply of_exponent
  intro t
  rw [two_smul]
  exact Prod.ext (Prod.ext (twice _) (twice _)) (exp _)

theorem recoding_profile {H : I → AddSubgroup (W × E)} (r : BinaryRecoding H) :
    IsProfile 2 (profile 2 H) := by
  obtain ⟨modu, U, card⟩ := recoding_intersections r
  refine ⟨_, inferInstance, inferInstance, modu, U, ?_⟩
  funext s
  have eq : ∀ a : Finset I, a.inf (fun i => (U i).toAddSubgroup) = (a.inf U).toAddSubgroup := by
    classical
    intro a
    induction a using Finset.induction_on with
    | empty => rw [inf_empty, inf_empty]; rfl
    | @insert i a hi ih => rw [inf_insert, inf_insert, ih]; rfl
  rw [profile, profile, eq, card, Nat.card_congr (code E 0)]
  rfl

include exp in
theorem aligned_mixed {H : Label → AddSubgroup (W × E)} (al : Aligned H) :
    IsMixedProfile (profile 2 H) := by
  by_cases full : FullPairs H
  · have bin := of_exponent (p := 2) (ground H)
      (by intro x; rw [two_smul]; exact ground_exponent exp x)
    rcases models (retained H) with ⟨v, ok⟩ | ⟨v, ok⟩
    · have eq := split_profile al full ok
      rw [Nat.card_eq_fintype_card, ZMod.card] at eq
      exact Or.inr ⟨_, _, bin, Or.inl (of_exponent _ (by
        intro x; rw [← Nat.cast_smul_eq_nsmul (ZMod 2), ZMod.natCast_self, zero_smul])), eq⟩
    · have eq := split_profile al full ok
      rw [Nat.card_eq_fintype_card, ZMod.card] at eq
      exact Or.inr ⟨_, _, bin, Or.inr (of_exponent _ (by
        intro x; rw [← Nat.cast_smul_eq_nsmul (ZMod 7), ZMod.natCast_self, zero_smul])), eq⟩
  obtain ⟨U, matchAll⟩ := vacant exp al full
  exact Or.inl (binary_of_counts exp U matchAll)

include exp in
theorem at_most_seven [Fintype I] (small : Fintype.card I ≤ 7)
    (H : I → AddSubgroup (W × E)) : IsMixedProfile (profile 2 H) := by
  by_cases hit : Hits H
  · obtain ⟨e, he⟩ := hit.label small
    have ok : Aligned (H ∘ e.symm) := by
      intro i
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using he (e.symm i)
    have h := mixed_pull (aligned_mixed exp ok) e.toEmbedding
    have eq : (fun s => profile 2 (H ∘ e.symm) (s.map e.toEmbedding)) = profile 2 H := by
      funext s
      simp only [profile, inf_map, Function.comp_def, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
    exact eq ▸ h
  exact Or.inl (recoding_profile (missing exp hit))

end
end B0017.Threshold
