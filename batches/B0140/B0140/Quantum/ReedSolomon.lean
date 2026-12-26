module

public import B0140.Quantum.Linear
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section

namespace B0140

open B0047

open Polynomial

variable {β : Type} [Fintype β] [DecidableEq β] {F : Type} [Field F]

noncomputable def evaluationMap (m : ℕ) (α : β → F) : degreeLT F m →ₗ[F] (β → F) :=
  LinearMap.pi (fun i => leval (α i)) ∘ₗ (degreeLT F m).subtype

omit [Fintype β] [DecidableEq β] in
theorem evaluationMap_apply (m : ℕ) (α : β → F) (f : degreeLT F m) (i : β) :
    evaluationMap m α f i = (f : F[X]).eval (α i) :=
  rfl

omit [Fintype β] [DecidableEq β] in
theorem degree_lt_card_of_mem {m : ℕ} {s : Finset β} (f : degreeLT F m) (hm : m ≤ s.card) :
    (f : F[X]).degree < s.card :=
  (mem_degreeLT.mp f.2).trans_le (by exact_mod_cast hm)

omit [DecidableEq β] in
theorem evaluationMap_injective {m : ℕ} {α : β → F} (hα : Function.Injective α)
    (hm : m ≤ Fintype.card β) : Function.Injective (evaluationMap m α) := by
  refine (injective_iff_map_eq_zero _).mpr fun f hf => Subtype.ext ?_
  refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero (s := Finset.univ)
    (fun a _ b _ h => hα h) (degree_lt_card_of_mem f (by rwa [Finset.card_univ])) fun i _ => ?_
  rw [← evaluationMap_apply, hf, Pi.zero_apply]

instance (m : ℕ) : FiniteDimensional F (degreeLT F m) :=
  Module.Finite.equiv (degreeLTEquiv F m).symm

theorem finrank_degreeLT (m : ℕ) : Module.finrank F (degreeLT F m) = m := by
  rw [(degreeLTEquiv F m).finrank_eq, Module.finrank_fin_fun]

theorem finrank_ker_evaluationMap {m : ℕ} {α : β → F} (hα : Function.Injective α)
    (Z : β → Prop) [DecidablePred Z] :
    Module.finrank F (LinearMap.ker (restrictMap F Z ∘ₗ evaluationMap m α)) =
      m - min (Finset.univ.filter Z).card m := by
  set s := Finset.univ.filter Z
  have hinj : Set.InjOn α s := fun a _ b _ h => hα h
  rcases le_total m s.card with hle | hle
  · have hbot : LinearMap.ker (restrictMap F Z ∘ₗ evaluationMap m α) = ⊥ := by
      refine (Submodule.eq_bot_iff _).mpr fun f hf => Subtype.ext ?_
      rw [mem_ker_restrictMap] at hf
      refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero (s := s) hinj
        (degree_lt_card_of_mem f hle) fun i hi => ?_
      rw [← evaluationMap_apply]
      exact hf i (Finset.mem_filter.mp hi).2
    rw [hbot, finrank_bot, min_eq_right hle, Nat.sub_self]
  · have hsurj : Function.Surjective (restrictMap F Z ∘ₗ evaluationMap m α) := by
      intro r
      let r' : β → F := fun i => if h : Z i then r ⟨i, h⟩ else 0
      have hdeg : Lagrange.interpolate s α r' ∈ degreeLT F m :=
        mem_degreeLT.mpr ((Lagrange.degree_interpolate_lt r' hinj).trans_le
          (by exact_mod_cast hle))
      refine ⟨⟨_, hdeg⟩, funext fun i => ?_⟩
      have hi : (i : β) ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩
      change (Lagrange.interpolate s α r').eval (α i) = r i
      rw [Lagrange.eval_interpolate_at_node r' hinj hi]
      simp [r', i.2]
    have hrank := LinearMap.finrank_range_add_finrank_ker
      (restrictMap F Z ∘ₗ evaluationMap m α)
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
      Fintype.card_subtype, finrank_degreeLT] at hrank
    rw [min_eq_left hle]
    exact (Nat.sub_eq_of_eq_add (hrank.symm.trans (add_comm _ _))).symm

variable {n : ℕ} [Fact (n + 1).Prime]

open scoped Classical in
theorem card_vanish_evaluationCode {m : ℕ} {α : β → ZMod (n + 1)} (hα : Function.Injective α)
    (hm : m ≤ Fintype.card β) (Z : β → Prop) [DecidablePred Z] :
    (Finset.univ.filter fun x : β → Fin (n + 1) =>
      subgroupCode (LinearMap.range (evaluationMap m α)).toAddSubgroup x ∧
        ∀ i, Z i → x i = 0).card =
      (n + 1) ^ (m - min (Finset.univ.filter Z).card m) :=
  (card_filter_iff fun _ => Iff.rfl).trans
    ((card_filter_range_vanish _ (evaluationMap_injective hα hm) Z).trans
      (by rw [finrank_ker_evaluationMap hα]))

omit [DecidableEq β] in
theorem natCard_evaluationCode {m : ℕ} {α : β → ZMod (n + 1)} (hα : Function.Injective α)
    (hm : m ≤ Fintype.card β) :
    Nat.card (LinearMap.range (evaluationMap m α)).toAddSubgroup = (n + 1) ^ m := by
  rw [natCard_range _ (evaluationMap_injective hα hm), finrank_degreeLT]

end B0140
