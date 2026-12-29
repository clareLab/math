module

public import B0186.DirectProduct
public import B0186.Presentation
public import Mathlib.GroupTheory.QuotientGroup.Basic

public section

namespace B0186

open Statements

universe u

open SimpleGraph

theorem bipartite_equiv (I J : Type) :
    Nonempty (artin (completeBipartiteGraph I J) ≃* (FreeGroup I × FreeGroup J)) := by
  let G := completeBipartiteGraph I J
  have e : Subgroup.normalClosure (rels G) = Subgroup.normalClosure (cross I J) := by
    apply le_antisymm
    · apply Subgroup.normalClosure_le_normal
      rintro _ ⟨x, y, h, rfl⟩
      cases x with
      | inl i =>
        cases y with
        | inl j => simp [G] at h
        | inr j =>
          have hr : commutatorWord (Sum.inr j) (Sum.inl i) ∈ cross I J := ⟨i, j, rfl⟩
          have hi := (Subgroup.normalClosure (cross I J)).inv_mem
            (Subgroup.subset_normalClosure hr)
          simpa [commutatorWord, mul_assoc] using hi
      | inr j =>
        cases y with
        | inl i => exact Subgroup.subset_normalClosure ⟨i, j, rfl⟩
        | inr i => simp [G] at h
    · apply Subgroup.normalClosure_mono
      rintro _ ⟨i, j, rfl⟩
      exact ⟨Sum.inr j, Sum.inl i, by simp [G], rfl⟩
  obtain ⟨p⟩ := cross_equiv I J
  exact ⟨(QuotientGroup.quotientMulEquivOfEq e).trans p⟩

theorem bipartite_matching (I J : Type) :
    matching (completeBipartiteGraph I J) ↔
      IsEmpty I ∨ IsEmpty J ∨ (Subsingleton I ∧ Subsingleton J) := by
  constructor
  · intro hm
    rcases isEmpty_or_nonempty I with hi | hi'
    · exact Or.inl hi
    rcases isEmpty_or_nonempty J with hj | hj'
    · exact Or.inr (Or.inl hj)
    let i := Classical.choice hi'
    let j := Classical.choice hj'
    refine Or.inr (Or.inr ⟨⟨fun x y => ?_⟩, ⟨fun x y => ?_⟩⟩)
    · exact Sum.inl.inj (hm (.inr j) (.inl x) (.inl y) (by simp) (by simp))
    · exact Sum.inr.inj (hm (.inl i) (.inr x) (.inr y) (by simp) (by simp))
  · intro h x y z hy hz
    cases x <;> cases y <;> cases z <;> simp_all [completeBipartiteGraph_adj]
    all_goals
      rcases h with hi | hj | ⟨hi, hj⟩
      · exact isEmptyElim (show I by assumption)
      · exact isEmptyElim (show J by assumption)
      · exact Subsingleton.elim _ _

theorem free_presentation (S : Type) :
    Nonempty (PresentedGroup (∅ : Set (FreeGroup S)) ≃* FreeGroup S) := by
  have e : Subgroup.normalClosure (∅ : Set (FreeGroup S)) = ⊥ :=
    Subgroup.normalClosure_eq_bot_iff.mpr (Set.empty_subset _)
  exact ⟨(QuotientGroup.quotientMulEquivOfEq e).trans QuotientGroup.quotientBot⟩

theorem free_stable (S : Type) (F : Type*) [Field F] :
    stable F (∅ : Set (FreeGroup S)) false := by
  intro ε he
  refine ⟨1, one_pos, ?_⟩
  intro n hn A _
  refine ⟨n, A, hn, Or.inr rfl, fun _ h => h.elim, fun i => ?_⟩
  rw [Statements.dist, B0174.Statements.padDist, sub_self, Matrix.rank_zero, Nat.cast_zero]
  exact mul_pos he (Nat.cast_pos.mpr hn)

theorem direct_product_criterion : DirectProductCriterion.{u} := by
  refine ⟨fun S => ⟨free_presentation S, free_residually_finite S,
    fun k _ => free_stable S k⟩, ?_⟩
  intro I J _ _
  have hi := free_residually_finite I
  have hj := free_residually_finite J
  refine ⟨cross_finite I J, cross_equiv I J, inferInstance, ?_⟩
  rintro S _ R hR ⟨e⟩
  obtain ⟨f⟩ := bipartite_equiv I J
  let G := completeBipartiteGraph I J
  have he : Nonempty (PresentedGroup R ≃* artin G) := ⟨e.trans f.symm⟩
  constructor
  · intro h k _ ε hε
    obtain ⟨⟨a, b, K, H, L, hb, ha⟩, bounds⟩ := quantitative_classification.{u} _ G S R hR he
    obtain ⟨hp, -⟩ := bounds a b K H L hb ha
    obtain ⟨hd, hu⟩ := hp ((bipartite_matching I J).mpr h) ε hε
    exact ⟨_, hd, hu k⟩
  · intro k _ _ flex
    have hc := rank_classification _ G S R hR he k
    exact (bipartite_matching I J).symm.trans (by cases flex; exact hc.1; exact hc.2)

theorem free_cyclic_retract : FreeCyclicRetract.{u} := by
  intro T U hU i p hi k _ _ hs
  obtain ⟨a, b, K, L, h, -, -⟩ :=
    (retract_transfer.{u} _ T pathRels U).1 inferInstance hU i p hi
  exact (free_times_cyclic.{u}).2.2.2.2.2 k (stable_retract h hs)

theorem free_cyclic_separation : FreeCyclicSeparation.{u} := by
  intro T U a b K L h flex c hc hcl δ hd N
  have hl := loss_pos flex h.2.1
  have hk := h.1
  let θ := 1 - c * loss flex L / rankGap
  have hr := rankGap_pos
  have hp : 0 < θ := sub_pos.mpr ((div_lt_one hr).mpr ((lt_div_iff₀ hl).mp hcl))
  have ht : θ < 1 := sub_lt_self _ (by positivity)
  have he : (1 - θ) * rankGap / loss flex L = c := by
    unfold θ
    rw [sub_sub_cancel, div_mul_cancel₀ _ hr.ne', mul_div_cancel_right₀ _ hl.ne']
  obtain ⟨n, A, hn, hA⟩ := path_examples.{u}
    (min δ (θ * rankGap) / K) (div_pos (lt_min hd (mul_pos hp hr)) (by positivity)) N
  refine ⟨n, substTuple a A, hn, ?_⟩
  intro k _ _
  have tr := transfer_far h (Nat.zero_lt_of_lt hn) hd hr hp ht (hA k).1 (hA k).2
  have gap := tr.2 flex
  rw [he] at gap
  rw [map_subst]
  exact ⟨tr.1, gap⟩

end B0186
