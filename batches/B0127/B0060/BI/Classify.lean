module

public import B0060.Gadget.Criterion
public import B0060.BI.Endo

@[expose] public section

namespace B0060.BI

open Statements Statements.BI

universe u

variable {I : ConstraintSystem}

theorem classify (k : ModelClass) (hI : ¬ SolvableIn k.model.{u} I)
    (e : Const I ≃ Fin (Nat.card (Const I))) (J : Type) [Fintype J] [DecidableEq J]
    {𝒜 : Type u} [CStarAlgebra 𝒜] (h𝒜 : k.model 𝒜) (h : (J → Elt I) → Elt I → 𝒜)
    (hh : IsQHom false ((B I e).pow J) (B I e) h) : IsClassical h := by
  classical
  have hid : ∀ ι w c, blockEndo h ι w c = if w = c then Qι h ι else 0 := by
    intro ι w c
    have hspec := blockEndo_spec e hh ι
    have h0 : blockEndo h ι .s (.const .col) = 0 := by
      by_contra hne
      exact hI (solution_of_cornerEndo k h𝒜 hspec hne)
    exact cornerEndo_id hspec h0 w c
  have hS : ∀ (a : J → Base I) (c : Base I), h (fun ι => .base (a ι)) (.base c) =
      ∑ ι ∈ Finset.univ.filter (fun ι => a ι = c), Qι h ι := by
    intro a c
    rw [h_base_eq_sum e hh a c, Finset.sum_filter]
    exact Finset.sum_congr rfl fun ι _ => hid ι (a ι) c
  have hcomm : ∀ U V : Finset J, Commute (∑ ι ∈ U, Qι h ι) (∑ ι ∈ V, Qι h ι) := by
    intro U V
    unfold Commute SemiconjBy
    rw [sum_mul_sum_of_orth _ (Qι_idem e hh) (Qι_orth e hh),
      sum_mul_sum_of_orth _ (Qι_idem e hh) (Qι_orth e hh), Finset.inter_comm]
  have hform : ∀ w w', h w w' = (List.ofFn fun j : Fin 4 =>
      ∑ ι ∈ Finset.univ.filter (fun ι => coord I j (w ι) = coord I j w'), Qι h ι).prod := by
    intro w w'
    rw [coord_prod e hh w w']
    congr 1
    exact List.ofFn_inj.mpr (funext fun j => hS _ _)
  intro w a w' b
  rw [hform w a, hform w' b]
  refine Commute.list_prod_left _ _ fun x hx => Commute.list_prod_right _ _ fun y hy => ?_
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
  obtain ⟨j', rfl⟩ := List.mem_ofFn.mp hy
  exact hcomm _ _

theorem hasGadget_of_not_solvable (k : ModelClass) (hI : ¬ SolvableIn k.model.{u} I)
    (e : Const I ≃ Fin (Nat.card (Const I))) (orac : Bool) :
    HasGadget k.model.{u} orac (B I e) := by
  classical
  refine hasGadget_of_classical k.model (ModelClass.pointAlg k) fun 𝒜 _ h𝒜 p hp => ?_
  exact classify k hI e _ h𝒜 p ⟨hp.1, hp.2.1, hp.2.2.1, fun h => absurd h Bool.false_ne_true⟩

end B0060.BI
