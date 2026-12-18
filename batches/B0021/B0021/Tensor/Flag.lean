module

public import B0021.Tensor.Restrict
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Logic.Equiv.Prod

@[expose] public section

namespace B0021

open Statements Finset

noncomputable section

variable {K : Type*} [CommSemiring K] {F G κ κ' : Type*} [DecidableEq F] [DecidableEq G]

def flagSum (B : F → Tensor κ K) : Tensor (F × κ) K :=
  fun x => if ∀ i, (x i).1 = (x 0).1 then B (x 0).1 fun i => (x i).2 else 0

def flagPowerEquiv (F κ : Type*) (m : ℕ) : (Fin m → F) × (Fin m → κ) ≃ (Fin m → F × κ) :=
  (Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => F) fun _ => κ).symm

theorem relabel_flagSum (π : Equiv.Perm (Fin 4)) (B : F → Tensor κ K) :
    relabel π (flagSum B) = flagSum fun f => relabel π (B f) := by
  funext x
  simp only [relabel, flagSum, Function.comp_def]
  by_cases h : ∀ i, (x i).1 = (x 0).1
  · have h' : ∀ i, (x (π i)).1 = (x (π 0)).1 := fun i => (h (π i)).trans (h (π 0)).symm
    rw [ite_eq_left h', ite_eq_left h, h (π 0)]
  · have h' : ¬∀ i, (x (π i)).1 = (x (π 0)).1 := by
      intro h'
      refine h fun i => ?_
      have a := h' (π.symm i)
      have b := h' (π.symm 0)
      simp only [Equiv.apply_symm_apply] at a b
      exact a.trans b.symm
    rw [ite_eq_right h', ite_eq_right h]

theorem castTensor_flagSum (L : Type*) [CommSemiring L] (B : F → Tensor κ ℕ) :
    castTensor L (flagSum B) = flagSum fun f => castTensor L (B f) := by
  funext x
  simp only [castTensor, flagSum, Nat.cast_ite, Nat.cast_zero]

private theorem flagSum_const (B : F → Tensor κ K) (f : F) (z : Fin 4 → κ) :
    flagSum B (fun i => (f, z i)) = B f z := by
  simp [flagSum]

private theorem restricts_of_eq_comp {α β : Type*} [Fintype α] (S : Tensor α K)
    {T : Tensor β K} (f : Fin 4 → β → α) (hT : ∀ y, T y = S fun i => f i (y i)) :
    Restricts S T := by
  classical
  refine ⟨fun i y x => if x = f i y then 1 else 0, fun y => ?_⟩
  rw [hT y, Fintype.sum_eq_single (fun i => f i (y i))]
  · simp
  · intro x hx
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    rw [Finset.prod_eq_zero (mem_univ i) (by simp [hi]), zero_mul]

variable [Fintype F] [Fintype G] [Fintype κ] [Fintype κ']

omit [DecidableEq F] in
private theorem sum_flag_split (φ : (Fin 4 → F × κ) → K) :
    ∑ x, φ x = ∑ u : Fin 4 → F, ∑ v : Fin 4 → κ, φ fun i => (u i, v i) := by
  rw [← (flagPowerEquiv F κ 4).sum_comp, Fintype.sum_prod_type]
  rfl

theorem restricts_flagSum_block (B : F → Tensor κ K) (f : F) :
    Restricts (flagSum B) (B f) :=
  restricts_of_eq_comp (flagSum B) (fun _ z => (f, z)) fun z => (flagSum_const B f z).symm

set_option linter.unusedSectionVars false in
theorem restricts_flagSum_embed {B : F → Tensor κ K} {B' : G → Tensor κ' K} (e : G ↪ F)
    (h : ∀ g, Restricts (B (e g)) (B' g)) : Restricts (flagSum B) (flagSum B') := by
  choose A hA using h
  refine ⟨fun i y x => if x.1 = e y.1 then A y.1 i y.2 x.2 else 0, fun y => ?_⟩
  have hsum : ∀ v : Fin 4 → κ,
      ∑ u : Fin 4 → F, (∏ i, if u i = e (y i).1 then A (y i).1 i (y i).2 (v i) else 0) *
          flagSum B (fun i => (u i, v i)) =
        (∏ i, A (y i).1 i (y i).2 (v i)) * flagSum B (fun i => (e (y i).1, v i)) := by
    intro v
    rw [Fintype.sum_eq_single (fun i => e (y i).1)]
    · simp
    · intro u hu
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
      exact mul_eq_zero_of_left (Finset.prod_eq_zero (mem_univ i) (ite_eq_right hi)) _
  rw [sum_flag_split, Finset.sum_comm]
  refine Eq.trans ?_ (Finset.sum_congr rfl fun v _ => (hsum v).symm)
  by_cases hy : ∀ i, (y i).1 = (y 0).1
  · obtain ⟨g, w, rfl⟩ : ∃ g w, y = fun i => (g, w i) :=
      ⟨(y 0).1, fun i => (y i).2, funext fun i => Prod.ext (hy i) rfl⟩
    simp only [flagSum_const]
    exact hA g w
  · have h0 : ∀ v : Fin 4 → κ, flagSum B (fun i => (e (y i).1, v i)) = 0 := by
      intro v
      unfold flagSum
      rw [ite_eq_right]
      intro h
      exact hy fun i => e.injective (h i)
    have h1 : flagSum B' y = 0 := by
      unfold flagSum
      rw [ite_eq_right hy]
    simp only [h0, h1, mul_zero, Finset.sum_const_zero]

set_option linter.unusedSectionVars false in
theorem tensorPower_flagSum (B : F → Tensor κ K) (m : ℕ) :
    tensorPower (flagSum B) m =
      reindex (flagPowerEquiv F κ m)
        (flagSum fun f : Fin m → F => kronFamily fun j => B (f j)) := by
  funext x
  show (∏ k, flagSum B fun i => x i k) =
    flagSum (fun f : Fin m → F => kronFamily fun j => B (f j))
      (fun i => ((fun k => (x i k).1), (fun k => (x i k).2)))
  simp only [flagSum, kronFamily]
  split_ifs with hc
  · exact Finset.prod_congr rfl fun k _ => ite_eq_left fun i => congrFun (hc i) k
  · have hne : ∃ i k, (x i k).1 ≠ (x 0 k).1 := by
      by_contra hne
      exact hc fun i => funext fun k => not_not.mp fun hik => hne ⟨i, k, hik⟩
    obtain ⟨i, k, hik⟩ := hne
    exact Finset.prod_eq_zero (mem_univ k) (ite_eq_right fun h' => hik (h' i))

end

end B0021
