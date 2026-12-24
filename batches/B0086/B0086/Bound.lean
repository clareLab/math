module

public import B0086.Interpolation
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

namespace B0086

universe v w

def reducedExponent (q n : ℕ) : ℕ :=
  if n = 0 then 0 else (n - 1) % (q - 1) + 1

theorem reducedExponent_le (q n : ℕ) : reducedExponent q n ≤ n := by
  unfold reducedExponent
  split_ifs with h
  · omega
  · have := Nat.mod_le (n - 1) (q - 1)
    omega

theorem reducedExponent_lt {q : ℕ} (hq : 2 ≤ q) (n : ℕ) : reducedExponent q n < q := by
  unfold reducedExponent
  split_ifs with h
  · omega
  · have := Nat.mod_lt (n - 1) (show 0 < q - 1 by omega)
    omega

variable {K : Type v} [Field K] [Fintype K]

theorem pow_reducedExponent (c : K) (n : ℕ) :
    c ^ reducedExponent (Fintype.card K) n = c ^ n := by
  unfold reducedExponent
  split_ifs with h
  · rw [h]
  · by_cases hc : c = 0
    · rw [hc, zero_pow (Nat.succ_ne_zero _), zero_pow h]
    · have h1 : c ^ (Fintype.card K - 1) = 1 := FiniteField.pow_card_sub_one_eq_one c hc
      have hdiv := Nat.div_add_mod (n - 1) (Fintype.card K - 1)
      conv_rhs =>
        rw [show n = (Fintype.card K - 1) * ((n - 1) / (Fintype.card K - 1)) +
          ((n - 1) % (Fintype.card K - 1) + 1) by omega]
      rw [pow_add c ((Fintype.card K - 1) * ((n - 1) / (Fintype.card K - 1))), pow_mul, h1,
        one_pow, one_mul]

open MvPolynomial in
theorem card_le_boundedSumCount {O : Type w} {d : ℕ} (T : DecisionTree (Fin d) K O) (m : ℕ)
    (S : Finset (Fin d → K)) (hinj : Set.InjOn T.output S) (hcost : ∀ s ∈ S, T.cost s ≤ m) :
    S.card ≤ boundedSumCount (Fintype.card K) d m := by
  classical
  set q := Fintype.card K with hq
  have hq2 : 2 ≤ q := (Fintype.one_lt_card : 1 < Fintype.card K)
  set A : Finset (Fin d → Fin q) := Finset.univ.filter fun a => ∑ i, (a i : ℕ) ≤ m with hA
  let M : Matrix S A K := fun s a => ∏ i, s.1 i ^ (a.1 i : ℕ)
  have hsurj : Function.Surjective M.mulVecLin := by
    intro g
    obtain ⟨P, hP, hPS⟩ :=
      T.interpolation m S hinj hcost fun x => if h : x ∈ S then g ⟨x, h⟩ else 0
    let red : (Fin d →₀ ℕ) → (Fin d → Fin q) := fun e i =>
      ⟨reducedExponent q (e i), reducedExponent_lt hq2 _⟩
    have hmaps : ∀ e ∈ P.support, red e ∈ A := by
      intro e he
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      calc ∑ i, (red e i : ℕ) ≤ ∑ i, e i :=
            Finset.sum_le_sum fun i _ => reducedExponent_le _ _
        _ = e.sum fun _ n => n := (Finsupp.sum_fintype e (fun _ n => n) fun _ => rfl).symm
        _ ≤ P.totalDegree := le_totalDegree he
        _ ≤ m := hP
    have key : ∀ x : Fin d → K, eval x P = ∑ a ∈ A, (∏ i, x i ^ (a i : ℕ)) *
        ∑ e ∈ P.support with red e = a, P.coeff e := by
      intro x
      rw [eval_eq', ← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [Finset.mem_filter] at he
      rw [mul_comm]
      congr 1
      rw [← he.2]
      exact Finset.prod_congr rfl fun i _ => (pow_reducedExponent _ _).symm
    let coef : (Fin d → Fin q) → K := fun a =>
      ∑ e ∈ P.support with red e = a, P.coeff e
    refine ⟨fun a => coef a.1, ?_⟩
    funext s
    calc (M.mulVecLin fun a => coef a.1) s
        = ∑ a ∈ A, (∏ i, s.1 i ^ (a i : ℕ)) * coef a :=
          Finset.sum_coe_sort A fun a => (∏ i, s.1 i ^ (a i : ℕ)) * coef a
      _ = eval s.1 P := (key s.1).symm
      _ = g s := by rw [hPS s.1 s.2, dite_eq_left s.2]
  have hr : M.rank = Fintype.card S := by
    unfold Matrix.rank
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fintype_fun_eq_card]
  have hw := M.rank_le_card_width
  rw [hr, Fintype.card_coe, Fintype.card_coe] at hw
  exact hw

open scoped Classical in
theorem card_image_output_le {O : Type w} {d : ℕ} (T : DecisionTree (Fin d) K O) (m : ℕ)
    (W : Finset (Fin d → K)) (hcost : ∀ x ∈ W, T.cost x ≤ m) :
    (W.image T.output).card ≤ boundedSumCount (Fintype.card K) d m := by
  obtain ⟨u, hu, hinj, himg⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn
    (W : Set (Fin d → K)) (W.image T.output) (by rw [Set.SurjOn, Finset.coe_image])
  rw [← himg, Finset.card_image_of_injOn hinj]
  exact card_le_boundedSumCount T m u hinj fun x hx => hcost x (hu hx)

end B0086
