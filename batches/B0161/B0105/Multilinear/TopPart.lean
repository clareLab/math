module

public import B0105.Multilinear.Bias

@[expose] public section

namespace B0105

open B0057

open Finset Function
open scoped Classical BigOperators

noncomputable section

variable {K : Type*} [Field K] [Fintype K] {ι V : Type*} [Fintype ι] [DecidableEq ι]
  [AddCommGroup V] [Module K V] [Fintype V] {H : Type*} [AddCommGroup H] [Module K H]

omit [Fintype K] [AddCommGroup V] [Fintype V] in
theorem piecewise_eq_piecewise_compl (S : Finset ι) (w x₀ : ι → V) :
    S.piecewise w x₀ = (univ \ S).piecewise x₀ w := by
  funext i
  by_cases hi : i ∈ S
  · rw [piecewise_eq_of_mem _ _ _ hi,
      piecewise_eq_of_notMem _ _ _ (fun h => (mem_sdiff.1 h).2 hi)]
  · rw [piecewise_eq_of_notMem _ _ _ hi,
      piecewise_eq_of_mem _ _ _ (mem_sdiff.2 ⟨mem_univ i, hi⟩)]

omit [Fintype K] [Fintype V] in
theorem sdiff_univ_sdiff (J S : Finset ι) : J \ (univ \ S) = J ∩ S := by
  ext i
  simp only [mem_sdiff, mem_univ, true_and, not_not, mem_inter]

omit [Fintype K] [Fintype V] in
theorem IsMultilinear.comp_piecewise {S J : Finset ι} {g : (ι → V) → H}
    (hg : IsMultilinear K J g) (x₀ : ι → V) :
    IsMultilinear K (J ∩ S) (fun w => g (S.piecewise w x₀)) := by
  have h := hg.piecewise (J := univ \ S) x₀
  simp only [← piecewise_eq_piecewise_compl, sdiff_univ_sdiff] at h
  exact h

omit [Fintype K] [Fintype V] in
theorem IsMultiaffine.comp_piecewise {S J : Finset ι} {g : (ι → V) → H}
    (hg : IsMultiaffine K J g) (x₀ : ι → V) :
    IsMultiaffine K (J ∩ S) (fun w => g (S.piecewise w x₀)) := by
  have h := hg.piecewise (J := univ \ S) x₀
  simp only [← piecewise_eq_piecewise_compl, sdiff_univ_sdiff] at h
  exact h

omit [Fintype K] [Fintype V] in
theorem part_comp_piecewise {S J : Finset ι} {g : (ι → V) → H} (hg : IsMultilinear K J g)
    (hJ : S ⊆ J → J = S) (x₀ x : ι → V) :
    part S (fun w => g (S.piecewise w x₀)) x = part S g x := by
  by_cases hSJ : S ⊆ J
  · have hJS := hJ hSJ
    subst hJS
    have e : (fun w => g (J.piecewise w x₀)) = g := funext fun w =>
      hg.1 _ _ fun i hi => piecewise_eq_of_mem _ _ _ hi
    rw [e]
  · obtain ⟨c, hcS, hcJ⟩ := not_subset.1 hSJ
    rw [part_eq_zero_of_dependsOn (hg.comp_piecewise x₀).1 hcS
        (fun h => hcJ (mem_inter.1 h).1),
      part_eq_zero_of_dependsOn hg.1 hcS hcJ]

omit [Fintype K] [Fintype V] in
theorem part_comp_piecewise_of_support {I S : Finset ι} {A : (ι → V) → H}
    (hA : IsMultiaffine K I A) (hS : ∀ J ⊆ I, S ⊆ J → J ≠ S → ∀ x, part J A x = 0)
    (z x : ι → V) : part S (fun w => A (S.piecewise w z)) x = part S A x := by
  calc part S (fun w => A (S.piecewise w z)) x =
        part S (fun w => ∑ J ∈ I.powerset, part J A (S.piecewise w z)) x := by
        congr 1
        funext w
        exact eq_sum_part hA.1 _
    _ = ∑ J ∈ I.powerset, part S (fun w => part J A (S.piecewise w z)) x := part_sum _ _ _ _
    _ = ∑ J ∈ I.powerset, part S (part J A) x := sum_congr rfl fun J hJ => by
        by_cases h : S ⊆ J → J = S
        · exact part_comp_piecewise (isMultilinear_part hA (mem_powerset.1 hJ)) h z x
        · push Not at h
          have h0 : ∀ y, part J A y = 0 := hS J (mem_powerset.1 hJ) h.1 h.2
          have e1 : (fun w => part J A (S.piecewise w z)) = fun _ => 0 := funext fun w => h0 _
          have e2 : part J A = fun _ => 0 := funext h0
          rw [e1, e2]
    _ = part S (fun w => ∑ J ∈ I.powerset, part J A w) x := (part_sum _ _ _ _).symm
    _ = part S A x := by
        congr 1
        funext w
        exact (eq_sum_part hA.1 w).symm

omit [Fintype K] [Fintype ι] [AddCommGroup V] [Fintype V] in
def swapPiecewise (S : Finset ι) : (ι → V) × (ι → V) ≃ (ι → V) × (ι → V) where
  toFun p := (S.piecewise p.1 p.2, S.piecewise p.2 p.1)
  invFun p := (S.piecewise p.1 p.2, S.piecewise p.2 p.1)
  left_inv p := by
    ext i <;> by_cases hi : i ∈ S <;> simp [piecewise_eq_of_mem, piecewise_eq_of_notMem, hi]
  right_inv p := by
    ext i <;> by_cases hi : i ∈ S <;> simp [piecewise_eq_of_mem, piecewise_eq_of_notMem, hi]

omit [Fintype K] [AddCommGroup V] in
theorem card_mul_eq_sum_card_piecewise (S : Finset ι) (p : (ι → V) → Prop) :
    #{x | p x} * Fintype.card (ι → V) = ∑ z, #{w | p (S.piecewise w z)} := by
  have e1 : #{x | p x} * Fintype.card (ι → V) =
      ∑ q : (ι → V) × (ι → V), (if p q.1 then 1 else 0) := by
    rw [card_filter, sum_mul, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    exact (by rw [sum_const, card_univ, smul_eq_mul, mul_comm] :
      (if p x then 1 else 0) * Fintype.card (ι → V) = ∑ _y : ι → V, if p x then 1 else 0)
  have e2 : ∑ q : (ι → V) × (ι → V), (if p q.1 then 1 else 0) =
      ∑ q : (ι → V) × (ι → V), (if p (S.piecewise q.1 q.2) then 1 else 0) :=
    (Fintype.sum_equiv (swapPiecewise S) _ _ fun q => rfl).symm
  rw [e1, e2, Fintype.sum_prod_type_right]
  exact sum_congr rfl fun z _ => by rw [card_filter]

theorem card_eq_zero_le_card_part_eq_zero [Fintype H] {I S : Finset ι} (hSn : S.Nonempty)
    {A : (ι → V) → H} (hA : IsMultiaffine K I A)
    (hS : ∀ J ⊆ I, S ⊆ J → J ≠ S → ∀ x, part J A x = 0) :
    #{x | A x = 0} ≤ #{x | part S A x = 0} := by
  have hN : 0 < Fintype.card (ι → V) := Fintype.card_pos
  have hslice : ∀ z : ι → V, #{w | A (S.piecewise w z) = 0} ≤ #{w | part S A w = 0} := by
    intro z
    have hz : IsMultiaffine K S (fun w => A (S.piecewise w z)) :=
      (hA.comp_piecewise (S := S) z).mono inter_subset_right
    have h := expect_indicator_le_expect_indicator_part hSn hz
    simp only [part_comp_piecewise_of_support hA hS z] at h
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, sum_boole, sum_boole,
      div_le_div_iff_of_pos_right (by exact_mod_cast hN)] at h
    exact_mod_cast h
  have h := card_mul_eq_sum_card_piecewise S fun x => A x = 0
  have h2 := card_mul_eq_sum_card_piecewise S fun x => part S A x = 0
  have h3 : ∑ z : ι → V, #{w | part S A (S.piecewise w z) = 0} =
      ∑ _z : ι → V, #{w | part S A w = 0} := sum_congr rfl fun z _ => by
    congr 1
    ext w
    simp only [mem_filter, mem_univ, true_and]
    rw [(dependsOn_part S A) _ w fun i hi => piecewise_eq_of_mem _ _ _ hi]
  have h4 : #{x | A x = 0} * Fintype.card (ι → V) ≤
      #{x | part S A x = 0} * Fintype.card (ι → V) := by
    rw [h, h2, h3]
    exact sum_le_sum fun z _ => hslice z
  exact Nat.le_of_mul_le_mul_right h4 hN

end

end B0105
