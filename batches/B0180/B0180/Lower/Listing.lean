module

public import Mathlib.Algebra.Group.Action.Defs
public import B0180.Statements.Main
public import B0180.Lower.Count
public import B0180.Lower.AbelianPerm
public import B0180.Lower.Agreement
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Nat.Cast.Order.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

open B0041 B0041.Statements

namespace B0180

open Finset B0180.Statements Equiv

noncomputable def permEquivFin (q : ℕ) : Perm (Fin q) ≃ Fin q.factorial :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_perm, Fintype.card_fin])

noncomputable def listingTuple (d q : ℕ) : Fin d → Perm (Fin q) := fun i =>
  (permEquivFin q).symm ⟨i.1 % q.factorial, Nat.mod_lt _ (Nat.factorial_pos q)⟩

theorem card_fiber_listingTuple (d q : ℕ) (π : Perm (Fin q)) :
    d / q.factorial ≤ #{i : Fin d | listingTuple d q i = π} := by
  have hMpos : 0 < q.factorial := Nat.factorial_pos q
  have ha : (permEquivFin q π).1 < q.factorial := (permEquivFin q π).2
  have key : ∀ i : Fin d, i.1 % q.factorial = (permEquivFin q π).1 →
      listingTuple d q i = π := by
    intro i hi
    unfold listingTuple
    rw [← (permEquivFin q).symm_apply_apply π]
    congr 1
    exact Fin.ext hi
  have hinj : Function.Injective (fun j : ℕ => (permEquivFin q π).1 + q.factorial * j) := by
    intro j k h
    have h' : q.factorial * j = q.factorial * k := by simpa using h
    exact Nat.eq_of_mul_eq_mul_left hMpos h'
  calc d / q.factorial
      = #((range (d / q.factorial)).image
          (fun j : ℕ => (permEquivFin q π).1 + q.factorial * j)) := by
        rw [card_image_of_injective _ hinj, card_range]
    _ ≤ #(({i : Fin d | listingTuple d q i = π} : Finset (Fin d)).map Fin.valEmbedding) := by
        apply card_le_card
        intro k hk
        simp only [mem_image, mem_range] at hk
        obtain ⟨j, hj, rfl⟩ := hk
        have h1 : q.factorial * (j + 1) ≤ d :=
          le_trans (Nat.mul_le_mul_left _ hj) (Nat.mul_div_le d q.factorial)
        have h2 : q.factorial * (j + 1) = q.factorial * j + q.factorial := by ring
        have hlt : (permEquivFin q π).1 + q.factorial * j < d := by omega
        simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply]
        refine ⟨⟨_, hlt⟩, key _ ?_, rfl⟩
        change ((permEquivFin q π).1 + q.factorial * j) % q.factorial = _
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
    _ = #{i : Fin d | listingTuple d q i = π} := card_map _

theorem lower_bound_listing (d q u C : ℕ) (huq : u ≤ q) (hqd : q.factorial ≤ d)
    (hqu : 2 ^ q ≤ u.factorial) (hC : ValidConstant d C) :
    (((d : ℝ) - q.factorial) * (1 - 2 ^ q / u.factorial) * (1 - u / q)) ^ d ≤
      C * d.choose 2 ∧
    ((q.factorial : ℝ) * (d / q.factorial : ℕ) * (1 - 2 ^ q / u.factorial) *
      ((q : ℝ) - u + 1)) ^ d ≤ C * q ^ d * d.choose 2 := by
  classical
  have hd : d ≠ 0 := by have := Nat.factorial_pos q; omega
  rcases Nat.eq_zero_or_pos q with hq0 | hqpos
  · subst hq0
    have hu0 : u = 0 := by omega
    subst hu0
    rw [show (1 : ℝ) - 2 ^ 0 / ((Nat.factorial 0 : ℕ) : ℝ) = 0 by simp, mul_zero, zero_mul,
      zero_pow hd]
    simp [hd]
    positivity
  set M := q.factorial with hM
  set s := listingTuple d q with hs
  obtain ⟨t, ht, hE⟩ := hC q s
  set A := Subgroup.closure (Set.range t) with hAdef
  have hpair : (Set.range t).Pairwise Commute := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    exact ht i j
  have hAc : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := fun a ha b hb =>
    mul_comm_of_mem_closure hpair ha hb
  have hA : Nat.card A ≤ 2 ^ q := by
    simpa using card_le_two_pow_of_commute A hAc
  set AF : Finset (Perm (Fin q)) := univ.filter (· ∈ A) with hAF_def
  have hAF : #AF ≤ 2 ^ q := by
    have : #AF = Nat.card A := by
      rw [← Nat.card_eq_finsetCard]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by simp [AF])
    omega
  set F : Finset (Perm (Fin q)) :=
    univ.filter (fun π => ∀ a ∈ AF, #{x | π x = a x} < u) with hF_def
  set NF : Finset (Perm (Fin q)) :=
    univ.filter (fun π => ¬∀ a ∈ AF, #{x | π x = a x} < u) with hNF_def
  have hFNF : #F + #NF = M := by
    rw [hF_def, hNF_def, card_filter_add_card_filter_not, card_univ, Fintype.card_perm,
      Fintype.card_fin]
  have hNF : #NF * u.factorial ≤ 2 ^ q * M := by
    have hsub : NF ⊆ AF.biUnion (fun a => univ.filter (fun π => u ≤ #{x | π x = a x})) := by
      intro π hπ
      simp only [hNF_def, mem_filter, mem_univ, true_and, not_forall, not_lt] at hπ
      obtain ⟨a, ha, hle⟩ := hπ
      simp only [mem_biUnion, mem_filter, mem_univ, true_and]
      exact ⟨a, ha, hle⟩
    calc #NF * u.factorial
        ≤ (∑ a ∈ AF, #(univ.filter (fun π : Perm (Fin q) => u ≤ #{x | π x = a x}))) *
            u.factorial := Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)
      _ = ∑ a ∈ AF, #(univ.filter (fun π : Perm (Fin q) => u ≤ #{x | π x = a x})) *
            u.factorial := sum_mul _ _ _
      _ ≤ ∑ a ∈ AF, M := by
          apply sum_le_sum
          intro a _
          have := card_agree_mul_factorial_le a u
          rwa [Fintype.card_fin] at this
      _ = #AF * M := by rw [sum_const, smul_eq_mul]
      _ ≤ 2 ^ q * M := Nat.mul_le_mul_right _ hAF
  set I : Finset (Fin d) := univ.filter (fun i => s i ∈ F) with hI_def
  have hfib : #F * (d / M) ≤ #I := by
    rw [card_eq_sum_card_fiberwise (f := s) (t := F) (fun i hi => by simpa [hI_def] using hi)]
    rw [← smul_eq_mul]
    apply card_nsmul_le_sum
    intro π hπ
    refine le_trans (card_fiber_listingTuple d q π) (card_le_card ?_)
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    refine ⟨?_, hi⟩
    simp only [hI_def, mem_filter, mem_univ, true_and]
    have hsi : s i = π := hi
    rw [hsi]
    exact hπ
  have hfar : ∀ i ∈ I, q - u + 1 ≤ #{x | s i x ≠ t i x} := by
    intro i hi
    simp only [hI_def, hF_def, mem_filter, mem_univ, true_and] at hi
    have htA : t i ∈ AF := by
      simp only [hAF_def, mem_filter, mem_univ, true_and]
      exact Subgroup.subset_closure ⟨i, rfl⟩
    have h1 := hi (t i) htA
    have h2 : #{x | s i x = t i x} + #{x | s i x ≠ t i x} = q := by
      have h3 := card_filter_add_card_filter_not (s := (univ : Finset (Fin q)))
        (fun x => s i x = t i x)
      simpa [card_univ, Fintype.card_fin] using h3
    omega
  have hEge : #I * (q - u + 1) ≤ changeCount s t := by
    rw [changeCount_eq_sum_filter]
    calc #I * (q - u + 1) = ∑ i ∈ I, (q - u + 1) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ i ∈ I, #{x | s i x ≠ t i x} := sum_le_sum hfar
      _ ≤ ∑ i, #{x | s i x ≠ t i x} := sum_le_sum_of_subset (subset_univ _)
  have hdiv : M * (d / M) + d % M = d := Nat.div_add_mod d M
  have hmod : d % M < M := Nat.mod_lt _ (Nat.factorial_pos q)
  have hD : defectCount s ≤ q * d.choose 2 := by
    have := defectCount_le s
    rwa [Fintype.card_fin] at this
  have hEd : changeCount s t ^ d ≤ C * q ^ d * d.choose 2 := by
    calc changeCount s t ^ d ≤ C * q ^ (d - 1) * defectCount s := hE
      _ ≤ C * q ^ (d - 1) * (q * d.choose 2) := Nat.mul_le_mul_left _ hD
      _ = C * q ^ d * d.choose 2 := by
          rw [← pow_sub_one_mul hd]
          ring
  have hufac : (0 : ℝ) < u.factorial := by exact_mod_cast Nat.factorial_pos u
  have hqR : (0 : ℝ) < q := by exact_mod_cast hqpos
  set a : ℝ := 1 - 2 ^ q / u.factorial with ha_def
  have ha0 : 0 ≤ a := by
    rw [ha_def, sub_nonneg, div_le_one hufac]
    exact_mod_cast hqu
  have hqu' : (0 : ℝ) ≤ (q : ℝ) - u := by
    rw [sub_nonneg]
    exact_mod_cast huq
  have hFR : (M : ℝ) * a ≤ #F := by
    have h1 : (#NF : ℝ) * u.factorial ≤ 2 ^ q * M := by exact_mod_cast hNF
    have h2 : (#F : ℝ) + #NF = M := by exact_mod_cast hFNF
    have h3 : (#NF : ℝ) ≤ 2 ^ q * M / u.factorial := by
      rw [le_div_iff₀ hufac]
      exact h1
    rw [ha_def, mul_sub, mul_one, mul_div_assoc', mul_comm (M : ℝ) (2 ^ q)]
    linarith
  have hkR : (d : ℝ) - M ≤ (d / M : ℕ) * (M : ℝ) := by
    have h1 : ((M * (d / M) + d % M : ℕ) : ℝ) = d := by exact_mod_cast hdiv
    have h2 : ((d % M : ℕ) : ℝ) < M := by exact_mod_cast hmod
    push_cast at h1
    nlinarith
  have hIR : (#F : ℝ) * (d / M : ℕ) ≤ #I := by exact_mod_cast hfib
  have hER : (#I : ℝ) * ((q : ℝ) - u) ≤ changeCount s t := by
    have h1 : ((#I * (q - u + 1) : ℕ) : ℝ) ≤ changeCount s t := by exact_mod_cast hEge
    have h2 : ((q - u + 1 : ℕ) : ℝ) = (q : ℝ) - u + 1 := by
      rw [Nat.cast_add, Nat.cast_sub huq, Nat.cast_one]
    rw [Nat.cast_mul, h2] at h1
    have h3 : (0 : ℝ) ≤ #I := Nat.cast_nonneg _
    nlinarith
  have hM0 : (0 : ℝ) ≤ (d : ℝ) - M := by
    rw [sub_nonneg]
    exact_mod_cast hqd
  have hk0 : (0 : ℝ) ≤ (d / M : ℕ) := Nat.cast_nonneg _
  have hXi : ((d : ℝ) - M) * a * ((q : ℝ) - u) ≤ changeCount s t := by
    calc ((d : ℝ) - M) * a * ((q : ℝ) - u)
        ≤ ((d / M : ℕ) * (M : ℝ)) * a * ((q : ℝ) - u) := by
          apply mul_le_mul_of_nonneg_right _ hqu'
          exact mul_le_mul_of_nonneg_right hkR ha0
      _ = ((M : ℝ) * a) * (d / M : ℕ) * ((q : ℝ) - u) := by ring
      _ ≤ (#F : ℝ) * (d / M : ℕ) * ((q : ℝ) - u) := by
          apply mul_le_mul_of_nonneg_right _ hqu'
          exact mul_le_mul_of_nonneg_right hFR hk0
      _ ≤ (#I : ℝ) * ((q : ℝ) - u) := mul_le_mul_of_nonneg_right hIR hqu'
      _ ≤ changeCount s t := hER
  have hXi0 : 0 ≤ ((d : ℝ) - M) * a * ((q : ℝ) - u) :=
    mul_nonneg (mul_nonneg hM0 ha0) hqu'
  have hpow : (((d : ℝ) - M) * a * ((q : ℝ) - u)) ^ d ≤ C * q ^ d * d.choose 2 := by
    calc (((d : ℝ) - M) * a * ((q : ℝ) - u)) ^ d ≤ (changeCount s t : ℝ) ^ d :=
          pow_le_pow_left₀ hXi0 hXi d
      _ ≤ C * q ^ d * d.choose 2 := by exact_mod_cast hEd
  have hbase : ((d : ℝ) - M) * a * (1 - u / q) = ((d : ℝ) - M) * a * ((q : ℝ) - u) / q := by
    field_simp
  have hcount : (M : ℝ) * (d / M : ℕ) * a ≤ #I := by
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right hFR hk0).trans hIR
  have hdist : (#I : ℝ) * ((q : ℝ) - u + 1) ≤ changeCount s t := by
    have hh : ((#I * (q - u + 1) : ℕ) : ℝ) ≤ changeCount s t := by exact_mod_cast hEge
    rwa [Nat.cast_mul, Nat.cast_add, Nat.cast_sub huq, Nat.cast_one] at hh
  have hdiff : 0 ≤ (q : ℝ) - u + 1 := by linarith
  have hfull := (mul_le_mul_of_nonneg_right hcount hdiff).trans hdist
  refine ⟨?_, (pow_le_pow_left₀ (by positivity) hfull d).trans (by exact_mod_cast hEd)⟩
  rw [hbase, div_pow, div_le_iff₀ (pow_pos hqR d)]
  calc (((d : ℝ) - M) * a * ((q : ℝ) - u)) ^ d ≤ C * q ^ d * d.choose 2 := hpow
    _ = C * d.choose 2 * q ^ d := by ring

end B0180
