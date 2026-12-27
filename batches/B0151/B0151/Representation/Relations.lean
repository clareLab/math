module

public import B0151.Representation.Model

@[expose] public section

namespace B0151

namespace RepresentationSpace

variable {K : ℕ} {J : Submodule (ZMod 2) (RepresentationSpace K)} {hJ : IsInvariant J} {N : ℕ}

theorem letterFlag_zero (n : Fin K) : letterFlag 0 n = n.succ := rfl

theorem letterFlag_one (n : Fin K) : letterFlag 1 n = n.succ := rfl

theorem letterFlag_two (n : Fin K) : letterFlag 2 n = 0 := rfl

theorem letterFlag_three (n : Fin K) : letterFlag 3 n = 0 := rfl

theorem letterPerm_zero_mk (n : Fin K) (z : RepresentationSpace K) :
    letterPerm hJ 0 n (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (coordinateMap n tableG n.succ z) := rfl

theorem letterPerm_zero_inv_mk (n : Fin K) (z : RepresentationSpace K) :
    (letterPerm hJ 0 n)⁻¹ (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (coordinateMap n tableGInverse n.succ z) := rfl

theorem letterPerm_one_inv_mk (n : Fin K) (z : RepresentationSpace K) :
    (letterPerm hJ 1 n)⁻¹ (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (coordinateMap n tableBInverse n.succ z) := rfl

theorem flagPerm_mk (f : Fin (K + 1)) (z : RepresentationSpace K) :
    flagPerm hJ f (Submodule.Quotient.mk z) = Submodule.Quotient.mk (flagMap f z) := rfl

theorem moduleRelations :
    ModuleRelations (stateTranslation J N) (letter hJ 0) (letter hJ 1) (letter hJ 2) (letter hJ 3)
      (flagLetter hJ) where
  letters_comm u hu v hv := by
    have key : ∀ u ∈ Set.range (letter hJ 0) ∪ Set.range (letter hJ 1) ∪
        Set.range (letter hJ 2) ∪ Set.range (letter hJ 3), ∃ t n, u = letter hJ t n := by
      rintro u (((⟨n, rfl⟩ | ⟨n, rfl⟩) | ⟨n, rfl⟩) | ⟨n, rfl⟩)
      exacts [⟨0, n, rfl⟩, ⟨1, n, rfl⟩, ⟨2, n, rfl⟩, ⟨3, n, rfl⟩]
    obtain ⟨t, n, rfl⟩ := key u hu
    obtain ⟨t', m, rfl⟩ := key v hv
    exact commute_letter t t' n m
  comm_A_A f f' := commute_flagLetter f f'
  comm_A_a n m h := commute_flagLetter_letter (by
    rw [letterFlag_zero]; exact fun e => h (Fin.succ_injective _ e).symm)
  comm_A_b n m h := commute_flagLetter_letter (by
    rw [letterFlag_one]; exact fun e => h (Fin.succ_injective _ e).symm)
  comm_A_c n m := commute_flagLetter_letter (by rw [letterFlag_two]; exact Fin.succ_ne_zero n)
  comm_A_d n m := commute_flagLetter_letter (by rw [letterFlag_three]; exact Fin.succ_ne_zero n)
  comm_A_zero_a m := commute_flagLetter_letter (by
    rw [letterFlag_zero]; exact (Fin.succ_ne_zero m).symm)
  comm_A_zero_b m := commute_flagLetter_letter (by
    rw [letterFlag_one]; exact (Fin.succ_ne_zero m).symm)
  comm_x_a i β n h := commute_of_conjugate_eq (by
    rw [stateTranslation, conjugate_letter,
      letterPerm_stateVector_of_mem (by rw [letterFlag_zero]; exact h)])
  comm_x_b i β n h := commute_of_conjugate_eq (by
    rw [stateTranslation, conjugate_letter,
      letterPerm_stateVector_of_mem (by rw [letterFlag_one]; exact h)])
  comm_x_A i β f h := commute_of_conjugate_eq (by
    rw [stateTranslation, conjugate_flagLetter, flagPerm_stateVector_of_mem h])
  comm_x_c i β n h := commute_of_conjugate_eq (by
    rw [stateTranslation, conjugate_letter,
      letterPerm_stateVector_of_mem (by rw [letterFlag_two]; exact h)])
  comm_x_d i β n h := commute_of_conjugate_eq (by
    rw [stateTranslation, conjugate_letter,
      letterPerm_stateVector_of_mem (by rw [letterFlag_three]; exact h)])
  conj_b i β n h := by
    rw [stateTranslation, conjugate_letter, conjugate_letter, translation_inv, translation_mul,
      letterPerm_one_stateVector h]
  conj_A i β f h := by
    rw [stateTranslation, stateTranslation, conjugate_flagLetter, translation_mul,
      flagPerm_stateVector h]
  conj_d i β n h := by
    rw [stateTranslation, conjugate_letter, conjugate_letter, translation_inv, translation_mul,
      letterPerm_three_stateVector h]
  conj_c i β n h0 h := by
    rw [stateTranslation, conjugate_letter, conjugate_letter, letterPerm_two_stateVector h0 h]
  comm_box i β i' β' _ _ ε _ := by
    have hmem : zpowProd (letter hJ 2) ε ∈ additivePermSubgroup _ :=
      list_prod_mem fun g hg => by
        obtain ⟨n, -, rfl⟩ := List.mem_map.mp hg
        exact zpow_mem (letter_mem 2 n) _
    rw [stateTranslation, conjugate_translation hmem]
    exact commute_translation _ _
  comm_layers i β i' β' _ _ := commute_translation _ _

theorem starOp_translation (n : Fin K) (v : RepresentationSpace K ⧸ J) :
    starOp (letter hJ 0) (letter hJ 1) n (translation v) =
      translation (-v + (letterPerm hJ 0 n v + (-(letterPerm hJ 0 n)⁻¹ v +
        (letterPerm hJ 1 n)⁻¹ v))) := by
  simp only [starOp, conjugateWord, starWord, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, Bool.false_eq_true, ↓reduceIte, conjugate_one,
    conjugate_letter, conjugate_letter_inv, translation_inv, translation_mul, mul_one]

theorem flagOp_translation (n : Fin K) (v : RepresentationSpace K ⧸ J) :
    flagOp (flagLetter hJ) n (translation v) = translation (-v + flagPerm hJ n.succ v) := by
  simp only [flagOp, conjugateWord, flagWord, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, Bool.false_eq_true, ↓reduceIte, conjugate_one,
    conjugate_flagLetter, translation_inv, translation_mul, mul_one]

theorem starOp_single (n : Fin K) (i : ℕ) (δ : Fin K → ℕ) {β : Finset (Fin (K + 1))}
    (h : n.succ ∉ β) :
    starOp (letter hJ 0) (letter hJ 1) n
        (translation (Submodule.Quotient.mk (Finsupp.single (0, i, δ, β) 1))) =
      translation (Submodule.Quotient.mk
        (Finsupp.single (0, i, Function.update δ n (δ n + 1), β) 1)) := by
  rw [starOp_translation, letterPerm_zero_mk, letterPerm_zero_inv_mk, letterPerm_one_inv_mk,
    ← Submodule.Quotient.mk_neg, ← Submodule.Quotient.mk_neg, ← Submodule.Quotient.mk_add,
    ← Submodule.Quotient.mk_add, ← Submodule.Quotient.mk_add,
    star_single (x := (0, i, δ, β)) rfl h]
  have hk : Function.update (0 : Fin K → Fin 3) n 0 = 0 := Function.update_eq_self_iff.mpr rfl
  simp only [shiftAt, hk]

theorem flagOp_single (n : Fin K) (i : ℕ) (δ : Fin K → ℕ) {β : Finset (Fin (K + 1))}
    (h : n.succ ∉ β) :
    flagOp (flagLetter hJ) n
        (translation (Submodule.Quotient.mk (Finsupp.single (0, i, δ, β) 1))) =
      translation (Submodule.Quotient.mk (Finsupp.single (0, i, δ, insert n.succ β) 1)) := by
  rw [flagOp_translation, flagPerm_mk, ← Submodule.Quotient.mk_neg, ← Submodule.Quotient.mk_add,
    flag_single (x := (0, i, δ, β)) h]
  rfl

theorem composeList_starOp_single (l : List (Fin K)) (i : ℕ) (δ : Fin K → ℕ)
    {β : Finset (Fin (K + 1))} (h : ∀ n ∈ l, n.succ ∉ β) :
    composeList (starOp (letter hJ 0) (letter hJ 1)) l
        (translation (Submodule.Quotient.mk (Finsupp.single (0, i, δ, β) 1))) =
      translation (Submodule.Quotient.mk
        (Finsupp.single (0, i, fun m => δ m + l.count m, β) 1)) := by
  induction l with
  | nil => simp only [composeList_nil, List.count_nil, add_zero]
  | cons n l ih =>
    rw [composeList_cons, ih fun m hm => h m (List.mem_cons_of_mem n hm),
      starOp_single n i _ (h n List.mem_cons_self)]
    have e : Function.update (fun m => δ m + l.count m) n (δ n + l.count n + 1) =
        fun m => δ m + (n :: l).count m := by
      funext m
      by_cases hm : m = n
      · subst hm
        simp only [Function.update_self, List.count_cons, beq_self_eq_true, ite_true]
        omega
      · have hm' : (n == m) = false := beq_eq_false_iff_ne.mpr (Ne.symm hm)
        simp only [Function.update_of_ne hm, List.count_cons, hm', Bool.false_eq_true,
          ite_false, add_zero]
    rw [e]

theorem composeList_flagOp_single (l : List (Fin K)) (hl : l.Nodup) (i : ℕ) (δ : Fin K → ℕ)
    {β : Finset (Fin (K + 1))} (h : ∀ n ∈ l, n.succ ∉ β) :
    composeList (flagOp (flagLetter hJ)) l
        (translation (Submodule.Quotient.mk (Finsupp.single (0, i, δ, β) 1))) =
      translation (Submodule.Quotient.mk
        (Finsupp.single (0, i, δ, β ∪ (l.map Fin.succ).toFinset) 1)) := by
  induction l with
  | nil => simp only [composeList_nil, List.map_nil, List.toFinset_nil, Finset.union_empty]
  | cons n l ih =>
    rw [List.nodup_cons] at hl
    rw [composeList_cons, ih hl.2 fun m hm => h m (List.mem_cons_of_mem n hm)]
    have hn : n.succ ∉ β ∪ (l.map Fin.succ).toFinset := by
      simp only [Finset.mem_union, List.mem_toFinset, List.mem_map, not_or, not_exists, not_and]
      exact ⟨h n List.mem_cons_self, fun m hm e => hl.1 (Fin.succ_injective _ e ▸ hm)⟩
    rw [flagOp_single n i δ hn]
    have e : insert n.succ (β ∪ (l.map Fin.succ).toFinset) =
        β ∪ ((n :: l).map Fin.succ).toFinset := by
      ext f
      simp only [Finset.mem_insert, Finset.mem_union, List.mem_toFinset, List.mem_map,
        List.mem_cons]
      constructor
      · rintro (rfl | h | ⟨m, hm, rfl⟩)
        · exact Or.inr ⟨n, Or.inl rfl, rfl⟩
        · exact Or.inl h
        · exact Or.inr ⟨m, Or.inr hm, rfl⟩
      · rintro (h | ⟨m, rfl | hm, rfl⟩)
        · exact Or.inr (Or.inl h)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨m, hm, rfl⟩)
    rw [e]

theorem configElement_eq {i : ℕ} (hi : i ≤ N) (ε : Fin K → ℕ) :
    configElement (stateTranslation J N) (letter hJ 0) (letter hJ 1) (flagLetter hJ) (i, ε) =
      translation (Submodule.Quotient.mk (Finsupp.single (0, i, ε, Finset.univ) 1)) := by
  have h0 : ∀ n : Fin K, n.succ ∉ ({0} : Finset (Fin (K + 1))) := fun n => by
    simp only [Finset.mem_singleton]
    exact Fin.succ_ne_zero n
  have e1 : (fun m => (0 : Fin K → ℕ) m + (exponentList ε).count m) = ε :=
    funext fun m => by simp only [Pi.zero_apply, zero_add, count_exponentList]
  have e2 : ({0} : Finset (Fin (K + 1))) ∪ ((List.finRange K).map Fin.succ).toFinset =
      Finset.univ := by
    ext f
    simp only [Finset.mem_union, Finset.mem_singleton, List.mem_toFinset, List.mem_map,
      List.mem_finRange, true_and, Finset.mem_univ, iff_true]
    rcases Fin.eq_zero_or_eq_succ f with h | ⟨j, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨j, h.symm⟩
  rw [configElement]
  dsimp only
  rw [stateTranslation, stateVector, ite_eq_left hi,
    composeList_starOp_single _ i 0 fun n _ => h0 n,
    composeList_flagOp_single _ (List.nodup_finRange K) i _ fun n _ => h0 n, e1, e2]

theorem machineRelations {M : List (CounterCommand K)} (hJM : machineSubmodule M ≤ J)
    (hv : IsValidMachine M) (hN : ∀ θ ∈ M, θ.source ≤ N ∧ θ.target ≤ N) :
    MachineRelations (stateTranslation J N) (letter hJ 0) (letter hJ 1) M := by
  refine ⟨fun θ hθ => ?_, ?_⟩
  · have hS : ∀ S : Finset (Fin K), Disjoint θ.zeroTest S →
        ∀ n ∈ sortedList S, n.succ ∉ flagSet θ.zeroTest := fun S hS n hn h =>
      Finset.disjoint_left.mp hS (succ_mem_flagSet.mp h) (mem_sortedList.mp hn)
    rw [stateTranslation, stateTranslation, stateVector, stateVector, ite_eq_left (hN θ hθ).1,
      ite_eq_left (hN θ hθ).2, composeList_starOp_single _ _ _ (hS _ (hv θ hθ).1),
      composeList_starOp_single _ _ _ (hS _ (hv θ hθ).2)]
    congr 1
    refine (Submodule.Quotient.eq J).mpr (hJM (Submodule.subset_span (Or.inl
      ⟨θ, hθ, 0, 0, flagSet θ.zeroTest, fun _ _ => rfl, Finset.Subset.refl _, ?_⟩)))
    simp only [count_sortedList]
  · rw [stateTranslation, stateVector, ite_eq_left (Nat.zero_le N),
      (Submodule.Quotient.mk_eq_zero J).mpr (hJM (Submodule.subset_span
        (Or.inr ⟨0, 0, {0}, Finset.mem_singleton_self 0, rfl⟩))), translation_zero]

open Classical in
noncomputable def acceptanceFunctional (M : List (CounterCommand K)) (c : CounterConfig K) :
    RepresentationSpace K →ₗ[ZMod 2] ZMod 2 :=
  Finsupp.linearCombination (ZMod 2) fun u =>
    if u.1 = 0 ∧ u.2.2.2 = Finset.univ ∧ Relation.EqvGen (CounterStep M) (u.2.1, u.2.2.1) c
    then 1 else 0

theorem machineSubmodule_le_ker {M : List (CounterCommand K)} (hv : IsValidMachine M)
    {c : CounterConfig K} (hc : ¬ IsAccepted M c) :
    machineSubmodule M ≤ LinearMap.ker (acceptanceFunctional M c) := by
  refine Submodule.span_le.mpr ?_
  rintro v (⟨θ, hθ, κ, δ, β, hδ, hβ, rfl⟩ | ⟨κ, δ, β, h0, rfl⟩)
  · have hstep : CounterStep M (θ.source, fun n => δ n + if n ∈ θ.decrement then 1 else 0)
        (θ.target, fun n => δ n + if n ∈ θ.increment then 1 else 0) := by
      refine ⟨θ, hθ, ⟨rfl, fun n hn => ?_, fun n hn => ?_⟩, Prod.ext rfl (funext fun n => ?_)⟩
      · simp only [hδ n hn, Finset.disjoint_left.mp (hv θ hθ).1 hn, ite_false, add_zero]
      · simp only [hn, ite_true]
        omega
      · simp only [CounterCommand.apply]
        split_ifs <;> omega
    have hiff : Relation.EqvGen (CounterStep M)
        (θ.source, fun n => δ n + if n ∈ θ.decrement then 1 else 0) c ↔
        Relation.EqvGen (CounterStep M)
          (θ.target, fun n => δ n + if n ∈ θ.increment then 1 else 0) c :=
      ⟨fun h => Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hstep)) h,
        fun h => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hstep) h⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, acceptanceFunctional,
      Finsupp.linearCombination_single, one_smul]
    rw [sub_eq_zero]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd ⟨h1.1, h1.2.1, hiff.mp h1.2.2⟩ h2
    · exact absurd ⟨h2.1, h2.2.1, hiff.mpr h2.2.2⟩ h1
    · rfl
  · simp only [SetLike.mem_coe, LinearMap.mem_ker, acceptanceFunctional,
      Finsupp.linearCombination_single, one_smul]
    rw [ite_eq_right]
    rintro ⟨-, -, h⟩
    exact hc ⟨δ, Relation.EqvGen.symm _ _ h⟩

theorem mk_single_ne_zero {M : List (CounterCommand K)} {i : ℕ} {ε : Fin K → ℕ}
    (hJM : J ≤ LinearMap.ker (acceptanceFunctional M (i, ε))) :
    (Submodule.Quotient.mk (Finsupp.single (0, i, ε, Finset.univ) 1) :
      RepresentationSpace K ⧸ J) ≠ 0 := by
  intro h
  have h1 := hJM ((Submodule.Quotient.mk_eq_zero J).mp h)
  have h2 : acceptanceFunctional M (i, ε) (Finsupp.single (0, i, ε, Finset.univ) 1) = 1 := by
    rw [acceptanceFunctional, Finsupp.linearCombination_single, one_smul]
    exact ite_eq_left ⟨rfl, rfl, Relation.EqvGen.refl _⟩
  rw [LinearMap.mem_ker, h2] at h1
  exact absurd h1 (by decide)

end RepresentationSpace

end B0151
