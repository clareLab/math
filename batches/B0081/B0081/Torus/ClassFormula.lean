module

public import B0081.Torus.Shapiro
public import B0081.Torus.Isomorphism

@[expose] public noncomputable section

namespace B0081

universe u

open MvPolynomial Finset IntermediateField MulAction

open scoped Classical Pointwise

variable {k D : Type u} [Field k] [Field D] [Algebra k D] {S : Type u}
  [MulAction (D ≃ₐ[k] D) S] [Fintype S] {L : Subgroup (D ≃ₐ[k] D)} {W : Finset S}

section Telescoping

theorem esymmInvariant_eq_zero (hW : IsStable L W) {m : ℕ} (hm : Wᶜ.card < m) :
    esymmInvariant hW m = 0 :=
  Subtype.ext (esymmOn_eq_zero hm)

theorem esymmInvariant_zero (hW : IsStable L W) : esymmInvariant hW 0 = 1 :=
  Subtype.ext (esymmOn_zero _)

theorem strataInvariantIdeal_zero (hW : IsStable L W) : strataInvariantIdeal hW 0 = ⊥ := by
  rw [strataInvariantIdeal, Ideal.span_eq_bot]
  rintro _ ⟨m, hm, rfl⟩
  exact esymmInvariant_eq_zero hW (by simpa using hm)

theorem strataInvariantIdeal_succ (hW : IsStable L W) {j : ℕ} (hj : j ≤ Wᶜ.card) :
    strataInvariantIdeal hW (j + 1) =
      strataInvariantIdeal hW j ⊔ Ideal.span {esymmInvariant hW (Wᶜ.card - j)} := by
  rw [strataInvariantIdeal, strataInvariantIdeal, ← Ideal.span_union, ← Set.image_singleton,
    ← Set.image_union]
  congr 2
  ext m
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
  omega

theorem strataInvariantIdeal_eq_top (hW : IsStable L W) :
    strataInvariantIdeal hW (Wᶜ.card + 1) = ⊤ := by
  rw [Ideal.eq_top_iff_one, ← esymmInvariant_zero hW]
  exact Ideal.subset_span ⟨0, by simp, rfl⟩

variable [FiniteDimensional k D]

theorem specClass_quotient_strataInvariantIdeal (hW : IsStable L W) {j : ℕ} (hj : j ≤ Wᶜ.card) :
    letI := finiteType_polynomialInvariants hW
    specClass k (polynomialInvariants L W ⧸ strataInvariantIdeal hW j) =
      specClass k (polynomialInvariants L W ⧸ strataInvariantIdeal hW (j + 1)) +
        specClass k (stratumRing L W hW j) := by
  let := finiteType_polynomialInvariants hW
  rw [specClass_quotient_eq_add (strataInvariantIdeal hW j) (esymmInvariant hW (Wᶜ.card - j))]
  congr 1
  exact specClass_congr (Ideal.quotientEquivAlgOfEq k (strataInvariantIdeal_succ hW hj).symm)

theorem specClass_quotient_eq_sum (hW : IsStable L W) :
    ∀ i ≤ Wᶜ.card + 1,
      letI := finiteType_polynomialInvariants hW
      specClass k (polynomialInvariants L W ⧸ strataInvariantIdeal hW 0) =
        ∑ j ∈ range i, specClass k (stratumRing L W hW j) +
          specClass k (polynomialInvariants L W ⧸ strataInvariantIdeal hW i) := by
  let := finiteType_polynomialInvariants hW
  intro i
  induction i with
  | zero => intro _; rw [range_zero, sum_empty, zero_add]
  | succ i ih =>
    intro hi
    rw [ih (by omega), specClass_quotient_strataInvariantIdeal hW (by omega), sum_range_succ]
    ring

theorem specClass_polynomialInvariants_eq_sum (hW : IsStable L W) :
    letI := finiteType_polynomialInvariants hW
    specClass k (polynomialInvariants L W) =
      ∑ j ∈ range (Wᶜ.card + 1), specClass k (stratumRing L W hW j) := by
  let := finiteType_polynomialInvariants hW
  have h0 : strataInvariantIdeal hW 0 ≤ nilradical (polynomialInvariants L W) := by
    rw [strataInvariantIdeal_zero]
    exact bot_le
  have htop : Subsingleton (polynomialInvariants L W ⧸ strataInvariantIdeal hW
      (Wᶜ.card + 1)) := by
    rw [Ideal.Quotient.subsingleton_iff]
    exact strataInvariantIdeal_eq_top hW
  rw [← specClass_quotient_of_le_nilradical _ h0, specClass_quotient_eq_sum hW _ le_rfl,
    specClass_eq_zero, add_zero]

end Telescoping

section ClassFormula

omit [Fintype S] in
theorem isStable_top_empty : IsStable (⊤ : Subgroup (D ≃ₐ[k] D)) (∅ : Finset S) := by
  intro _ _ s hs
  exact absurd hs (notMem_empty s)

theorem strataReps_zero (hW : IsStable L W) : strataReps L W 0 = {W} := by
  have hs : strata W 0 = {W} := by
    ext A
    rw [mem_strata, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      exact (eq_of_subset_of_card_le h1 (by omega)).symm
    · rintro rfl
      exact ⟨subset_refl _, rfl⟩
  rw [strataReps, hs, image_singleton, orbitRep_eq_self_of_isStable hW]

theorem orbitReps_eq_biUnion :
    orbitReps L W = (range Wᶜ.card).biUnion fun j ↦ strataReps L W (j + 1) := by
  ext r
  simp only [orbitReps, strataReps, mem_biUnion, mem_range, mem_image]
  constructor
  · rintro ⟨A, hA, rfl⟩
    simp only [strictSupersets, mem_filter, mem_univ, true_and] at hA
    have h1 := card_lt_card hA
    have h2 := card_le_univ A
    have h3 := card_compl W
    refine ⟨A.card - W.card - 1, by omega, A, mem_strata.mpr ⟨hA.subset, by omega⟩, rfl⟩
  · rintro ⟨j, _, A, hA, rfl⟩
    refine ⟨A, ?_, rfl⟩
    simp only [strictSupersets, mem_filter, mem_univ, true_and]
    obtain ⟨h1, h2⟩ := mem_strata.mp hA
    exact ssubset_of_subset_of_ne h1 fun h ↦ by rw [h] at h2; omega

theorem sum_strataReps_eq (hW : IsStable L W) (f : Finset S → GrothendieckRing k) :
    ∑ j ∈ range (Wᶜ.card + 1), ∑ r ∈ strataReps L W j, f r =
      f W + ∑ r ∈ orbitReps L W, f r := by
  rw [sum_range_succ', strataReps_zero hW, sum_singleton, add_comm, orbitReps_eq_biUnion,
    sum_biUnion]
  intro i _ j _ hij
  rw [Function.onFun, disjoint_left]
  intro r hri hrj
  have h1 := (mem_strata.mp (mem_strata_of_mem_strataReps hW hri)).2
  have h2 := (mem_strata.mp (mem_strata_of_mem_strataReps hW hrj)).2
  exact hij (by omega)

variable [FiniteDimensional k D] [IsGalois k D] [Fintype (D ≃ₐ[k] D)]

omit [IsGalois k D] [Fintype (D ≃ₐ[k] D)] in
theorem specClass_polynomialInvariants_eq_torusClass (hW : IsStable L W) :
    letI := finiteType_polynomialInvariants hW
    specClass k (polynomialInvariants L W) =
      torusClass L W + ∑ r ∈ orbitReps L W, torusClass (stabilizerIn L r) r := by
  rw [specClass_polynomialInvariants_eq_sum hW]
  simp only [specClass_stratumRing hW]
  rw [sum_strataReps_eq hW (fun r ↦ torusClass (stabilizerIn L r) r),
    stabilizerIn_eq_of_isStable hW]

theorem realizationEval_orbitClass :
    ∀ (n : ℕ) (L : Subgroup (D ≃ₐ[k] D)) (W : Finset S), Wᶜ.card = n → IsStable L W →
      realizationEval k D (orbitClass L W) = torusClass L W := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro L W hn hW
  have IH : ∀ r ∈ orbitReps L W, realizationEval k D (orbitClass (stabilizerIn L r) r) =
      torusClass (stabilizerIn L r) r := fun r hr ↦
    ih _ (hn ▸ card_compl_lt_of_mem_orbitReps hW hr) _ r rfl (isStable_stabilizerIn L r)
  rw [orbitClass_recursion hW, map_sub, map_sum, sum_congr rfl IH,
    ← specClass_polynomialInvariants_eq_realizationEval hW,
    specClass_polynomialInvariants_eq_torusClass hW, add_sub_cancel_right]

theorem realizationEval_orbitClass_top :
    letI := finiteType_torusInvariants (isStable_top_empty (k := k) (D := D) (S := S))
    realizationEval k D (orbitClass (⊤ : Subgroup (D ≃ₐ[k] D)) (∅ : Finset S)) =
      specClass k (torusInvariants k (⊤ : Subgroup (D ≃ₐ[k] D)) (∅ : Finset S)) := by
  rw [realizationEval_orbitClass _ _ _ rfl isStable_top_empty,
    torusClass_eq isStable_top_empty]

theorem realizationEval_orbitClass_eq {T : Type u} [MulAction (D ≃ₐ[k] D) T] [Fintype T]
    (h : IsomorphicPermutationModules ℤ (D ≃ₐ[k] D) S T) :
    realizationEval k D (orbitClass (⊤ : Subgroup (D ≃ₐ[k] D)) (∅ : Finset S)) =
      realizationEval k D (orbitClass (⊤ : Subgroup (D ≃ₐ[k] D)) (∅ : Finset T)) := by
  obtain ⟨e, he⟩ := h
  let := finiteType_torusInvariants (isStable_top_empty (k := k) (D := D) (S := S))
  let := finiteType_torusInvariants (isStable_top_empty (k := k) (D := D) (S := T))
  rw [realizationEval_orbitClass_top, realizationEval_orbitClass_top]
  exact specClass_congr (torusEquiv e he)

end ClassFormula

end B0081
