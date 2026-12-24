module

public import B0053.LowerBound

@[expose] public section

namespace B0094

open B0053

variable {t N : ℕ}

theorem locallyAdmissible_congr {G : CycleUnion N} {i : Fin t} {D : Finset (FlowVar t N)}
    {a b : FlowAssignment t N} (ha : LocallyAdmissible G i D a) (h : ∀ x ∈ D, a x = b x) :
    LocallyAdmissible G i D b := by
  obtain ⟨a', ha', he⟩ := ha
  exact ⟨a', ha', fun x hx => (he x hx).trans (h x hx)⟩

section Layers

variable (G : CycleUnion N) {m : ℕ}

noncomputable def layerFamilyFixing (B : Fin m → Finset (Fin (numVars t G)))
    (f : Fin m → (Fin (numVars t G) → Bool) → Bool) (k : ℕ) (i i' : Fin t)
    (D : Finset (FlowVar t N)) : Family (numVars t G + m) :=
  fun U s => U.card ≤ k ∧ ∃ a, LocallyAdmissible G i (D ∪ scopeDep G B U) a ∧
    LocallyAdmissible G i' D a ∧ s = fun x => extLift G f a x.1

variable {G} {B : Fin m → Finset (Fin (numVars t G))}
  {f : Fin m → (Fin (numVars t G) → Bool) → Bool}

theorem layerFamilyFixing_subset_layerFamily (k : ℕ) (i i' : Fin t)
    (D : Finset (FlowVar t N)) :
    Subfamily (layerFamilyFixing G B f k i i' D) (layerFamily G B f k i) := by
  rintro U s ⟨hU, a, ha, -, rfl⟩
  exact ⟨hU, a, locallyAdmissible_mono Finset.subset_union_right ha, rfl⟩

theorem card_union_scopeDep {b k H : ℕ} (hB : ∀ j, (B j).card ≤ b) (hb : 1 ≤ b)
    (hH : k * (6 * b) ≤ H) (D : Finset (FlowVar t N)) {U : Finset (Fin (numVars t G + m))}
    (hU : U.card ≤ k) : (D ∪ scopeDep G B U).card ≤ D.card + H :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add_left (card_scopeDep_le hB hb hH hU) _)

theorem layerFamilyFixing_consistent
    (hf : ∀ j (x x' : Fin (numVars t G) → Bool), (∀ i ∈ B j, x i = x' i) → f j x = f j x')
    {b k H R : ℕ} (hB : ∀ j, (B j).card ≤ b) (hb : 1 ≤ b) (hH : k * (6 * b) ≤ H)
    (hG : Robust G R) (i i' : Fin t) {D : Finset (FlowVar t N)} (hD : D.card + H ≤ R) :
    Consistent k (layerFamilyFixing G B f k i i' D) := by
  refine ⟨?_, ?_⟩
  · rintro U W h s ⟨hW, a, ha, ha', rfl⟩
    exact ⟨(Finset.card_le_card h).trans hW, a, locallyAdmissible_mono
      (Finset.union_subset_union (Finset.Subset.refl _) (scopeDep_mono h)) ha, ha', rfl⟩
  · rintro U s ⟨hU, a, ha, ha', rfl⟩ hlt x
    have hsub : U ⊆ insert x U := Finset.subset_insert x U
    have hW : (insert x U).card ≤ k := (Finset.card_insert_le x U).trans (by omega)
    have hD' := card_union_scopeDep (G := G) hB hb hH D hW
    obtain ⟨c, hc, hca⟩ := locallyAdmissible_extend hG
      (Finset.union_subset_union (Finset.Subset.refl D) (scopeDep_mono hsub)) (by omega) ha
    refine ⟨fun y => extLift G f c y.1,
      ⟨hW, c, hc, locallyAdmissible_congr ha' fun v hv => (hca v (Finset.mem_union_left _ hv)).symm,
        rfl⟩, ?_⟩
    funext y
    exact extLift_congr hf y.1 fun v hv =>
      hca v (Finset.mem_union_right _ (extDep_subset y.2 hv))

theorem layerFamily_succ_subset_layerFamilyFixing
    (hf : ∀ j (x x' : Fin (numVars t G) → Bool), (∀ i ∈ B j, x i = x' i) → f j x = f j x')
    {b k H R : ℕ} (hB : ∀ j, (B j).card ≤ b) (hb : 1 ≤ b) (hH : k * (6 * b) ≤ H)
    (hG : Robust G R) (hR : 2 * R ≤ N) {i i' : Fin t} (hi : i'.val = i.val + 1)
    {D : Finset (FlowVar t N)} (hD : D.card + H ≤ R) :
    Subfamily (layerFamily G B f k i') (layerFamilyFixing G B f k i i' D) := by
  rintro U s ⟨hU, a, ha, rfl⟩
  have hD' := card_union_scopeDep (G := G) hB hb hH D hU
  obtain ⟨c, hc, hca⟩ := locallyAdmissible_extend hG
    (show scopeDep G B U ⊆ D ∪ scopeDep G B U from Finset.subset_union_right) (by omega) ha
  refine ⟨hU, c, locallyAdmissible_nested hG (by omega) (by omega) hi hc,
    locallyAdmissible_mono Finset.subset_union_left hc, ?_⟩
  exact extLift_eq_on hf fun v hv => (hca v hv).symm

noncomputable def AssignmentFamily.toIntegerFamilyFixing
    (hf : ∀ j (x x' : Fin (numVars t G) → Bool), (∀ i ∈ B j, x i = x' i) → f j x = f j x')
    {b k H R : ℕ} (hB : ∀ j, (B j).card ≤ b) (hb : 1 ≤ b) (hH : k * (6 * b) ≤ H) {i i' : Fin t}
    {D : Finset (FlowVar t N)} (hD : D.card + 2 * H ≤ R) {C : Finset (Fin (numVars t G + m))}
    (hC : C.card ≤ k) {a : FlowAssignment t N} (ha : LocallyAdmissible G i' D a) {q : ℕ}
    (A : AssignmentFamily (LocallyAdmissible G i) R (D ∪ scopeDep G B C) a q) :
    IntegerFamily (layerFamilyFixing G B f k i i' D) k C (fun x => extLift G f a x.1) q where
  assign U r := fun x => extLift G f (A.assign (scopeDep G B U) r) x.1
  supported U hU r := by
    have h1 := card_union_scopeDep (G := G) hB hb hH (D ∪ scopeDep G B C) hU
    have h2 := card_union_scopeDep (G := G) hB hb hH D hC
    refine ⟨hU, _, locallyAdmissible_mono ?_ (A.supported _ (by omega) r),
      locallyAdmissible_congr ha fun x hx => (A.agree_on _ r x (Finset.mem_union_left _ hx)).symm,
      rfl⟩
    exact Finset.union_subset_union Finset.subset_union_left (Finset.Subset.refl _)
  agree_on r := extLift_eq_on hf fun v hv => A.agree_on _ r v (Finset.mem_union_right _ hv)
  relabel U W h hW := by
    have h1 := card_union_scopeDep (G := G) hB hb hH (D ∪ scopeDep G B C) hW
    have h2 := card_union_scopeDep (G := G) hB hb hH D hC
    obtain ⟨e, he⟩ := A.relabel _ _ (scopeDep_mono (G := G) (B := B) h) (by omega)
    exact ⟨e, fun r => extLift_eq_on hf fun v hv => he r v hv⟩

theorem layerFamilyFixing_ext
    (hf : ∀ j (x x' : Fin (numVars t G) → Bool), (∀ i ∈ B j, x i = x' i) → f j x = f j x')
    {b k H R : ℕ} (hB : ∀ j, (B j).card ≤ b) (hb : 1 ≤ b) (hH : k * (6 * b) ≤ H)
    (hG : Robust G R) (hR : 2 * R ≤ N) {i i' : Fin t} (hi : i'.val = i.val + 1)
    {D : Finset (FlowVar t N)} (hD : D.card + 2 * H ≤ R)
    (C : Finset (Fin (numVars t G + m))) (s : Partial C) (hs : layerFamily G B f k i' C s) :
    IntegerExtendable k (layerFamilyFixing G B f k i i' D) C s := by
  obtain ⟨hC, a₀, ha₀, rfl⟩ := hs
  have hP := card_union_scopeDep (G := G) hB hb hH D hC
  obtain ⟨a, ha, hae⟩ := locallyAdmissible_extend hG
    (show scopeDep G B C ⊆ D ∪ scopeDep G B C from Finset.subset_union_right) (by omega) ha₀
  rw [extLift_eq_on hf fun v hv => (hae v hv).symm]
  obtain ⟨m₁, m₂, ⟨A₁⟩, ⟨A₂⟩⟩ := two_assignmentFamilies hG hR hi (by omega) ha
  have ha' := locallyAdmissible_mono Finset.subset_union_left ha
  exact integerExtendable_of_integerFamilies hC
    (AssignmentFamily.toIntegerFamilyFixing hf hB hb hH hD hC ha' A₁)
    (AssignmentFamily.toIntegerFamilyFixing hf hB hb hH hD hC ha' A₂) (modulus_coprime hi m₁ m₂)

theorem layerFamilyFixing_failure
    (hf : ∀ j (x x' : Fin (numVars t G) → Bool), (∀ i ∈ B j, x i = x' i) → f j x = f j x')
    {b k H R : ℕ} (hB : ∀ j, (B j).card ≤ b) (hb : 1 ≤ b) (hH : k * (6 * b) ≤ H)
    (hG : Robust G R) (hR : 2 * R ≤ N) {i i' : Fin t} (hi : i'.val = i.val + 1)
    {D : Finset (FlowVar t N)} (hD : D.card + 2 * H ≤ R) {T : Family (numVars t G + m)}
    (hT : Subfamily (layerFamilyFixing G B f k i i' D) T) {C : Finset (Fin (numVars t G + m))}
    {s : Partial C} (hCk : C.card ≤ k) (hfail : ¬ IntegerExtendable k T C s) :
    Subfamily (layerFamilyFixing G B f k i i' (D ∪ scopeDep G B C))
      (consistencyClosure k fun U u => T U u ∧ (⟨U, u⟩ : Σ V, Partial V) ≠ ⟨C, s⟩) := by
  have hC : ¬ layerFamily G B f k i' C s := fun hs =>
    hfail (integerExtendable_mono hT (layerFamilyFixing_ext hf hB hb hH hG hR hi hD C s hs))
  have hD' := card_union_scopeDep (G := G) hB hb hH D hCk
  refine closure_greatest ?_ (layerFamilyFixing_consistent hf hB hb hH hG i i' (by omega))
  rintro U u ⟨hU, a, ha, ha', rfl⟩
  refine ⟨hT U _ ⟨hU, a, locallyAdmissible_mono
    (Finset.union_subset_union Finset.subset_union_left (Finset.Subset.refl _)) ha,
    locallyAdmissible_mono Finset.subset_union_left ha', rfl⟩, fun e => ?_⟩
  cases e
  exact hC ⟨hU, a, locallyAdmissible_mono Finset.subset_union_right ha', rfl⟩

end Layers

end B0094
