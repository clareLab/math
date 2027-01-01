module

public import B0198.Moment.Means.SplitSections

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment B0198.Moment.Cube NumberField

theorem finrank_iSup_le {K L : Type*} [Field K] [Field L] [Algebra K L] {ι : Type*} [Fintype ι]
    (t : ι → IntermediateField K L) :
    Module.finrank K (⨆ i, t i : IntermediateField K L) ≤ ∏ i, Module.finrank K (t i) := by
  classical
  have key : ∀ s : Finset ι, Module.finrank K (⨆ i ∈ s, t i : IntermediateField K L) ≤
      ∏ i ∈ s, Module.finrank K (t i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h : (⨆ i ∈ (∅ : Finset ι), t i : IntermediateField K L) = ⊥ :=
        bot_unique (iSup₂_le fun i hi => absurd hi (Finset.notMem_empty i))
      rw [h, IntermediateField.finrank_bot, Finset.prod_empty]
    | insert a s ha ih =>
      rw [Finset.iSup_insert, Finset.prod_insert ha]
      exact (IntermediateField.finrank_sup_le (E1 := t a) (E2 := ⨆ i ∈ s, t i)).trans
        (Nat.mul_le_mul_left _ ih)
  have e : (⨆ i, t i : IntermediateField K L) = ⨆ i ∈ (Finset.univ : Finset ι), t i := by
    simp
  rw [e]
  exact key Finset.univ

variable {D : Datum}

theorem finrank_prefixField_le (hbig : Arith.IsEnlargedAll) (hsec : Local.SectionFamilies)
    (hpf : Arith.PrefixFieldBounds) (d : LowDatum D) {k : ℕ} (hk : 7 ≤ k)
    (E : Set Gal(D.L/D.F)) (P : Fin k → PrimeIdeal D.F × PrimeIdeal D.F)
    (f : Gal(D.L/D.F) → PrefixRing D d.lattice k)
    (hP : ∀ i, (P i).1 ∉ enlargedSet D ∧ (P i).2 ∉ enlargedSet D)
    (hf : PrefixProblem d E P (fun i => twistDifference d (P i).1 (P i).2) f) :
    Module.finrank D.F (prefixField d (fun i => twistDifference d (P i).1 (P i).2) f) ≤
      2 ^ (k + 2 ^ k * D.n) * Module.finrank D.F (residualField D d.lattice) := by
  obtain ⟨_, hJ, -⟩ := hpf D d k hk
  have hadm := hJ E P (fun i => twistDifference d (P i).1 (P i).2) f
    ⟨fun i => ⟨odd_of_not_mem_enlargedSet hbig (hP i).1, odd_of_not_mem_enlargedSet hbig (hP i).2,
      (hP i).1, (hP i).2⟩,
      fun i => ⟨isLocallyConstant_twistDifference hsec hbig d (hP i).1 (hP i).2,
        twistDifference_mul hsec hbig d (hP i).1 (hP i).2⟩,
      fun i q hq hqP g hg => twistDifference_inertia hsec hbig d (hP i).1 (hP i).2 hq
        (hqP i).1 (hqP i).2 hg, hf⟩
  obtain ⟨-, -, -, ⟨m, hm, he⟩, -⟩ := hadm
  rw [he]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hm)

end B0198.Moment.Means
