module

public import B0201.Coupling
public import B0184.Finite.ConvexHull

@[expose] public section

noncomputable section

namespace B0201

open B0184 Finset Real Classical

section Continuity

variable {Ω α : Type} [Fintype Ω]

theorem continuous_law (f : Ω → α) (a : α) : Continuous fun μ : Ω → ℝ => law μ f a := by
  simp only [law_def]
  exact continuous_finsetSum _ fun i _ => continuous_apply i

theorem continuous_entropy (f : Ω → α) : Continuous fun μ : Ω → ℝ => entropy μ f := by
  unfold entropy
  exact continuous_finsetSum _ fun x _ => Real.continuous_negMulLog.comp (continuous_law f x)

end Continuity

variable {A B : Type} [Fintype A] [Fintype B] {P : Table A B}

theorem continuous_copyInfo : Continuous (copyInfo : (A × A × B → ℝ) → ℝ) := by
  unfold copyInfo mutualInfo
  exact ((continuous_entropy _).add (continuous_entropy _)).sub (continuous_entropy _)

theorem isClosed_copyCouplings (P : Table A B) : IsClosed {Q | IsCopyCoupling P Q} := by
  have e : {Q | IsCopyCoupling P Q} = {Q : A × A × B → ℝ | IsLaw Q} ∩
      ((⋂ z, {Q | law Q (fun w => (w.1, w.2.2)) z = P z}) ∩
        ⋂ z, {Q | law Q (fun w => (w.2.1, w.2.2)) z = P z}) := by
    ext Q
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, IsCopyCoupling, funext_iff]
  rw [e]
  refine (isCompact_laws _).isClosed.inter (IsClosed.inter ?_ ?_)
  · exact isClosed_iInter fun z => isClosed_eq (continuous_law _ z) continuous_const
  · exact isClosed_iInter fun z => isClosed_eq (continuous_law _ z) continuous_const

theorem isCompact_copyCouplings (P : Table A B) : IsCompact {Q | IsCopyCoupling P Q} :=
  (isCompact_laws _).of_isClosed_subset (isClosed_copyCouplings P) fun _ h => h.1

theorem nonempty_copyCouplings (hP : IsLaw P) : {Q | IsCopyCoupling P Q}.Nonempty := by
  obtain ⟨r⟩ := nonempty_extension hP
  obtain ⟨Q, hQ, -⟩ := exists_copyCoupling_le r
  exact ⟨Q, hQ⟩

theorem bddBelow_copyInfo (P : Table A B) : BddBelow (copyInfo '' {Q | IsCopyCoupling P Q}) :=
  ⟨0, by rintro _ ⟨Q, hQ, rfl⟩; exact copyInfo_nonneg hQ.1⟩

theorem rowCopyBound_le {Q : A × A × B → ℝ} (hQ : IsCopyCoupling P Q) :
    rowCopyBound P ≤ copyInfo Q :=
  csInf_le (bddBelow_copyInfo P) ⟨Q, hQ, rfl⟩

theorem le_rowCopyBound (hP : IsLaw P) {c : ℝ}
    (h : ∀ Q, IsCopyCoupling P Q → c ≤ copyInfo Q) : c ≤ rowCopyBound P :=
  le_csInf ((nonempty_copyCouplings hP).image _) (by rintro _ ⟨Q, hQ, rfl⟩; exact h Q hQ)

theorem rowCopyBound_nonneg (hP : IsLaw P) : 0 ≤ rowCopyBound P :=
  le_rowCopyBound hP fun _ hQ => copyInfo_nonneg hQ.1

theorem exists_copyCoupling_eq (hP : IsLaw P) :
    ∃ Q, IsCopyCoupling P Q ∧ copyInfo Q = rowCopyBound P := by
  obtain ⟨Q, hQ, hmin⟩ := (isCompact_copyCouplings P).exists_isMinOn (nonempty_copyCouplings hP)
    continuous_copyInfo.continuousOn
  have hl : IsLeast (copyInfo '' {Q | IsCopyCoupling P Q}) (copyInfo Q) := by
    refine ⟨⟨Q, hQ, rfl⟩, ?_⟩
    rintro _ ⟨Q', hQ', rfl⟩
    exact hmin hQ'
  exact ⟨Q, hQ, hl.csInf_eq.symm⟩

theorem rowCopyBound_le_T (hP : IsLaw P) : rowCopyBound P ≤ T P := by
  have := nonempty_extension hP
  refine le_T fun r => ?_
  obtain ⟨Q, hQ, h⟩ := exists_copyCoupling_le r
  exact (rowCopyBound_le hQ).trans h

theorem copy_coupling_bound :
  ∀ {A B : Type} [Fintype A] [Fintype B] (P : Table A B), IsLaw P →
    (∀ r : Extension P, ∃ Q, IsCopyCoupling P Q ∧ copyInfo Q ≤ r.costT) ∧
    (∃ Q, IsCopyCoupling P Q ∧ copyInfo Q = rowCopyBound P) ∧
    rowCopyBound P ≤ T P := fun _ hP =>
  ⟨fun r => exists_copyCoupling_le r, exists_copyCoupling_eq hP, rowCopyBound_le_T hP⟩

end B0201
