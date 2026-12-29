module

public import B0187.Groups.DiagonalKernel
public import B0187.Groups.CornerRelations
public import B0187.Envelope.Corners

@[expose] public section

namespace B0187

noncomputable section

open GroupApproximation Statements

theorem exists_three_indices (i l : Fin 5) (hil : i ≠ l) :
    ∃ j h k : Fin 5, i ≠ j ∧ i ≠ h ∧ i ≠ k ∧ l ≠ j ∧ l ≠ h ∧ l ≠ k ∧
      j ≠ h ∧ j ≠ k ∧ h ≠ k := by
  obtain ⟨j, hji, hjl⟩ := Fin.exists_ne_and_ne_of_two_lt i l (by decide)
  have he (s : Finset (Fin 5)) (hs : s.card < 5) : ∃ t, t ∉ s := by
    by_contra! h
    have hh := Finset.card_le_card (show Finset.univ ⊆ s from fun t _ => h t)
    simp at hh
    omega
  obtain ⟨h, hh⟩ := he {i, l, j} (by simp [hil, hji.symm, hjl.symm])
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hh
  obtain ⟨k, hk⟩ := he {i, l, j, h} (by
    simp [hil, hji.symm, hjl.symm, (Ne.symm hh.1), (Ne.symm hh.2.1), (Ne.symm hh.2.2)])
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  exact ⟨j, h, k, hji.symm, (Ne.symm hh.1), (Ne.symm hk.1), hjl.symm, (Ne.symm hh.2.1),
    (Ne.symm hk.2.1),
    (Ne.symm hh.2.2), (Ne.symm hk.2.2.1), (Ne.symm hk.2.2.2)⟩

variable {R A S : Type*} [Ring R] [Ring A] [Group S]

theorem exists_conjugate_mul_entry (φ : ElementaryGroup 5 R →* S) (g : ElementaryGroup 5 R)
    (hg : φ g = 1) (i l : Fin 5) (hil : i ≠ l) (a : Rˣ) :
    ∃ g' : ElementaryGroup 5 R, φ g' = 1 ∧
      elementaryMatrix g' l i = a.val * elementaryMatrix g l i := by
  obtain ⟨j, hji, hjl⟩ := Fin.exists_ne_and_ne_of_two_lt i l (by decide)
  let d := Function.update (Function.update (1 : Fin 5 → Rˣ) l a) j a⁻¹
  let t : ElementaryGroup 5 R := ⟨B0062.diagUnit d, B0062.diagUnit_mem l j hjl.symm a⟩
  refine ⟨t * g * t⁻¹, by simp [hg], ?_⟩
  change ((B0062.diagUnit d).val * elementaryMatrix g * ((B0062.diagUnit d)⁻¹).val) l i = _
  rw [B0062.diagUnit_inv, B0062.diagUnit_val, B0062.diagUnit_val,
    Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp [d, hji.symm, hjl.symm, hil]

variable (β : ℕ → A) (hβ : Function.Surjective β) {r : RankFunction A}

include hβ in
theorem trivial_of_noncentral [IsSimpleRing A] (hr : IsSylvesterRank r) (hf : r.IsFaithful)
    (hv : IsVonNeumannRegular A) (φ : ElementaryGroup 5 (envelopeSubring β) →* S)
    (x : ElementaryGroup 5 (envelopeSubring β)) (hx : φ x = 1)
    (hne : x ∉ Subgroup.center (ElementaryGroup 5 (envelopeSubring β)))
    (u : ElementaryGroup 5 (envelopeSubring β)) : φ u = 1 := by
  let : IsSimpleRing (envelopeSubring β) := (isSimpleRing_envelopeSubring_iff β hβ).mpr
    inferInstance
  obtain ⟨g, l, i, hg, hli, hg'⟩ := exists_offDiagonal_of_noncentral_kernel φ x hx hne
  obtain ⟨t, z, ht⟩ := exists_translation_of_ne_zero β _ hg'
  obtain ⟨g', hg', he⟩ := exists_conjugate_mul_entry φ g hg i l hli.symm (translationUnit β t)
  obtain ⟨j, h, k, hij, hih, hik, hlj, hlh, hlk, hjh, hjk, hhk⟩ :=
    exists_three_indices i l hli.symm
  let F : Fin 4 → envelopeSubring β :=
    ![elementaryMatrix g' i i, elementaryMatrix g' l i, elementaryMatrix g'⁻¹ j h,
      elementaryMatrix g'⁻¹ j k]
  obtain ⟨p, hp, hc, hinj, hF⟩ := exists_simultaneous_corner β hβ F z
  refine trivial_of_corner φ g' hg' i l j h k hli.symm hij hih hik hlj hlh hlk hjh hjk hhk
    hr hf hv (envelopeRingHom β hβ) p hc hp hinj _ _ _ _ (hF 0) (hF 1) (hF 2) (hF 3) ?_ u
  change diagonalCoefficient (A := A)
    ((elementaryMatrix g' l i : envelopeSubring β) : Operator A) z ≠ 0
  rwa [he]

end

end B0187
