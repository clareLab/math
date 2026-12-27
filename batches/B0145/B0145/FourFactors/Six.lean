module

public import B0145.FourFactors.Classify

@[expose] public section

namespace B0145.FourFactors

open Statements B0017.Statements

variable {E : Type} [AddCommGroup E]

open Classical in
noncomputable def reductionIndices {I : Type} (H : I → AddSubgroup (W × E)) : Finset (Fin 50) :=
  Finset.univ.filter fun j => ∃ i, reduction (H i) = sub j

theorem mem_reductionIndices {I : Type} {H : I → AddSubgroup (W × E)} {i : I} {j : Fin 50}
    (h : reduction (H i) = sub j) : j ∈ reductionIndices H := by
  classical
  simp only [reductionIndices, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨i, h⟩

theorem card_reductionIndices {I : Type} [Fintype I] (H : I → AddSubgroup (W × E)) :
    (reductionIndices H).card ≤ Fintype.card I := by
  classical
  let idx : I → Fin 50 := fun i => if h : ∃ j, reduction (H i) = sub j then h.choose else 0
  have sub_img : reductionIndices H ⊆ Finset.univ.image idx := by
    intro j hj
    simp only [reductionIndices, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    obtain ⟨i, hi⟩ := hj
    have h : ∃ j, reduction (H i) = sub j := ⟨j, hi⟩
    refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
    simp only [idx, h, ↓reduceDIte]
    exact sub_injective (h.choose_spec.symm.trans hi)
  exact (Finset.card_le_card sub_img).trans (Finset.card_image_le.trans (by simp))

theorem compatible_map (A : V ≃+ V) (α : V → V) (zero : α 0 = 0) (P : AddSubgroup V)
    (h : ∀ j, P = sub j → Compatible α ((sub j).map A.toAddMonoidHom)) :
    Compatible α (P.map A.toAddMonoidHom) := by
  rcases card_cases P with c | c | c | c
  · exact compatible_of_card_le_two (by rw [card_map_equiv]; exact c) α zero
  · obtain ⟨j, rfl⟩ := eq_sub_of_card P (Or.inl c)
    exact h j rfl
  · obtain ⟨j, rfl⟩ := eq_sub_of_card P (Or.inr c)
    exact h j rfl
  · rw [c, AddSubgroup.map_top_of_surjective _ A.surjective]
    exact compatible_top α

theorem linearizable_of_chartable (exp : ∀ t : E, t + t = 0) {I : Type}
    (H : I → AddSubgroup (W × E)) (A : V ≃+ V)
    (hch : Chartable ((reductionIndices H).image (act A))) : GF2Linearizable4 H := by
  obtain ⟨α, zero, comp⟩ := hch
  apply linearizable_of_transport A H
  apply linearizable_of_compatible exp α zero
  intro i
  rw [reduction_transport]
  apply compatible_map A α zero
  intro j hj
  rw [← sub_act]
  exact comp _ (Finset.mem_image_of_mem _ (mem_reductionIndices hj))

theorem six_linearizable (hc : CertificateValid) (exp : ∀ t : E, t + t = 0) {I : Type}
    [Fintype I] (hI : Fintype.card I ≤ 6) (H : I → AddSubgroup (W × E)) :
    GF2Linearizable4 H := by
  obtain ⟨A, hA⟩ := small_chartable hc (reductionIndices H) ((card_reductionIndices H).trans hI)
  exact linearizable_of_chartable exp H A hA

theorem representable_of_linearizable [Finite E] {I : Type}
    {H : I → AddSubgroup (W × E)} (lin : GF2Linearizable4 H) :
    IsRepresentable 2 (logIndex 2 H) := by
  obtain ⟨m, f, U, h⟩ := lin
  refine ⟨(V × V) × E, inferInstance, inferInstance, m, U, ?_⟩
  funext s
  have card : Nat.card ↥(s.inf H) = Nat.card ↥(s.inf fun i => (U i).toAddSubgroup) := by
    refine Nat.card_congr (f.subtypeEquiv fun x => ?_)
    simp only [Finset.inf_eq_iInf, AddSubgroup.mem_iInf, Submodule.mem_toAddSubgroup, h]
  rw [logIndex, logIndex, card, Nat.card_congr f]

end B0145.FourFactors
