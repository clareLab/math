module

public import B0192.GraphRing.Cosets

@[expose] public section

namespace B0192.CrossedProduct

universe u

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G)
  {L M : Subgroup G} (D : DivRep (X.sub L))

theorem exists_fg_coefficientField (hM : M ≤ L) {x : D.D} (hx : x ∈ X.coefficientField D M) :
    ∃ P : Subgroup G, P ≤ M ∧ P.FG ∧ x ∈ X.coefficientField D P := by
  rw [← X.unitClosure_eq_coefficientField D hM] at hx
  induction hx using Subfield.closure_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    let a : G := X.degree L u
    let P := Subgroup.closure ({a} : Set G)
    refine ⟨P, (Subgroup.closure_le M).2 (Set.singleton_subset_iff.2 hu),
      (Subgroup.fg_iff _).2 ⟨_, rfl, Set.finite_singleton _⟩, ?_⟩
    apply X.unitClosure_le_coefficientField D P
    exact unit_mem_unitClosure _ _ (show a ∈ P from Subgroup.subset_closure (by simp))
  | one =>
    exact ⟨Subgroup.closure ∅, (Subgroup.closure_le M).2 (Set.empty_subset _),
      (Subgroup.fg_iff _).2 ⟨_, rfl, Set.finite_empty⟩, one_mem _⟩
  | neg x _ ih =>
    obtain ⟨P, hp, hf, hx⟩ := ih
    exact ⟨P, hp, hf, neg_mem hx⟩
  | inv x _ ih =>
    obtain ⟨P, hp, hf, hx⟩ := ih
    exact ⟨P, hp, hf, inv_mem hx⟩
  | add x y _ _ ih jh =>
    obtain ⟨P, hp, hf, hx⟩ := ih
    obtain ⟨Q, hq, hg, hy⟩ := jh
    exact ⟨P ⊔ Q, sup_le hp hq, hf.sup hg, add_mem
      (X.coefficientField_mono D le_sup_left hx) (X.coefficientField_mono D le_sup_right hy)⟩
  | mul x y _ _ ih jh =>
    obtain ⟨P, hp, hf, hx⟩ := ih
    obtain ⟨Q, hq, hg, hy⟩ := jh
    exact ⟨P ⊔ Q, sup_le hp hq, hf.sup hg, mul_mem
      (X.coefficientField_mono D le_sup_left hx) (X.coefficientField_mono D le_sup_right hy)⟩

theorem exists_fg_coefficients (hM : M ≤ L) {ι : Type*} (c : ι → X.coefficientField D M)
    (s : Finset ι) :
    ∃ P : Subgroup G, P ≤ M ∧ P.FG ∧ ∀ a ∈ s, (c a).val ∈ X.coefficientField D P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨Subgroup.closure ∅, (Subgroup.closure_le M).2 (Set.empty_subset _),
      (Subgroup.fg_iff _).2 ⟨_, rfl, Set.finite_empty⟩, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨P, hp, hf, hc⟩ := ih
    obtain ⟨Q, hq, hg, ha⟩ := X.exists_fg_coefficientField D hM (c a).2
    refine ⟨P ⊔ Q, sup_le hp hq, hf.sup hg, fun b hb => ?_⟩
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact X.coefficientField_mono D le_sup_right ha
    · exact X.coefficientField_mono D le_sup_left (hc b hb)

theorem independentCosets_of_fg (hM : M ≤ L)
    (hi : ∀ P : Subgroup G, P ≤ M → P.FG → X.IndependentCosets D P) :
    X.IndependentCosets D M := by
  intro n g hg
  rw [Fintype.linearIndependent_iff]
  intro c hc a
  obtain ⟨P, hp, hf, hd⟩ := X.exists_fg_coefficients D hM c Finset.univ
  have hh := X.sum_eq_zero_of_independentCosets (hi P hp hf) Finset.univ g
    (fun j _ k _ h => hg j k (hp h)) (fun k => (c k).val) hd hc
  exact Subtype.ext (hh a (Finset.mem_univ _))

end B0192.CrossedProduct
