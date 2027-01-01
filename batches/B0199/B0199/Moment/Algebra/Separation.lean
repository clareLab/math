module

public import B0199.Moment.Algebra.LocalValues

public section

namespace B0199.Moment.Algebra

open Finset

variable {R V P : Type} [CommRing R] [AddCommGroup V] [Module R V] [Fintype P] [DecidableEq P]

theorem xiAction_trivial [Invertible (2 : R)] {M : Type} [AddCommGroup M] [Module R M]
    (β : M →ₗ[R] M →ₗ[R] R) (ρ : M →ₗ[R] M) (X : R × M × R) :
    xiAction β ρ 1 0 X = (X.1, ρ X.2.1, X.2.2) := by
  simp [xiAction]

set_option linter.deprecated false in
set_option linter.unusedSectionVars false in
theorem sqAct_single_single (i : P) (c : R) (M : Finset P) (w : V) (hi : i ∉ M) :
    sqAct id (Pi.single i c) (Pi.single M w) - Pi.single M w =
      Pi.single (insert i M) (c • w) := by
  funext T
  rw [Pi.sub_apply, sqAct, ← sum_erase_add _ _ (empty_mem_powerset T)]
  simp only [prod_empty, one_smul, sdiff_empty, id, add_sub_cancel_right]
  by_cases hT : i ∈ T
  · rw [sum_eq_single {i}]
    · rw [prod_singleton, Pi.single_eq_same]
      by_cases hM : T \ {i} = M
      · have : T = insert i M := by
          rw [← hM]
          ext x
          simp only [mem_insert, mem_sdiff, mem_singleton]
          constructor
          · intro hx
            by_cases hxi : x = i
            · exact Or.inl hxi
            · exact Or.inr ⟨hx, hxi⟩
          · rintro (rfl | ⟨hx, _⟩)
            · exact hT
            · exact hx
        rw [hM, Pi.single_eq_same, this, Pi.single_eq_same]
      · have : T ≠ insert i M := by
          rintro rfl
          apply hM
          ext x
          simp only [mem_sdiff, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hx | hx, hxi⟩
            · exact absurd hx hxi
            · exact hx
          · intro hx
            exact ⟨Or.inr hx, fun h => hi (h ▸ hx)⟩
        rw [Pi.single_eq_of_ne hM, smul_zero, Pi.single_eq_of_ne this]
    · intro K hK hne
      rw [mem_erase, mem_powerset] at hK
      have : ∃ x ∈ K, x ≠ i := by
        by_contra hcon
        push Not at hcon
        apply hne
        obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.mpr hK.1
        ext x
        simp only [mem_singleton]
        constructor
        · exact hcon x
        · rintro rfl
          rw [← hcon y hy]
          exact hy
      obtain ⟨x, hx, hxi⟩ := this
      rw [prod_eq_zero hx (Pi.single_eq_of_ne hxi _), zero_smul]
    · intro h
      exfalso
      apply h
      rw [mem_erase, mem_powerset]
      exact ⟨singleton_ne_empty i, singleton_subset_iff.mpr hT⟩
  · rw [sum_eq_zero]
    · have : T ≠ insert i M := by
        rintro rfl
        exact hT (mem_insert_self i M)
      rw [Pi.single_eq_of_ne this]
    · intro K hK
      rw [mem_erase, mem_powerset] at hK
      obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hK.1
      have hxi : x ≠ i := fun h => hT (h ▸ hK.2 hx)
      rw [prod_eq_zero hx (Pi.single_eq_of_ne hxi _), zero_smul]

set_option linter.unusedSectionVars false in
theorem foldr_kill {X : Type} [AddCommGroup X] (L : List P) (f : P → X → X)
    (hf : ∀ i, f i 0 = 0) {j : P} (hj : j ∈ L) (hid : f j = id) (x : X) :
    L.foldr (fun i y => f i y - y) x = 0 := by
  induction L with
  | nil => exact absurd hj (List.not_mem_nil)
  | cons a L ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp hj with rfl | h
    · rw [hid, id, sub_self]
    · rw [ih h, hf, sub_zero]

theorem foldr_separating [Invertible (2 : R)] (b : V →ₗ[R] V →ₗ[R] R) (γ : P → R) (γA : R)
    (sA : V) (L : List P) (hL : L ≠ []) (hnd : L.Nodup) :
    L.foldr (fun i y => xiAction (restrictedPair b (univ : Finset P))
      (sqActLinear LinearMap.id (Pi.single i (γ i))) 1 0 y - y) (0, Pi.single ∅ (γA • sA), -γA) =
      (0, Pi.single L.toFinset (((∏ i ∈ L.toFinset, γ i) * γA) • sA), 0) := by
  induction L with
  | nil => exact absurd rfl hL
  | cons a L ih =>
    rw [List.foldr_cons]
    have ha : a ∉ L := (List.nodup_cons.mp hnd).1
    by_cases hL' : L = []
    · subst hL'
      simp only [List.foldr_nil, xiAction_trivial, Prod.mk_sub_mk, sub_self,
        List.toFinset_cons, List.toFinset_nil, insert_empty, prod_singleton]
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      change sqAct id (Pi.single a (γ a)) (Pi.single ∅ (γA • sA)) - Pi.single ∅ (γA • sA) = _
      rw [sqAct_single_single a (γ a) ∅ _ (notMem_empty a), insert_empty, smul_smul]
    · rw [ih hL' (List.nodup_cons.mp hnd).2, xiAction_trivial]
      simp only [Prod.mk_sub_mk, sub_self, List.toFinset_cons]
      have haM : a ∉ L.toFinset := by simpa using ha
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      change sqAct id (Pi.single a (γ a)) (Pi.single L.toFinset _) - Pi.single L.toFinset _ = _
      rw [sqAct_single_single a (γ a) _ _ haM, prod_insert haM, smul_smul, mul_assoc]

theorem separatingElement : SeparatingElement := by
  intro R _ _ V _ _ P _ _ b γ γA γB sA sB L hL hnd hall
  dsimp only
  have hM : L.toFinset = univ := by
    ext i
    simp [hall i]
  refine ⟨?_, ?_, fun f hf j hj hid x => foldr_kill L f hf hj hid x⟩
  · rw [foldr_separating b γ γA sA L hL hnd, hM]
  · rw [foldr_separating b γ γA sA L hL hnd, hM, xiForm]
    simp only [zero_mul, mul_zero, add_zero, zero_add, restrictedPair_single_right,
      Pi.single_eq_same, map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring

end B0199.Moment.Algebra
