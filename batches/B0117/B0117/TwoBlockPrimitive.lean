module

public import B0117.Coboundary
public import B0117.PartialLabelling
public import B0117.PartialLabelCocycles

@[expose] public section

namespace B0117

open B0055

open Finset Function B0055.Labelling

open scoped Classical

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {d : ℕ}

variable {Λ : Type} [Fintype Λ]

theorem sum_labelEvalSdiff_comp_perm_eq {S : Finset (Fin d)} (hS : IsUpperSet (S : Set (Fin d)))
    {g : Λ → Form K V} {π : Λ → ℕ}
    (hg : ∀ x, IsSymmetricOn (univ.filter fun j : Fin (g x).1 => π x ≤ j.val) (g x).2)
    (E : Labelling Λ d → K) {σ : Equiv.Perm (Fin d)} (hσ : ∀ x, x ∉ S → σ x = x)
    (h : Fin d → V) :
    ∑ L, E L * labelEvalSdiff S g π L (h ∘ σ) =
      ∑ L, E (L.permLabel σ⁻¹) * labelEvalSdiff S g π L h := by
  let e : Labelling Λ d ≃ Labelling Λ d :=
    ⟨fun L => L.permLabel σ⁻¹, fun L => L.permLabel σ, fun L => by
      show (L.permLabel σ⁻¹).permLabel σ = L
      rw [← permLabel_mul, mul_inv_cancel, permLabel_one], fun L => by
      show (L.permLabel σ).permLabel σ⁻¹ = L
      rw [← permLabel_mul, inv_mul_cancel, permLabel_one]⟩
  refine (Fintype.sum_equiv e _ _ fun L => ?_).symm
  show E (L.permLabel σ⁻¹) * labelEvalSdiff S g π L h =
    E (L.permLabel σ⁻¹) * labelEvalSdiff S g π (L.permLabel σ⁻¹) (h ∘ σ)
  rw [← labelEvalSdiff_permLabel hS hg _ hσ, ← permLabel_mul, mul_inv_cancel, permLabel_one]

theorem isPartialCocycleForm_sum_labelEvalSdiff {S : Finset (Fin d)}
    (hS : IsUpperSet (S : Set (Fin d))) {a b c : Fin d} (haS : a ∈ S) (hbS : b ∈ S)
    (hcS : c ∈ S) {g : Λ → Form K V} {π : Λ → ℕ}
    (hg : ∀ x, IsSymmetricOn (univ.filter fun j : Fin (g x).1 => π x ≤ j.val) (g x).2)
    (E : Labelling Λ d → K)
    (hEinv : ∀ u : Equiv.Perm (Fin d), (∀ x, x ∉ S → u x = x) → ∀ L, u a = a → u b = b →
      E (L.permLabel u) = E L)
    (hE2 : ∀ L, E L + E (L.permLabel (Equiv.swap a b)) = 0)
    (hE3 : ∀ L, E L + E (L.permLabel (Equiv.swap a c * Equiv.swap a b)⁻¹) =
      E (L.permLabel (Equiv.swap b c))) :
    IsPartialCocycleForm S a b c (fun h => ∑ L, E L * labelEvalSdiff S g π L h) := by
  refine ⟨fun u hu ha hb h => ?_, fun h => ?_, fun h => ?_⟩
  · show ∑ L, E L * labelEvalSdiff S g π L (h ∘ u) = ∑ L, E L * labelEvalSdiff S g π L h
    rw [sum_labelEvalSdiff_comp_perm_eq hS hg E hu]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [hEinv u⁻¹ (fix_inv hu) L (Equiv.Perm.inv_eq_iff_eq.2 ha.symm)
      (Equiv.Perm.inv_eq_iff_eq.2 hb.symm)]
  · show ∑ L, E L * labelEvalSdiff S g π L h +
      ∑ L, E L * labelEvalSdiff S g π L (h ∘ Equiv.swap a b) = 0
    rw [sum_labelEvalSdiff_comp_perm_eq hS hg E (fix_swap haS hbS), Equiv.swap_inv,
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun L _ => ?_
    rw [← add_mul, hE2, zero_mul]
  · show ∑ L, E L * labelEvalSdiff S g π L h +
      ∑ L, E L * labelEvalSdiff S g π L (h ∘ ⇑(Equiv.swap a c * Equiv.swap a b)) =
      ∑ L, E L * labelEvalSdiff S g π L (h ∘ Equiv.swap b c)
    rw [sum_labelEvalSdiff_comp_perm_eq hS hg E
        (fix_mul (fix_swap haS hcS) (fix_swap haS hbS)),
      sum_labelEvalSdiff_comp_perm_eq hS hg E (fix_swap hbS hcS), Equiv.swap_inv,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [← add_mul, hE3]

theorem isPartition_filter_subset {S : Finset (Fin d)} {P : Finset (Finset (Fin d))}
    (hP : IsPartition univ P) (hPS : ∀ B ∈ P, B ⊆ S ∨ Disjoint B S) :
    IsPartition S (P.filter fun B => B ⊆ S) ∧ IsPartition Sᶜ (P.filter fun B => ¬B ⊆ S) := by
  have hdisj : ∀ B ∈ P, ¬B ⊆ S → Disjoint B S := fun B hB hBS => (hPS B hB).resolve_left hBS
  refine ⟨⟨fun B hB => hP.nonempty B (mem_filter.1 hB).1,
    fun B hB B' hB' hne => hP.disjoint B (mem_filter.1 hB).1 B' (mem_filter.1 hB').1 hne,
    fun i => ⟨fun hi => ?_, fun ⟨B, hB, hiB⟩ => (mem_filter.1 hB).2 hiB⟩⟩,
    ⟨fun B hB => hP.nonempty B (mem_filter.1 hB).1,
    fun B hB B' hB' hne => hP.disjoint B (mem_filter.1 hB).1 B' (mem_filter.1 hB').1 hne,
    fun i => ⟨fun hi => ?_, fun ⟨B, hB, hiB⟩ => ?_⟩⟩⟩
  · obtain ⟨B, hB, hiB⟩ := (hP.mem_iff i).1 (mem_univ i)
    refine ⟨B, mem_filter.2 ⟨hB, ?_⟩, hiB⟩
    by_contra hBS
    exact disjoint_left.1 (hdisj B hB hBS) hiB hi
  · obtain ⟨B, hB, hiB⟩ := (hP.mem_iff i).1 (mem_univ i)
    exact ⟨B, mem_filter.2 ⟨hB, fun hBS => mem_compl.1 hi (hBS hiB)⟩, hiB⟩
  · rw [mem_filter] at hB
    exact mem_compl.2 fun hi => disjoint_left.1 (hdisj B hB.1 hB.2) hiB hi

theorem exists_split_labelEvalSdiff (S : Finset (Fin d)) {g : Λ → Form K V} (π : Λ → ℕ)
    (hg : ∀ x, IsMultilinearOn univ (g x).2) (E : Labelling Λ d → K)
    (hE : ∀ L, E L ≠ 0 → IsBalancedLabellingOn S L ∧ IsPartition univ L.supp) :
    ∃ A B : Labelling Λ d → (Fin d → V) → K, (∀ L, IsMultilinearOn S (A L)) ∧
      (∀ L, IsMultilinearOn Sᶜ (B L)) ∧
      ∀ h, ∑ L, E L * labelEvalSdiff S g π L h = ∑ L, A L h * B L h := by
  let f : Labelling Λ d → Finset (Fin d) → (Fin d → V) → K := fun L B h =>
    (L B).elim 1 fun x => blockEvalSdiff S (π x) (g x).2 B h
  have hf : ∀ L, ∀ B ∈ L.supp, IsMultilinearOn B (f L B) := by
    intro L B hB
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (mem_supp.1 hB)
    simp only [f, hx, Option.elim]
    exact blockEvalSdiff_isMultilinearOn S (π x) (hg x) B
  have hsplit : ∀ L, E L ≠ 0 → IsPartition S (L.supp.filter fun B => B ⊆ S) ∧
      IsPartition Sᶜ (L.supp.filter fun B => ¬B ⊆ S) := by
    intro L hL
    obtain ⟨⟨J, hJS, hJ, hJc, -, -⟩, hP⟩ := hE L hL
    refine isPartition_filter_subset hP fun B hB => ?_
    by_cases hBS : B ⊆ S
    · exact Or.inl hBS
    refine Or.inr (disjoint_left.2 fun i hiB hiS => hBS ?_)
    by_cases hiJ : i ∈ J
    · rw [hP.eq_of_mem hB hJ hiB hiJ]; exact hJS
    · rw [hP.eq_of_mem hB hJc hiB (mem_sdiff.2 ⟨hiS, hiJ⟩)]; exact sdiff_subset
  refine ⟨fun L h => if E L = 0 then 0 else
      E L * ∏ B ∈ L.supp.filter (fun B => B ⊆ S), f L B h,
    fun L h => if E L = 0 then 0 else ∏ B ∈ L.supp.filter (fun B => ¬B ⊆ S), f L B h,
    fun L => ?_, fun L => ?_, fun h => Finset.sum_congr rfl fun L _ => ?_⟩
  · by_cases hL : E L = 0
    · exact IsMultilinearOn.zero.congr fun h => (ite_eq_left hL).symm
    · exact ((IsMultilinearOn.prod (hsplit L hL).1 fun B hB =>
        hf L B (mem_filter.1 hB).1).const_mul (E L)).congr fun h => (ite_eq_right hL).symm
  · by_cases hL : E L = 0
    · exact IsMultilinearOn.zero.congr fun h => (ite_eq_left hL).symm
    · exact (IsMultilinearOn.prod (hsplit L hL).2 fun B hB => hf L B (mem_filter.1 hB).1).congr
        fun h => (ite_eq_right hL).symm
  · by_cases hL : E L = 0
    · beta_reduce
      rw [ite_eq_left hL, zero_mul, hL, zero_mul]
    · beta_reduce
      rw [ite_eq_right hL, ite_eq_right hL, labelEvalSdiff_eq, mul_assoc,
        Finset.prod_filter_mul_prod_filter_not]

theorem exists_primitive_of_twoBlock {S : Finset (Fin d)} (hS : IsUpperSet (S : Set (Fin d)))
    {a b c : Fin d} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (haS : a ∈ S) (hbS : b ∈ S)
    (hcS : c ∈ S) {g : Λ → Form K V} {π : Λ → ℕ}
    (hg : ∀ x, IsMultilinearOn univ (g x).2 ∧
      IsSymmetricOn (univ.filter fun j : Fin (g x).1 => π x ≤ j.val) (g x).2)
    (E : Labelling Λ d → K) (hK : (2 : K) ≠ 0 ∨ Sᶜ.Nonempty)
    (hE0 : (2 : K) ≠ 0 → ∀ L, E L = 0)
    (hE : ∀ L, E L ≠ 0 → IsBalancedLabellingOn S L ∧ IsPartition univ L.supp)
    (hEinv : ∀ u : Equiv.Perm (Fin d), (∀ x, x ∉ S → u x = x) → ∀ L, u a = a → u b = b →
      E (L.permLabel u) = E L)
    (hE2 : ∀ L, E L + E (L.permLabel (Equiv.swap a b)) = 0)
    (hE3 : ∀ L, E L + E (L.permLabel (Equiv.swap a c * Equiv.swap a b)⁻¹) =
      E (L.permLabel (Equiv.swap b c))) :
    ∃ Y : (Fin d → V) → K, IsMultilinearOn univ Y ∧
      (∀ u : Equiv.Perm (Fin d), (∀ x, x ∉ S → u x = x) → u a = a → ∀ h, Y (h ∘ u) = Y h) ∧
      DecompOn Set.univ univ Y ((Fintype.card Λ + 1) ^ (2 ^ d)) ∧
      ∀ h, ∑ L, E L * labelEvalSdiff S g π L h = Y h - Y (h ∘ Equiv.swap a b) := by
  rcases hK with hK | hSc
  · refine ⟨fun _ => 0, IsMultilinearOn.zero, fun _ _ _ _ => rfl,
      DecompOn.zero.mono (Nat.zero_le _), fun h => ?_⟩
    simp [hE0 hK]
  obtain ⟨A, B, hA, hB, hAB⟩ := exists_split_labelEvalSdiff S π (fun x => (hg x).1) E hE
  obtain ⟨Y, hYm, hYi, hYd, hY⟩ := exists_invariant_coboundary hSc hab hac hbc haS hbS hcS
    (isPartialCocycleForm_sum_labelEvalSdiff hS haS hbS hcS (fun x => (hg x).2) E hEinv hE2 hE3)
    A B hA hB hAB
  refine ⟨Y, hYm, hYi, hYd.mono (le_of_eq ?_), hY⟩
  rw [Fintype.card_fun, Fintype.card_option, Fintype.card_finset, Fintype.card_fin]

end B0117
