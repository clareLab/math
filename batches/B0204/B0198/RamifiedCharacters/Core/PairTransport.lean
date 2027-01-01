module

public import B0198.RamifiedCharacters.Core.FirstPairsOn
public import B0198.RamifiedCharacters.Core.PairDeletion

@[expose] public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField B0198.RamifiedCharacters

section Transport

variable {β α : Type} [DecidableEq β] (U : Finset β) {p q : β} (hp : p ∉ U) (hq : q ∉ U)
  (hpq : p ≠ q)

theorem forall_insertPair_iff (t : (↥U → α) × α × α) (R : β → α → Prop) :
    (∀ x : ↥(insert p (insert q U)), R x.1 ((insertPairEquiv U hp hq hpq).symm t x)) ↔
      R p t.2.1 ∧ R q t.2.2 ∧ ∀ x : ↥U, R x.1 (t.1 x) := by
  constructor
  · intro h
    refine ⟨?_, ?_, fun x => ?_⟩
    · have h' := h ⟨p, Finset.mem_insert_self p _⟩
      rwa [insertPairEquiv_symm_apply_left] at h'
    · have h' := h ⟨q, Finset.mem_insert_of_mem (Finset.mem_insert_self q U)⟩
      rwa [insertPairEquiv_symm_apply_right] at h'
    · have h' := h ⟨x.1, mem_insert_insert_of_mem x.2⟩
      rwa [insertPairEquiv_symm_apply_of_mem] at h'
  · rintro ⟨h1, h2, h3⟩ ⟨y, hy⟩
    by_cases hyp : y = p
    · subst hyp
      rw [insertPairEquiv_symm_apply_left]
      exact h1
    · by_cases hyq : y = q
      · subst hyq
        rw [insertPairEquiv_symm_apply_right]
        exact h2
      · have hyU := mem_of_mem_insert_insert hy hyp hyq
        rw [insertPairEquiv_symm_apply_of_mem U hp hq hpq t ⟨y, hyU⟩]
        exact h3 ⟨y, hyU⟩

theorem exists_insertPair_iff (t : (↥U → α) × α × α) (R : β → α → Prop) :
    (∃ x : ↥(insert p (insert q U)), R x.1 ((insertPairEquiv U hp hq hpq).symm t x)) ↔
      R p t.2.1 ∨ R q t.2.2 ∨ ∃ x : ↥U, R x.1 (t.1 x) := by
  have h := forall_insertPair_iff U hp hq hpq t fun y a => ¬ R y a
  constructor
  · intro hx
    by_contra hc
    obtain ⟨x, hx⟩ := hx
    exact h.2 ⟨fun h1 => hc (Or.inl h1), fun h2 => hc (Or.inr (Or.inl h2)),
      fun y hy => hc (Or.inr (Or.inr ⟨y, hy⟩))⟩ x hx
  · intro hx
    by_contra hc
    obtain ⟨h1, h2, h3⟩ := h.1 fun x hR => hc ⟨x, hR⟩
    rcases hx with hx | hx | ⟨y, hy⟩
    · exact h1 hx
    · exact h2 hx
    · exact h3 y hy

theorem sum_insertPair {M : Type} [AddCommMonoid M] (t : (↥U → α) × α × α) (g : β → α → M) :
    ∑ x : ↥(insert p (insert q U)), g x.1 ((insertPairEquiv U hp hq hpq).symm t x) =
      g p t.2.1 + g q t.2.2 + ∑ x : ↥U, g x.1 (t.1 x) := by
  set m := (insertPairEquiv U hp hq hpq).symm t
  have hmp : m ⟨p, Finset.mem_insert_self p _⟩ = t.2.1 :=
    insertPairEquiv_symm_apply_left U hp hq hpq t
  have hmq : m ⟨q, Finset.mem_insert_of_mem (Finset.mem_insert_self q U)⟩ = t.2.2 :=
    insertPairEquiv_symm_apply_right U hp hq hpq t
  have hmx : ∀ x : ↥U, m ⟨x.1, mem_insert_insert_of_mem x.2⟩ = t.1 x :=
    insertPairEquiv_symm_apply_of_mem U hp hq hpq t
  have hpU : p ∉ insert q U := fun h => (Finset.mem_insert.1 h).elim hpq hp
  set G : β → M := fun y => if h : y ∈ insert p (insert q U) then g y (m ⟨y, h⟩) else 0
  have e1 : ∑ x : ↥(insert p (insert q U)), g x.1 (m x) =
      ∑ x : ↥(insert p (insert q U)), G x.1 :=
    Finset.sum_congr rfl fun x _ => (show G x.1 = g x.1 (m x) from dite_eq_left x.2).symm
  have e2 : ∑ x : ↥U, g x.1 (t.1 x) = ∑ x : ↥U, G x.1 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [show G x.1 = g x.1 (m ⟨x.1, mem_insert_insert_of_mem x.2⟩) from
      dite_eq_left (mem_insert_insert_of_mem x.2), hmx]
  rw [e1, e2, Finset.sum_coe_sort, Finset.sum_coe_sort, Finset.sum_insert hpU,
    Finset.sum_insert hq, ← add_assoc]
  congr 2
  · rw [show G p = g p (m ⟨p, Finset.mem_insert_self p _⟩) from
      dite_eq_left (Finset.mem_insert_self p _), hmp]
  · rw [show G q = g q (m ⟨q, Finset.mem_insert_of_mem (Finset.mem_insert_self q U)⟩) from
      dite_eq_left (Finset.mem_insert_of_mem (Finset.mem_insert_self q U)), hmq]

theorem sum_fun_insertPair {M : Type} [AddCommMonoid M] [Fintype α]
    (f : (↥(insert p (insert q U)) → α) → M) :
    ∑ m, f m = ∑ t : (↥U → α) × α × α, f ((insertPairEquiv U hp hq hpq).symm t) :=
  (Fintype.sum_equiv (insertPairEquiv U hp hq hpq).symm _ f fun _ => rfl).symm

end Transport

variable {D : Datum}

open scoped Classical in
theorem firstPairTerm_eq_sum_fun (d : LowDatum D) (X : ℕ) (P : Finset (PrimeIdeal D.F))
    (Q : Set (PrimeIdeal D.F)) (Dstar : ℝ) (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2)
    (p q : PrimeIdeal D.F) :
    firstPairTerm d X P Q Dstar zS p q =
      ∑ m : P → Residue D d.lattice 1 × ZMod 2, ∑ l : P → (Residue D d.lattice 1 →+ ZMod 2),
        if m ∈ fullLabelsOn d P Q zS ∧ l ∈ zeroExtendedDualTuples d P Q ∧
            IsFirstPair (cellLogLog X) (OffendingOn d X P Q Dstar m l) p q then
          (if ∑ x, l x (secondValueOn d zS x m) = 0 then (1 : ℝ) else -1) else 0 := by
  unfold firstPairTerm
  have e : (Set.toFinite (fullLabelsOn d P Q zS)).toFinset =
      Finset.univ.filter (· ∈ fullLabelsOn d P Q zS) := by
    ext m
    simp
  rw [e, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hm : m ∈ fullLabelsOn d P Q zS
  · rw [ite_eq_left hm, Finset.sum_filter]
    rw [← Finset.sum_subset (Finset.subset_univ (zeroExtendedDualTuples d P Q))]
    · refine Finset.sum_congr rfl fun l hl => ?_
      by_cases hf : IsFirstPair (cellLogLog X) (OffendingOn d X P Q Dstar m l) p q
      · rw [ite_eq_left hf, ite_eq_left (And.intro hm (And.intro hl hf))]
      · rw [ite_eq_right hf, ite_eq_right (fun h : _ ∧ _ ∧ _ => hf h.2.2)]
    · intro l _ hl
      rw [ite_eq_right (fun h : _ ∧ _ ∧ _ => hl h.2.1)]
  · rw [ite_eq_right hm]
    exact (Finset.sum_eq_zero fun l _ => ite_eq_right (fun h : _ ∧ _ ∧ _ => hm h.1)).symm

open scoped Classical in
theorem firstPairTerm_insertPair (d : LowDatum D) (X : ℕ) (U : Finset (PrimeIdeal D.F))
    {p q : PrimeIdeal D.F} (hp : p ∉ U) (hq : q ∉ U) (hpq : p ≠ q) (Q : Set (PrimeIdeal D.F))
    (Dstar : ℝ) (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2) :
    firstPairTerm d X (insert p (insert q U)) Q Dstar zS p q =
      ∑ t : (↥U → Residue D d.lattice 1 × ZMod 2) × (Residue D d.lattice 1 × ZMod 2) ×
          (Residue D d.lattice 1 × ZMod 2),
        ∑ t' : (↥U → (Residue D d.lattice 1 →+ ZMod 2)) × (Residue D d.lattice 1 →+ ZMod 2) ×
          (Residue D d.lattice 1 →+ ZMod 2),
        if (insertPairEquiv U hp hq hpq).symm t ∈ fullLabelsOn d (insert p (insert q U)) Q zS ∧
            (insertPairEquiv U hp hq hpq).symm t' ∈
              zeroExtendedDualTuples d (insert p (insert q U)) Q ∧
            IsFirstPair (cellLogLog X) (OffendingOn d X (insert p (insert q U)) Q Dstar
              ((insertPairEquiv U hp hq hpq).symm t)
              ((insertPairEquiv U hp hq hpq).symm t')) p q then
          (if ∑ x, (insertPairEquiv U hp hq hpq).symm t' x
              (secondValueOn d zS x ((insertPairEquiv U hp hq hpq).symm t)) = 0 then (1 : ℝ)
            else -1) else 0 := by
  rw [firstPairTerm_eq_sum_fun, sum_fun_insertPair U hp hq hpq]
  exact Finset.sum_congr rfl fun t _ => sum_fun_insertPair U hp hq hpq _

end B0198.Moment
