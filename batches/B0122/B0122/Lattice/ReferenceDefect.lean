module

public import B0122.Lattice.ReferenceEntropy

@[expose] public section

namespace B0122

open B0077 hiding ampliation Configuration

variable {L N : ℕ}

def lowerBondQubits (L N : ℕ) : Finset (Qubit (2 * N) (box L)) :=
  Finset.univ.filter fun x => IsBondQubit L N x ∧ lowerBond L x.1.1

theorem cutBonds_eq_filter (X : Finset Site) :
    cutBonds L N X = (lowerBondQubits L N).filter fun x =>
      (x.1.1 ∈ X ↔ pairedSite L x.1.1 ∉ X) := by
  ext x
  simp [cutBonds, lowerBondQubits, and_assoc]

theorem card_cutBonds (X : Finset Site) :
    ((cutBonds L N X).card : ℝ) = ∑ x ∈ lowerBondQubits L N,
      (if (x.1.1 ∈ X ↔ pairedSite L x.1.1 ∉ X) then 1 else 0 : ℝ) := by
  rw [cutBonds_eq_filter, Finset.card_filter]
  push_cast
  rfl

theorem region_cases {B C D : Finset Site} (hBC : Disjoint B C) (hBD : Disjoint B D)
    (hCD : Disjoint C D) (y : Site) :
    (y ∈ B ∧ y ∉ C ∧ y ∉ D) ∨ (y ∉ B ∧ y ∈ C ∧ y ∉ D) ∨ (y ∉ B ∧ y ∉ C ∧ y ∈ D) ∨
      (y ∉ B ∧ y ∉ C ∧ y ∉ D) := by
  have h1 : y ∈ B → y ∉ C := fun h => Finset.disjoint_left.mp hBC h
  have h2 : y ∈ B → y ∉ D := fun h => Finset.disjoint_left.mp hBD h
  have h3 : y ∈ C → y ∉ D := fun h => Finset.disjoint_left.mp hCD h
  tauto

theorem cut_combination_le {B C D : Finset Site} (hBC : Disjoint B C) (hBD : Disjoint B D)
    (hCD : Disjoint C D) (y y' : Site) :
    (if (y ∈ B ∪ C ↔ y' ∉ B ∪ C) then 1 else 0 : ℝ) +
        (if (y ∈ C ∪ D ↔ y' ∉ C ∪ D) then 1 else 0 : ℝ) -
        (if (y ∈ B ↔ y' ∉ B) then 1 else 0 : ℝ) - (if (y ∈ D ↔ y' ∉ D) then 1 else 0 : ℝ) ≤
      if (y ∈ C ∧ y' ∉ B ∪ C ∪ D) ∨ (y' ∈ C ∧ y ∉ B ∪ C ∪ D) then 2 else 0 := by
  rcases region_cases hBC hBD hCD y with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3⟩ <;>
    rcases region_cases hBC hBD hCD y' with ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩ |
      ⟨h4, h5, h6⟩ <;>
    simp [Finset.mem_union, h1, h2, h3, h4, h5, h6] <;> norm_num

theorem a1Defect_referenceVector (B C D : Finset Site) :
    a1Defect (referenceVector L N) B C D =
      ∑ x ∈ lowerBondQubits L N,
        ((if (x.1.1 ∈ B ∪ C ↔ pairedSite L x.1.1 ∉ B ∪ C) then 1 else 0 : ℝ) +
          (if (x.1.1 ∈ C ∪ D ↔ pairedSite L x.1.1 ∉ C ∪ D) then 1 else 0 : ℝ) -
          (if (x.1.1 ∈ B ↔ pairedSite L x.1.1 ∉ B) then 1 else 0 : ℝ) -
          (if (x.1.1 ∈ D ↔ pairedSite L x.1.1 ∉ D) then 1 else 0 : ℝ)) := by
  unfold a1Defect
  rw [siteEntropy_referenceVector, siteEntropy_referenceVector, siteEntropy_referenceVector,
    siteEntropy_referenceVector, card_cutBonds, card_cutBonds, card_cutBonds, card_cutBonds,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]

theorem a1Defect_referenceVector_le {B C D : Finset Site} (hBC : Disjoint B C)
    (hBD : Disjoint B D) (hCD : Disjoint C D) :
    a1Defect (referenceVector L N) B C D ≤
      2 * ((lowerBondQubits L N).filter fun x =>
        (x.1.1 ∈ C ∧ pairedSite L x.1.1 ∉ B ∪ C ∪ D) ∨
          (pairedSite L x.1.1 ∈ C ∧ x.1.1 ∉ B ∪ C ∪ D)).card := by
  rw [a1Defect_referenceVector, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => (cut_combination_le hBC hBD hCD _ _).trans ?_
  split_ifs <;> norm_num

theorem latticeDist_pairedSite (y : Site) : latticeDist y (pairedSite L y) = 1 := by
  unfold latticeDist pairedSite
  split_ifs <;> simp

theorem latticeDist_comm (x y : Site) : latticeDist x y = latticeDist y x := by
  unfold latticeDist
  rw [← Int.natAbs_neg (x.1 - y.1), ← Int.natAbs_neg (x.2 - y.2)]
  congr 2 <;> ring

theorem filter_crossing_eq_empty {B C D : Finset Site} {ℓ : ℝ} (hℓ : 2 ≤ ℓ)
    (hdist : ∀ x ∈ C, ∀ y ∈ box L \ (B ∪ C ∪ D), ℓ ≤ latticeDist x y) :
    ((lowerBondQubits L N).filter fun x =>
        (x.1.1 ∈ C ∧ pairedSite L x.1.1 ∉ B ∪ C ∪ D) ∨
          (pairedSite L x.1.1 ∈ C ∧ x.1.1 ∉ B ∪ C ∪ D)) = ∅ := by
  refine Finset.filter_eq_empty_iff.mpr fun x hx h => ?_
  have hb : IsBondQubit L N x := (Finset.mem_filter.mp hx).2.1
  have hp := pairedSite_mem hb
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := hdist _ h1 _ (Finset.mem_sdiff.mpr ⟨hp, h2⟩)
    rw [latticeDist_pairedSite] at this
    norm_num at this
    linarith
  · have := hdist _ h1 _ (Finset.mem_sdiff.mpr ⟨x.1.2, h2⟩)
    rw [latticeDist_comm, latticeDist_pairedSite] at this
    norm_num at this
    linarith

theorem card_filter_site_le (C : Finset Site) :
    ((lowerBondQubits L N).filter fun x => x.1.1 ∈ C).card ≤ C.card := by
  refine Finset.card_le_card_of_injOn (fun x => x.1.1) (fun x hx => ?_) ?_
  · exact (Finset.mem_filter.mp hx).2
  · intro x hx x' hx' h
    have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.1.1
    have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx').1).2.1.1
    exact Prod.ext (Subtype.ext h) (Fin.ext (h1.trans h2.symm))

theorem pairedSite_of_lowerBond (hL : 1 ≤ L) {y : Site} (hy : lowerBond L y) :
    pairedSite L y = (y.1, y.2 - 1) := by
  have hL' : (1 : ℤ) ≤ L := by exact_mod_cast hL
  have h : ¬ IsTopInner L y := by
    unfold IsTopInner
    unfold lowerBond at hy
    omega
  simp [pairedSite, h]

theorem card_filter_paired_le (C : Finset Site) :
    ((lowerBondQubits L N).filter fun x => pairedSite L x.1.1 ∈ C).card ≤ C.card := by
  refine Finset.card_le_card_of_injOn (fun x => pairedSite L x.1.1) (fun x hx => ?_) ?_
  · exact (Finset.mem_filter.mp hx).2
  · intro x hx x' hx' h
    have hm := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
    have hm' := (Finset.mem_filter.mp (Finset.mem_filter.mp hx').1).2
    have hL := one_le_of_mem_box x.1.2
    simp only at h
    rw [pairedSite_of_lowerBond hL hm.2, pairedSite_of_lowerBond hL hm'.2] at h
    have e1 : x.1.1 = x'.1.1 := by
      have := Prod.ext_iff.mp h
      exact Prod.ext this.1 (by linarith [this.2])
    exact Prod.ext (Subtype.ext e1) (Fin.ext (hm.1.1.trans hm'.1.1.symm))

theorem a1Defect_referenceVector_le_card {B C D : Finset Site} (hBC : Disjoint B C)
    (hBD : Disjoint B D) (hCD : Disjoint C D) :
    a1Defect (referenceVector L N) B C D ≤ 4 * C.card := by
  refine (a1Defect_referenceVector_le hBC hBD hCD).trans ?_
  have hsub : ((lowerBondQubits L N).filter fun x =>
        (x.1.1 ∈ C ∧ pairedSite L x.1.1 ∉ B ∪ C ∪ D) ∨
          (pairedSite L x.1.1 ∈ C ∧ x.1.1 ∉ B ∪ C ∪ D)) ⊆
      ((lowerBondQubits L N).filter fun x => x.1.1 ∈ C) ∪
        ((lowerBondQubits L N).filter fun x => pairedSite L x.1.1 ∈ C) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_union] at hx ⊢
    rcases hx.2 with h | h
    · exact Or.inl ⟨hx.1, h.1⟩
    · exact Or.inr ⟨hx.1, h.1⟩
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 := card_filter_site_le (L := L) (N := N) C
  have h3 := card_filter_paired_le (L := L) (N := N) C
  have h4 : ((lowerBondQubits L N).filter fun x =>
        (x.1.1 ∈ C ∧ pairedSite L x.1.1 ∉ B ∪ C ∪ D) ∨
          (pairedSite L x.1.1 ∈ C ∧ x.1.1 ∉ B ∪ C ∪ D)).card ≤ 2 * C.card := by omega
  have h5 : (((lowerBondQubits L N).filter fun x =>
        (x.1.1 ∈ C ∧ pairedSite L x.1.1 ∉ B ∪ C ∪ D) ∨
          (pairedSite L x.1.1 ∈ C ∧ x.1.1 ∉ B ∪ C ∪ D)).card : ℝ) ≤ 2 * C.card := by
    exact_mod_cast h4
  linarith

theorem a1Defect_referenceVector_le_exp {B C D : Finset Site} (hBC : Disjoint B C)
    (hBD : Disjoint B D) (hCD : Disjoint C D) {c ℓ : ℝ} (hc : 0 ≤ c) (_hℓ : 0 ≤ ℓ)
    (hdist : ∀ x ∈ C, ∀ y ∈ box L \ (B ∪ C ∪ D), ℓ ≤ latticeDist x y) :
    a1Defect (referenceVector L N) B C D ≤
      4 * Real.exp (2 * c) * C.card * Real.exp (-c * ℓ) := by
  by_cases h2 : 2 ≤ ℓ
  · have h := a1Defect_referenceVector_le (L := L) (N := N) hBC hBD hCD
    rw [filter_crossing_eq_empty h2 hdist, Finset.card_empty, Nat.cast_zero, mul_zero] at h
    have : 0 ≤ 4 * Real.exp (2 * c) * C.card * Real.exp (-c * ℓ) := by positivity
    linarith
  · have h := a1Defect_referenceVector_le_card (L := L) (N := N) hBC hBD hCD
    have he : 1 ≤ Real.exp (2 * c) * Real.exp (-c * ℓ) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    have hC : (0 : ℝ) ≤ C.card := Nat.cast_nonneg _
    nlinarith

end B0122
