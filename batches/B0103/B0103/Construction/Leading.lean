module

public import B0103.Construction.RootLiftData

@[expose] public section

namespace B0103

open Finset

variable {n p : ℕ} {e r : Fin n → ℕ} {R : ℕ}

def weightedSum (α : Fin n → ℕ) : ℕ := ∑ i : Fin n, (n - (i : ℕ)) * α i

theorem weighted_coordsAtDigit_le (hp : p.Prime) (he : Monotone e) (hr : r ∈ binomialIndices p e)
    (hR : 1 ≤ R) {α : Fin n → ℕ} (hα : (rootLiftData p e r R).InIndexSet p r α) {ℓ : ℕ}
    (hℓ : ℓ < univ.sup e) :
    ∑ i ∈ (rootLiftData p e r R).coordsAtDigit r ℓ, (n - (i : ℕ)) * α i ≤
      ∑ i ∈ (rootLiftData p e r R).coordsAtDigit r ℓ, (n - (i : ℕ)) * leadingExponent p e r R i ∧
    (∑ i ∈ (rootLiftData p e r R).coordsAtDigit r ℓ, (n - (i : ℕ)) * α i =
      ∑ i ∈ (rootLiftData p e r R).coordsAtDigit r ℓ, (n - (i : ℕ)) * leadingExponent p e r R i →
      ∀ i ∈ (rootLiftData p e r R).coordsAtDigit r ℓ, α i = leadingExponent p e r R i) := by
  set M := (rootLiftData p e r R).coordsAtDigit r ℓ with hM
  have hsum : ∑ i ∈ M, α i = ∑ i ∈ M, r i + rootLiftCount p e r R ℓ * liftWeight p ℓ :=
    hα.2.2 ℓ hℓ
  have hmem : ∀ i ∈ M, 0 < r i ∧ rootDigit p e r R i = ℓ := fun i hi =>
    (LiftData.mem_coordsAtDigit _).1 hi
  have hge : ∀ i ∈ M, r i ≤ α i := fun i hi =>
    le_of_reducedExponent_eq (hα.2.1 i (hmem i hi).1)
      (lt_mul_pow_rootDigit hp hr hR (hmem i hi).1)
  have hfix : ∀ i ∈ M, ¬ IsDigitMatched p e r R i → α i = r i := by
    intro i hi hne
    have h1 := log_le_rootDigit (R := R) hr (hmem i hi).1
    have h2 : Nat.log p (r i) < rootDigit p e r R i :=
      lt_of_le_of_ne h1 fun h => hne ⟨(hmem i hi).1, h⟩
    exact eq_of_reducedExponent_eq (hα.2.1 i (hmem i hi).1) (Nat.lt_pow_of_log_lt hp.one_lt h2)
  rcases Nat.eq_zero_or_pos (rootLiftCount p e r R ℓ) with h0 | hpos
  · rw [h0, zero_mul, add_zero] at hsum
    have hαr : ∀ i ∈ M, α i = r i := fun i hi =>
      ((Finset.sum_eq_sum_iff_of_le hge).1 hsum.symm i hi).symm
    have hlm : ∀ i ∈ M, leadingExponent p e r R i = r i := by
      intro i hi
      rw [leadingExponent, (hmem i hi).2, h0, zero_mul, ite_self, add_zero]
    have heq : ∀ i ∈ M, α i = leadingExponent p e r R i := fun i hi => by
      rw [hαr i hi, hlm i hi]
    exact ⟨le_of_eq (Finset.sum_congr rfl fun i hi => by rw [heq i hi]), fun _ => heq⟩
  · obtain ⟨i0, h0, hmin, -⟩ := exists_leastCoordOfDigit (R := R) he hr hpos
    have hi0 : i0 ∈ M := (LiftData.mem_coordsAtDigit _).2 ⟨h0.1.1, h0.2⟩
    have hlm : ∀ i ∈ M, leadingExponent p e r R i =
        r i + if i = i0 then rootLiftCount p e r R ℓ * liftWeight p ℓ else 0 := by
      intro i hi
      rw [leadingExponent, (hmem i hi).2]
      congr 1
      exact if_congr (isLeastCoordOfDigit_iff h0 hmin (hmem i hi).2) rfl rfl
    have hsplit : ∀ i ∈ M, α i = r i + (α i - r i) := fun i hi =>
      (Nat.add_sub_of_le (hge i hi)).symm
    have hδ : ∑ i ∈ M, (α i - r i) = rootLiftCount p e r R ℓ * liftWeight p ℓ := by
      have : ∑ i ∈ M, α i = ∑ i ∈ M, r i + ∑ i ∈ M, (α i - r i) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl hsplit
      omega
    have hwα : ∑ i ∈ M, (n - (i : ℕ)) * α i =
        ∑ i ∈ M, (n - (i : ℕ)) * r i + ∑ i ∈ M, (n - (i : ℕ)) * (α i - r i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i hi => by rw [← mul_add, ← hsplit i hi]
    have hwlm : ∑ i ∈ M, (n - (i : ℕ)) * leadingExponent p e r R i =
        ∑ i ∈ M, (n - (i : ℕ)) * r i +
          (n - (i0 : ℕ)) * (rootLiftCount p e r R ℓ * liftWeight p ℓ) := by
      have h : ∀ i ∈ M, (n - (i : ℕ)) * leadingExponent p e r R i = (n - (i : ℕ)) * r i +
          if i = i0 then (n - (i0 : ℕ)) * (rootLiftCount p e r R ℓ * liftWeight p ℓ) else 0 := by
        intro i hi
        rw [hlm i hi, mul_add]
        congr 1
        split_ifs with h
        · rw [h]
        · rw [mul_zero]
      rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left hi0]
    have hterm : ∀ i ∈ M, (n - (i : ℕ)) * (α i - r i) ≤ (n - (i0 : ℕ)) * (α i - r i) := by
      intro i hi
      by_cases hel : IsDigitMatched p e r R i
      · have hle : (i0 : ℕ) ≤ i := hmin i hel (hmem i hi).2
        exact Nat.mul_le_mul_right _ (by omega)
      · rw [hfix i hi hel, Nat.sub_self, mul_zero, mul_zero]
    have hU : ∑ i ∈ M, (n - (i0 : ℕ)) * (α i - r i) =
        (n - (i0 : ℕ)) * (rootLiftCount p e r R ℓ * liftWeight p ℓ) := by
      rw [← Finset.mul_sum, hδ]
    have hle := Finset.sum_le_sum hterm
    refine ⟨by rw [hwα, hwlm]; omega, fun heq => ?_⟩
    have hTU := (Finset.sum_eq_sum_iff_of_le hterm).1 (by rw [hwα, hwlm] at heq; omega)
    have hoff : ∀ i ∈ M, i ≠ i0 → α i = leadingExponent p e r R i := by
      intro i hi hne
      rw [hlm i hi, ite_eq_right hne, add_zero]
      by_cases hel : IsDigitMatched p e r R i
      · have hle : (i0 : ℕ) ≤ i := hmin i hel (hmem i hi).2
        have hne' : (i0 : ℕ) ≠ i := fun h => hne (Fin.ext h).symm
        have hlt := i.isLt
        by_contra hne2
        have hpos' : 0 < α i - r i := by
          have := hge i hi
          omega
        have := Nat.eq_of_mul_eq_mul_right hpos' (hTU i hi)
        omega
      · exact hfix i hi hel
    have hlmsum : ∑ i ∈ M, leadingExponent p e r R i =
        ∑ i ∈ M, r i + rootLiftCount p e r R ℓ * liftWeight p ℓ := by
      rw [Finset.sum_congr rfl hlm, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left hi0]
    have herase : ∑ i ∈ M.erase i0, α i = ∑ i ∈ M.erase i0, leadingExponent p e r R i :=
      Finset.sum_congr rfl fun i hi =>
        hoff i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
    have h1 := Finset.add_sum_erase M α hi0
    have h2 := Finset.add_sum_erase M (leadingExponent p e r R) hi0
    intro i hi
    by_cases hii : i = i0
    · rw [hii]
      omega
    · exact hoff i hi hii

theorem weightedSum_le (hp : p.Prime) (he : Monotone e) (hr : r ∈ binomialIndices p e)
    (hR : 1 ≤ R) {α : Fin n → ℕ} (hα : (rootLiftData p e r R).InIndexSet p r α) :
    weightedSum α ≤ weightedSum (leadingExponent p e r R) ∧
      (weightedSum α = weightedSum (leadingExponent p e r R) → α = leadingExponent p e r R) := by
  have hD := rootLiftData_admissible hp hr hR
  have hA : weightedSum α = ∑ ℓ ∈ range (rootLiftData p e r R).digitBound,
      ∑ i ∈ (rootLiftData p e r R).coordsAtDigit r ℓ, (n - (i : ℕ)) * α i := by
    rw [weightedSum, sum_eq_sum_coordSupport (r := r) (fun i => (n - (i : ℕ)) * α i)
      (fun i hi => by simp [hα.1 i hi]), LiftData.sum_fiberwise_coordsAtDigit hD]
  have hB : weightedSum (leadingExponent p e r R) = ∑ ℓ ∈ range (rootLiftData p e r R).digitBound,
      ∑ i ∈ (rootLiftData p e r R).coordsAtDigit r ℓ,
        (n - (i : ℕ)) * leadingExponent p e r R i := by
    rw [weightedSum, sum_eq_sum_coordSupport (r := r)
      (fun i => (n - (i : ℕ)) * leadingExponent p e r R i)
      (fun i hi => by simp [leadingExponent_eq_zero (p := p) (e := e) (R := R) hi]),
      LiftData.sum_fiberwise_coordsAtDigit hD]
  have hlev : ∀ ℓ ∈ range (rootLiftData p e r R).digitBound, _ := fun ℓ hℓ =>
    weighted_coordsAtDigit_le hp he hr hR hα (Finset.mem_range.1 hℓ)
  refine ⟨by rw [hA, hB]; exact Finset.sum_le_sum fun ℓ hℓ => (hlev ℓ hℓ).1, fun heq => ?_⟩
  rw [hA, hB] at heq
  have hper := (Finset.sum_eq_sum_iff_of_le fun ℓ hℓ => (hlev ℓ hℓ).1).1 heq
  funext i
  by_cases hi : r i = 0
  · rw [hα.1 i hi, leadingExponent_eq_zero hi]
  · have hri : 0 < r i := Nat.pos_of_ne_zero hi
    have hℓ : rootDigit p e r R i ∈ range (rootLiftData p e r R).digitBound :=
      Finset.mem_range.2 (hD.digit_lt_digitBound i hri)
    exact (hlev _ hℓ).2 (hper _ hℓ) i ((LiftData.mem_coordsAtDigit _).2 ⟨hri, rfl⟩)

theorem rootLiftCount_eq_of_pos (hp : p.Prime) (he : Monotone e) {r' : Fin n → ℕ} {R' : ℕ}
    (hr : r ∈ binomialIndices p e) (hr' : r' ∈ binomialIndices p e) (hR : 1 ≤ R)
    (hR' : 1 ≤ R') (hlm : leadingExponent p e r R = leadingExponent p e r' R') {ℓ : ℕ}
    (hstart : rootStartExponent p e r R ℓ = rootStartExponent p e r' R' ℓ)
    (hpos : 0 < rootLiftCount p e r R ℓ) :
    rootLiftCount p e r' R' ℓ = rootLiftCount p e r R ℓ := by
  obtain ⟨i0, h0, hmin, he0⟩ := exists_leastCoordOfDigit (R := R) he hr hpos
  have hlead : IsLeastCoordOfDigit p e r R i0 := (isLeastCoordOfDigit_iff h0 hmin h0.2).2 rfl
  have hval : leadingExponent p e r R i0 = r i0 + rootLiftCount p e r R ℓ * liftWeight p ℓ := by
    rw [leadingExponent, ite_eq_left hlead, h0.2]
  have hri0 := h0.1.1
  have hlev' : rootDigit p e r' R' i0 = ℓ := by
    have := rootStartExponent_mono (p := p) (e := e) (r := r') (R := R') (show ℓ ≤ ℓ + 1 by omega)
    exact rootDigit_eq (by omega) (by omega)
  have hlmi := congrFun hlm i0
  have hr'0 : 0 < r' i0 := by
    by_contra h
    have h' : r' i0 = 0 := by omega
    rw [leadingExponent_eq_zero h', hval] at hlmi
    omega
  have h1 := reducedExponent_leadingExponent (R := R) hp hr hR hri0
  have h2 := reducedExponent_leadingExponent (R := R') hp hr' hR' hr'0
  rw [h0.2] at h1
  rw [hlev', ← hlmi] at h2
  have hreq : r' i0 = r i0 := h2.symm.trans h1
  have hw : 0 < liftWeight p ℓ :=
    Nat.mul_pos (by have := hp.two_le; omega) (pow_pos hp.pos ℓ)
  rw [hval, leadingExponent, hlev', hreq] at hlmi
  split_ifs at hlmi with hl'
  · exact Nat.eq_of_mul_eq_mul_right hw (by omega)
  · have : 0 < rootLiftCount p e r R ℓ * liftWeight p ℓ := Nat.mul_pos hpos hw
    omega

theorem rootLiftCount_eq (hp : p.Prime) (he : Monotone e) {r' : Fin n → ℕ} {R' : ℕ}
    (hr : r ∈ binomialIndices p e) (hr' : r' ∈ binomialIndices p e) (hR : 1 ≤ R)
    (hR' : 1 ≤ R') (hc : initialLayer p e r R = initialLayer p e r' R')
    (hlm : leadingExponent p e r R = leadingExponent p e r' R') (ℓ : ℕ) :
    rootLiftCount p e r R ℓ = rootLiftCount p e r' R' ℓ := by
  refine Nat.strong_induction_on ℓ fun ℓ ih => ?_
  have hstart : rootStartExponent p e r R ℓ = rootStartExponent p e r' R' ℓ := by
    rw [rootStartExponent, rootStartExponent, hc,
      Finset.sum_congr rfl fun j hj => ih j (Finset.mem_range.1 hj)]
  rcases Nat.eq_zero_or_pos (rootLiftCount p e r R ℓ) with h0 | hpos
  · rcases Nat.eq_zero_or_pos (rootLiftCount p e r' R' ℓ) with h0' | hpos'
    · rw [h0, h0']
    · exact (rootLiftCount_eq_of_pos hp he hr' hr hR' hR hlm.symm hstart.symm hpos')
  · exact (rootLiftCount_eq_of_pos hp he hr hr' hR hR' hlm hstart hpos).symm

theorem eq_of_leadingExponent_eq (hp : p.Prime) (he : Monotone e) {r' : Fin n → ℕ} {R' : ℕ}
    (hr : r ∈ binomialIndices p e) (hr' : r' ∈ binomialIndices p e) (hR : 1 ≤ R)
    (hR' : 1 ≤ R') (hc : initialLayer p e r R = initialLayer p e r' R')
    (hlm : leadingExponent p e r R = leadingExponent p e r' R') : r = r' ∧ R = R' := by
  have hh := rootLiftCount_eq hp he hr hr' hR hR' hc hlm
  have hstart : ∀ ℓ, rootStartExponent p e r R ℓ = rootStartExponent p e r' R' ℓ := fun ℓ => by
    rw [rootStartExponent, rootStartExponent, hc, Finset.sum_congr rfl fun j _ => hh j]
  have hdigit : ∀ i, rootDigit p e r R i = rootDigit p e r' R' i := fun i => by
    unfold rootDigit
    simp only [hstart]
  refine ⟨funext fun i => ?_, ?_⟩
  · by_cases hi : r i = 0
    · have h1 := congrFun hlm i
      rw [leadingExponent_eq_zero hi] at h1
      have : r' i ≤ leadingExponent p e r' R' i := Nat.le_add_right _ _
      omega
    · have hri : 0 < r i := Nat.pos_of_ne_zero hi
      by_cases hi' : r' i = 0
      · have h1 := congrFun hlm i
        rw [leadingExponent_eq_zero hi'] at h1
        have : r i ≤ leadingExponent p e r R i := Nat.le_add_right _ _
        omega
      · have h1 := reducedExponent_leadingExponent (R := R) hp hr hR hri
        have h2 := reducedExponent_leadingExponent (R := R') hp hr' hR'
          (Nat.pos_of_ne_zero hi')
        rw [hdigit i, congrFun hlm i] at h1
        exact h1.symm.trans h2
  · calc R = rootStartExponent p e r R (univ.sup e) := (rootStartExponent_sup hr).symm
      _ = rootStartExponent p e r' R' (univ.sup e) := hstart _
      _ = R' := rootStartExponent_sup hr'

end B0103
