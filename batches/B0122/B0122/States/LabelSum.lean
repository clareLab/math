module

public import B0122.States.Branches

@[expose] public section

namespace B0122

open B0077 hiding ampliation
open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}

theorem pi_single_one_ne_zero (j : Fin M) : (Pi.single j 1 : Fin M → Fin 2) ≠ 0 := by
  intro h
  have := congrFun h j
  simp at this

theorem pi_single_one_eq_iff (j k : Fin M) :
    (Pi.single j 1 : Fin M → Fin 2) = Pi.single k 1 ↔ j = k := by
  constructor
  · intro h
    by_contra hjk
    have := congrFun h j
    simp [hjk] at this
  · rintro rfl
    rfl

noncomputable def labelTerm (R : (ι → Fin 2) → ℂ) (B : Fin M → (ι → Fin 2) → ℂ)
    (r : Fin M → Fin 2) : (ι → Fin 2) → ℂ :=
  (if r = 0 then R else 0) + ∑ j, if r = Pi.single j 1 then B j else 0

variable (R : (ι → Fin 2) → ℂ) (B : Fin M → (ι → Fin 2) → ℂ)

omit [Fintype ι] [DecidableEq ι] in
theorem labelTerm_zero : labelTerm R B 0 = R := by
  simp [labelTerm, fun j => (pi_single_one_ne_zero (M := M) j).symm]

omit [Fintype ι] [DecidableEq ι] in
theorem labelTerm_single (j : Fin M) : labelTerm R B (Pi.single j 1) = B j := by
  simp [labelTerm, pi_single_one_ne_zero j, pi_single_one_eq_iff]

omit [Fintype ι] [DecidableEq ι] in
theorem labelTerm_other {r : Fin M → Fin 2} (h0 : r ≠ 0) (h1 : ∀ j, r ≠ Pi.single j 1) :
    labelTerm R B r = 0 := by
  simp [labelTerm, h0, h1]

omit [Fintype ι] [DecidableEq ι] in
theorem sum_labelTerm : ∑ r, labelTerm R B r = R + ∑ j, B j := by
  simp only [labelTerm, Finset.sum_add_distrib]
  congr 1
  · simp
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp

omit [Fintype ι] [DecidableEq ι] in
theorem sum_apply_labelTerm {β : Type*} [AddCommMonoid β] (Φ : ((ι → Fin 2) → ℂ) → β)
    (hΦ : Φ 0 = 0) :
    ∑ r, Φ (labelTerm R B r) = Φ R + ∑ j, Φ (B j) := by
  have key : ∀ r, Φ (labelTerm R B r) =
      (if r = 0 then Φ R else 0) + ∑ j, if r = Pi.single j 1 then Φ (B j) else 0 := by
    intro r
    by_cases h0 : r = 0
    · subst h0
      simp [labelTerm_zero, fun j => (pi_single_one_ne_zero (M := M) j).symm]
    by_cases h1 : ∃ j, r = Pi.single j 1
    · obtain ⟨j, rfl⟩ := h1
      simp [labelTerm_single, pi_single_one_ne_zero j, pi_single_one_eq_iff]
    · push Not at h1
      rw [labelTerm_other R B h0 h1, hΦ]
      simp [h0, h1]
  simp only [key, Finset.sum_add_distrib]
  congr 1
  · simp
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp

variable {R B}

omit [Fintype ι] [DecidableEq ι] in
theorem labelTerm_support {rA rC : (ι → Fin 2) → (Fin M → Fin 2)}
    (hR : ∀ c, R c ≠ 0 → rA c = 0 ∧ rC c = 0)
    (hB : ∀ j c, B j c ≠ 0 → rA c = Pi.single j 1 ∧ rC c = Pi.single j 1)
    (r : Fin M → Fin 2) (c : ι → Fin 2) (h : labelTerm R B r c ≠ 0) :
    rA c = r ∧ rC c = r := by
  by_cases h0 : r = 0
  · subst h0
    rw [labelTerm_zero] at h
    exact hR c h
  by_cases h1 : ∃ j, r = Pi.single j 1
  · obtain ⟨j, rfl⟩ := h1
    rw [labelTerm_single] at h
    exact hB j c h
  · push Not at h1
    rw [labelTerm_other R B h0 h1] at h
    exact absurd rfl h

theorem replicaOverlap_zero (S T : Finset ι) (a b : ℝ) :
    replicaOverlap (0 : (ι → Fin 2) → ℂ) S T a b = 0 := by
  simp [replicaOverlap]

theorem replicaOverlap_add_sum {S T : Finset ι} {rA rC : (ι → Fin 2) → (Fin M → Fin 2)}
    (hAS : ∀ c c' : ι → Fin 2, (∀ i, i ∈ S → c i = c' i) → rA c = rA c')
    (hAT : ∀ c c' : ι → Fin 2, (∀ i, i ∉ T → c i = c' i) → rA c = rA c')
    (hCT : ∀ c c' : ι → Fin 2, (∀ i, i ∈ T → c i = c' i) → rC c = rC c')
    (hCS : ∀ c c' : ι → Fin 2, (∀ i, i ∉ S → c i = c' i) → rC c = rC c')
    (hR : ∀ c, R c ≠ 0 → rA c = 0 ∧ rC c = 0)
    (hB : ∀ j c, B j c ≠ 0 → rA c = Pi.single j 1 ∧ rC c = Pi.single j 1)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    replicaOverlap (R + ∑ j, B j) S T a b =
      replicaOverlap R S T a b + ∑ j, replicaOverlap (B j) S T a b := by
  rw [← sum_labelTerm R B, replicaOverlap_sum hAS hAT hCT hCS (labelTerm R B)
    (fun r c h => labelTerm_support hR hB r c h) ha hb]
  exact sum_apply_labelTerm R B (fun v => replicaOverlap v S T a b) (replicaOverlap_zero S T a b)

theorem star_add_sum_dotProduct {rA : (ι → Fin 2) → (Fin M → Fin 2)}
    (hR : ∀ c, R c ≠ 0 → rA c = 0) (hB : ∀ j c, B j c ≠ 0 → rA c = Pi.single j 1) :
    star (R + ∑ j, B j) ⬝ᵥ (R + ∑ j, B j) = star R ⬝ᵥ R + ∑ j, star (B j) ⬝ᵥ B j := by
  have hs : ∀ r c, labelTerm R B r c ≠ 0 → rA c = r := fun r c h =>
    (labelTerm_support (rC := rA) (fun c h => ⟨hR c h, hR c h⟩)
      (fun j c h => ⟨hB j c h, hB j c h⟩) r c h).1
  rw [← sum_labelTerm R B, star_sum_dotProduct_sum_of_support _ _ hs hs]
  exact sum_apply_labelTerm R B (fun v => star v ⬝ᵥ v) (by simp)

theorem star_dotProduct_sum_eq_zero {rA : (ι → Fin 2) → (Fin M → Fin 2)}
    (hR : ∀ c, R c ≠ 0 → rA c = 0) (hB : ∀ j c, B j c ≠ 0 → rA c = Pi.single j 1) :
    star R ⬝ᵥ ∑ j, B j = 0 := by
  unfold dotProduct
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases hc : R c = 0
  · simp [hc]
  · have h0 := hR c hc
    have : (∑ j, B j) c = 0 := by
      rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_contra h
      exact pi_single_one_ne_zero j ((hB j c h).symm.trans h0)
    simp [this]

end B0122
