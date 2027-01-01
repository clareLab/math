module

public import B0208.UnitaryOverlap.Moved
public import B0077.Spectral.Gram
public import B0077.Antisymmetric.State

@[expose] public section

namespace B0208

open Finset Matrix Equiv B0077

noncomputable def fixedValue (G : Matrix (Fin 2) (Fin 2) ℂ) (s : Fin 2) : ℂ :=
  (G 0 0 + (rademacherValue s : ℂ) * G 1 1) / 2

theorem norm_sq_fixedValue_add_le {G : Matrix (Fin 2) (Fin 2) ℂ}
    (hG : G ∈ unitaryGroup (Fin 2) ℂ) : ‖fixedValue G 0‖ ^ 2 + ‖fixedValue G 1‖ ^ 2 ≤ 1 := by
  have h0 : fixedValue G 0 = (G 0 0 + G 1 1) / 2 := by simp [fixedValue, rademacherValue]
  have h1 : fixedValue G 1 = (G 0 0 - G 1 1) / 2 := by
    simp [fixedValue, rademacherValue, sub_eq_add_neg]
  have hp := parallelogram_law_with_norm ℂ (G 0 0) (G 1 1)
  have ha := norm_apply_le_one_of_mem_unitaryGroup hG 0 0
  have hb := norm_apply_le_one_of_mem_unitaryGroup hG 1 1
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h0, h1, norm_div, norm_div, h2]
  nlinarith [norm_nonneg (G 0 0), norm_nonneg (G 1 1)]

theorem norm_fixedValue_le {G : Matrix (Fin 2) (Fin 2) ℂ} (hG : G ∈ unitaryGroup (Fin 2) ℂ)
    (s : Fin 2) : ‖fixedValue G s‖ ≤ 1 := by
  have h := norm_sq_fixedValue_add_le hG
  have h0 := sq_nonneg ‖fixedValue G 0‖
  have h1 := sq_nonneg ‖fixedValue G 1‖
  have hs : ‖fixedValue G s‖ ^ 2 ≤ 1 := by
    fin_cases s
    · simp only [Fin.zero_eta]
      linarith
    · simp only [Fin.mk_one]
      linarith
  nlinarith [norm_nonneg (fixedValue G s)]

variable {n r : ℕ}

def selectedSet (ι : Fin r × Fin r → Fin n) (σ : Perm (Fin r)) : Finset (Fin n) :=
  univ.image fun i => ι (i, σ i)

theorem mem_selectedSet {ι : Fin r × Fin r → Fin n} (hι : Function.Injective ι)
    (σ : Perm (Fin r)) (p : Fin r × Fin r) : ι p ∈ selectedSet ι σ ↔ σ p.1 = p.2 := by
  simp only [selectedSet, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    rw [← hι hi]
  · intro h
    exact ⟨p.1, by rw [h]⟩

theorem selectedSet_subset (ι : Fin r × Fin r → Fin n) (σ : Perm (Fin r)) :
    selectedSet ι σ ⊆ univ.image ι := by
  intro q hq
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hq
  exact Finset.mem_image_of_mem ι (Finset.mem_univ _)

theorem card_selectedSet_le (ι : Fin r × Fin r → Fin n) (σ : Perm (Fin r)) :
    (selectedSet ι σ).card ≤ r := by
  calc (selectedSet ι σ).card ≤ (univ : Finset (Fin r)).card := Finset.card_image_le
    _ = r := by simp

noncomputable def siteFactor (ι : Fin r × Fin r → Fin n) (π : Perm (Fin n))
    (G : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (T : Finset (Fin n)) (p : Fin r × Fin r)
    (c : Fin 2) : ℂ :=
  if ι p ∈ movedSet π then (if (ι p ∈ T ↔ c = 1) then 1 else 0) else fixedValue (G (ι p)) c

noncomputable def fixedSiteMatrix (ι : Fin r × Fin r → Fin n) (π : Perm (Fin n))
    (G : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (ξ : Fin r → Fin r → ℂ) (T : Finset (Fin n)) :
    Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun i k => ξ i k * ∏ j, siteFactor ι π G T (i, j) (if k = j then 1 else 0)

theorem sum_norm_sq_siteFactor_le (ι : Fin r × Fin r → Fin n) (π : Perm (Fin n))
    {G : Fin n → Matrix (Fin 2) (Fin 2) ℂ} (hG : ∀ q, G q ∈ unitaryGroup (Fin 2) ℂ)
    (T : Finset (Fin n)) (p : Fin r × Fin r) : ∑ c, ‖siteFactor ι π G T p c‖ ^ 2 ≤ 1 := by
  rw [Fin.sum_univ_two]
  by_cases hm : ι p ∈ movedSet π
  · by_cases hT : ι p ∈ T <;> simp [siteFactor, hm, hT]
  · simp only [siteFactor, hm, ↓reduceIte]
    exact norm_sq_fixedValue_add_le (hG _)

theorem norm_det_fixedSiteMatrix_le (ι : Fin r × Fin r → Fin n) (π : Perm (Fin n))
    {G : Fin n → Matrix (Fin 2) (Fin 2) ℂ} (hG : ∀ q, G q ∈ unitaryGroup (Fin 2) ℂ)
    {ξ : Fin r → Fin r → ℂ} (hξ : ∀ i k, ‖ξ i k‖ ≤ 1) (T : Finset (Fin n)) :
    ‖(fixedSiteMatrix ι π G ξ T).det‖ ≤ 1 := by
  have hrow : ∀ i, ∑ k, ‖fixedSiteMatrix ι π G ξ T i k‖ ^ 2 ≤ 1 := by
    intro i
    calc ∑ k, ‖fixedSiteMatrix ι π G ξ T i k‖ ^ 2 ≤ ∑ k, ∏ j,
          ‖siteFactor ι π G T (i, j) (if k = j then 1 else 0)‖ ^ 2 := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hx := hξ i k
          have hx0 := norm_nonneg (ξ i k)
          have h1 : ‖ξ i k‖ ^ 2 ≤ 1 := by nlinarith
          simp only [fixedSiteMatrix, Matrix.of_apply, norm_mul, mul_pow, norm_prod,
            Finset.prod_pow]
          exact mul_le_of_le_one_left (sq_nonneg _) h1
      _ ≤ ∏ j, ∑ c, ‖siteFactor ι π G T (i, j) c‖ ^ 2 :=
          sum_prod_indicator_le (fun j c => ‖siteFactor ι π G T (i, j) c‖ ^ 2)
            fun _ _ => sq_nonneg _
      _ ≤ 1 := prod_le_one_of_nonneg_of_le
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          fun j _ => sum_norm_sq_siteFactor_le ι π hG T (i, j)
  have h := (norm_det_sq_le_prod_sum_norm_sq (fixedSiteMatrix ι π G ξ T)).trans
    (prod_le_one_of_nonneg_of_le (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      fun i _ => hrow i)
  nlinarith [norm_nonneg (fixedSiteMatrix ι π G ξ T).det]

theorem indicator_eq_prod {ι : Fin r × Fin r → Fin n} (hι : Function.Injective ι)
    (π : Perm (Fin n)) (σ : Perm (Fin r)) {T : Finset (Fin n)}
    (hT : T ⊆ movedSet π ∩ univ.image ι) :
    (if movedSet π ∩ selectedSet ι σ = T then (1 : ℂ) else 0) =
      ∏ p, (if ι p ∈ movedSet π then (if (ι p ∈ T ↔ σ p.1 = p.2) then 1 else 0) else 1) := by
  by_cases h : movedSet π ∩ selectedSet ι σ = T
  · rw [ite_eq_left h]
    refine (Finset.prod_eq_one fun p _ => ?_).symm
    by_cases hm : ι p ∈ movedSet π
    · have : ι p ∈ T ↔ σ p.1 = p.2 := by
        rw [← h, Finset.mem_inter, mem_selectedSet hι]
        exact and_iff_right hm
      simp [hm, this]
    · simp [hm]
  · rw [ite_eq_right h]
    obtain ⟨q, hq⟩ : ∃ q, ¬ (q ∈ movedSet π ∩ selectedSet ι σ ↔ q ∈ T) := by
      by_contra hc
      exact h (Finset.ext fun q => not_not.mp (not_exists.mp hc q))
    have hqm : q ∈ movedSet π ∩ univ.image ι := by
      by_cases h1 : q ∈ T
      · exact hT h1
      · have h2 : q ∈ movedSet π ∩ selectedSet ι σ := by tauto
        rw [Finset.mem_inter] at h2 ⊢
        exact ⟨h2.1, selectedSet_subset ι σ h2.2⟩
    obtain ⟨hqm1, hqm2⟩ := Finset.mem_inter.mp hqm
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hqm2
    refine (Finset.prod_eq_zero (Finset.mem_univ p) ?_).symm
    have : ¬ (ι p ∈ T ↔ σ p.1 = p.2) := by
      rw [Finset.mem_inter, mem_selectedSet hι] at hq
      tauto
    simp [hqm1, this]

theorem siteFactor_ite (ι : Fin r × Fin r → Fin n) (π : Perm (Fin n))
    (G : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (T : Finset (Fin n)) (p : Fin r × Fin r) (b : Prop)
    [Decidable b] :
    siteFactor ι π G T p (if b then 1 else 0) =
      (if ι p ∈ movedSet π then (if (ι p ∈ T ↔ b) then 1 else 0) else 1) *
        (if ι p ∈ movedSet π then 1 else fixedValue (G (ι p)) (if b then 1 else 0)) := by
  have hb : ((if b then 1 else 0 : Fin 2) = 1) ↔ b := by
    by_cases h : b <;> simp [h]
  by_cases hm : ι p ∈ movedSet π
  · simp only [siteFactor, hm, ↓reduceIte, mul_one, hb]
  · simp only [siteFactor, hm, ↓reduceIte, one_mul]

theorem prod_fixedSiteMatrix_apply (ι : Fin r × Fin r → Fin n) (π : Perm (Fin n))
    (G : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (ξ : Fin r → Fin r → ℂ) (T : Finset (Fin n))
    (σ : Perm (Fin r)) :
    ∏ i, fixedSiteMatrix ι π G ξ T i (σ i) = (∏ i, ξ i (σ i)) *
      ((∏ p, (if ι p ∈ movedSet π then (if (ι p ∈ T ↔ σ p.1 = p.2) then 1 else 0) else 1)) *
        ∏ p, (if ι p ∈ movedSet π then 1 else
          fixedValue (G (ι p)) (if σ p.1 = p.2 then 1 else 0))) := by
  simp only [fixedSiteMatrix, Matrix.of_apply, Finset.prod_mul_distrib]
  congr 1
  rw [← Finset.prod_mul_distrib, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  exact siteFactor_ite ι π G T (i, j) (σ i = j)

theorem prod_fixedSiteMatrix_eq_zero {ι : Fin r × Fin r → Fin n} (hι : Function.Injective ι)
    (π : Perm (Fin n)) (G : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (ξ : Fin r → Fin r → ℂ)
    {T : Finset (Fin n)} (hT : T ⊆ movedSet π ∩ univ.image ι) (hcard : r < T.card)
    (σ : Perm (Fin r)) : ∏ i, fixedSiteMatrix ι π G ξ T i (σ i) = 0 := by
  rw [prod_fixedSiteMatrix_apply]
  obtain ⟨q, hqT, hqS⟩ : ∃ q ∈ T, q ∉ selectedSet ι σ := by
    by_contra hc
    have hsub : T ⊆ selectedSet ι σ := fun q hq => not_not.mp fun h => hc ⟨q, hq, h⟩
    have := (Finset.card_le_card hsub).trans (card_selectedSet_le ι σ)
    omega
  obtain ⟨hqm, hqi⟩ := Finset.mem_inter.mp (hT hqT)
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hqi
  have hz : ∏ p, (if ι p ∈ movedSet π then (if (ι p ∈ T ↔ σ p.1 = p.2) then (1 : ℂ) else 0)
      else 1) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ p) ?_
    have : ¬ (ι p ∈ T ↔ σ p.1 = p.2) := by
      rw [← mem_selectedSet hι]
      tauto
    simp [hqm, this]
  rw [hz, zero_mul, mul_zero]

end B0208
