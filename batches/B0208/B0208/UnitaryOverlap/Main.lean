module

public import B0208.UnitaryOverlap.Determinant
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

namespace B0208

open Finset Matrix Equiv B0077

variable {n r : ℕ}

def fixedSet (π : Perm (Fin n)) : Finset (Fin n) := univ.filter fun q => π q = q

theorem prod_movedSet_mul_prod_fixedSet (π : Perm (Fin n)) (f : Fin n → ℂ) :
    (∏ q ∈ movedSet π, f q) * ∏ q ∈ fixedSet π, f q = ∏ q, f q := by
  have h := Finset.prod_filter_mul_prod_filter_not (univ : Finset (Fin n)) (fun q => π q ≠ q) f
  simp only [not_not] at h
  exact h

noncomputable def overlapSum (π : Perm (Fin n)) (G : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (S : Finset (Fin n)) : ℂ :=
  ∑ y : Fin n → Fin 2,
    ∏ q, (G q (y q) (y (π q)) * if q ∈ S then (rademacherValue (y q) : ℂ) else 1)

theorem movedProduct_update (π : Perm (Fin n)) (G : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    {q₀ : Fin n} (hq₀ : q₀ ∈ fixedSet π) (y : Fin n → Fin 2) (a : Fin 2) :
    movedProduct π G (Function.update y q₀ a) = movedProduct π G y := by
  unfold movedProduct
  have hq0 : π q₀ = q₀ := (Finset.mem_filter.mp hq₀).2
  refine Finset.prod_congr rfl fun q hq => ?_
  have h1 : q ≠ q₀ := fun h => mem_movedSet_iff.mp hq (h ▸ hq0)
  have h2 : π q ≠ q₀ := fun h => h1 (π.injective (h.trans hq0.symm))
  rw [Function.update_of_ne h1, Function.update_of_ne h2]

theorem walshCharacter_update (T : Finset (Fin n)) {q₀ : Fin n} (hq : q₀ ∉ T)
    (y : Fin n → Fin 2) (a : Fin 2) :
    walshCharacter T (Function.update y q₀ a) = walshCharacter T y :=
  Finset.prod_congr rfl fun q hqT => by
    rw [Function.update_of_ne (by rintro rfl; exact hq hqT)]

theorem overlapSum_eq (π : Perm (Fin n)) (G : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (S : Finset (Fin n)) : overlapSum π G S =
      (∑ y, movedProduct π G y * (walshCharacter (movedSet π ∩ S) y : ℂ)) *
        ∏ q ∈ fixedSet π, fixedValue (G q) (if q ∈ S then 1 else 0) := by
  have hsplit : ∀ y : Fin n → Fin 2,
      ∏ q, (G q (y q) (y (π q)) * if q ∈ S then (rademacherValue (y q) : ℂ) else 1) =
        (movedProduct π G y * (walshCharacter (movedSet π ∩ S) y : ℂ)) *
          ∏ q ∈ fixedSet π, (G q (y q) (y q) *
            if q ∈ S then (rademacherValue (y q) : ℂ) else 1) := by
    intro y
    rw [← prod_movedSet_mul_prod_fixedSet π]
    congr 1
    · rw [Finset.prod_mul_distrib, movedProduct, walshCharacter, Complex.ofReal_prod,
        Finset.prod_ite_mem]
    · refine Finset.prod_congr rfl fun q hq => ?_
      rw [(Finset.mem_filter.mp hq).2]
  have hfix : ∀ q ∈ fixedSet π,
      ((fun q a => G q a a * if q ∈ S then (rademacherValue a : ℂ) else 1) q 0 +
        (fun q a => G q a a * if q ∈ S then (rademacherValue a : ℂ) else 1) q 1) / 2 =
        fixedValue (G q) (if q ∈ S then 1 else 0) := by
    intro q _
    by_cases hS : q ∈ S <;> simp [hS, fixedValue, rademacherValue]
  rw [overlapSum]
  simp only [hsplit]
  rw [sum_mul_prod_eq (fixedSet π) _ ?_
    (fun q a => G q a a * if q ∈ S then (rademacherValue a : ℂ) else 1),
    Finset.prod_congr rfl hfix]
  intro y q hq a
  have hqS : q ∉ movedSet π ∩ S := fun h =>
    mem_movedSet_iff.mp (Finset.mem_inter.mp h).1 (Finset.mem_filter.mp hq).2
  rw [movedProduct_update π G hq, walshCharacter_update _ hqS]

theorem prod_fixedSet_fixedValue {ι : Fin r × Fin r → Fin n} (hι : Function.Injective ι)
    (π : Perm (Fin n)) (G : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (σ : Perm (Fin r)) :
    ∏ q ∈ fixedSet π, fixedValue (G q) (if q ∈ selectedSet ι σ then 1 else 0) =
      (∏ q ∈ fixedSet π \ univ.image ι, fixedValue (G q) 0) *
        ∏ p, (if ι p ∈ movedSet π then 1 else
          fixedValue (G (ι p)) (if σ p.1 = p.2 then 1 else 0)) := by
  rw [← Finset.prod_sdiff (Finset.inter_subset_right :
    univ.image ι ∩ fixedSet π ⊆ fixedSet π)]
  have hs : fixedSet π \ (univ.image ι ∩ fixedSet π) = fixedSet π \ univ.image ι := by
    ext q
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  rw [hs]
  congr 1
  · refine Finset.prod_congr rfl fun q hq => ?_
    have hqS : q ∉ selectedSet ι σ := fun h =>
      (Finset.mem_sdiff.mp hq).2 (selectedSet_subset ι σ h)
    rw [ite_eq_right hqS]
  · rw [← Finset.prod_ite_mem, Finset.prod_image fun x _ y _ h => hι h]
    refine Finset.prod_congr rfl fun p _ => ?_
    by_cases hm : ι p ∈ movedSet π
    · have : ι p ∉ fixedSet π := fun h => mem_movedSet_iff.mp hm (Finset.mem_filter.mp h).2
      simp only [this, hm, ↓reduceIte]
    · have : ι p ∈ fixedSet π := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, not_not.mp fun h => hm (mem_movedSet_iff.mpr h)⟩
      simp only [this, hm, ↓reduceIte, mem_selectedSet hι]

theorem sum_mul_walshCharacter_eq (h : (Fin n → Fin 2) → ℂ) (T : Finset (Fin n)) :
    ∑ y, h y * (walshCharacter T y : ℂ) = 2 ^ n * walshCoefficient h T := by
  rw [walshCoefficient, Fintype.card_fin]
  field_simp

theorem prod_mul_overlapSum_eq {ι : Fin r × Fin r → Fin n} (hι : Function.Injective ι)
    (π : Perm (Fin n)) (G : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (ξ : Fin r → Fin r → ℂ)
    (σ : Perm (Fin r)) :
    (∏ i, ξ i (σ i)) * overlapSum π G (selectedSet ι σ) =
      2 ^ n * ((∏ q ∈ fixedSet π \ univ.image ι, fixedValue (G q) 0) *
        ∑ T ∈ (movedSet π ∩ univ.image ι).powerset,
          walshCoefficient (movedProduct π G) T * ∏ i, fixedSiteMatrix ι π G ξ T i (σ i)) := by
  have hmem : movedSet π ∩ selectedSet ι σ ∈ (movedSet π ∩ univ.image ι).powerset :=
    Finset.mem_powerset.mpr (Finset.inter_subset_inter (subset_refl _) (selectedSet_subset ι σ))
  have hsum : walshCoefficient (movedProduct π G) (movedSet π ∩ selectedSet ι σ) =
      ∑ T ∈ (movedSet π ∩ univ.image ι).powerset, walshCoefficient (movedProduct π G) T *
        (if movedSet π ∩ selectedSet ι σ = T then 1 else 0) := by
    rw [Finset.sum_eq_single (movedSet π ∩ selectedSet ι σ)
      (fun T _ hT => by rw [ite_eq_right (Ne.symm hT), mul_zero]) (fun h => absurd hmem h),
      ite_eq_left rfl, mul_one]
  have hind : ∀ T ∈ (movedSet π ∩ univ.image ι).powerset,
      walshCoefficient (movedProduct π G) T *
        (if movedSet π ∩ selectedSet ι σ = T then 1 else 0) =
      walshCoefficient (movedProduct π G) T * ∏ p, (if ι p ∈ movedSet π then
        (if (ι p ∈ T ↔ σ p.1 = p.2) then 1 else 0) else 1) := fun T hT => by
    rw [indicator_eq_prod hι π σ (Finset.mem_powerset.mp hT)]
  rw [overlapSum_eq, sum_mul_walshCharacter_eq, hsum, Finset.sum_congr rfl hind,
    prod_fixedSet_fixedValue hι]
  simp only [prod_fixedSiteMatrix_apply, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun T _ => by ring

theorem det_fixedSiteMatrix_eq (ι : Fin r × Fin r → Fin n) (π : Perm (Fin n))
    (G : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (ξ : Fin r → Fin r → ℂ) (T : Finset (Fin n)) :
    (fixedSiteMatrix ι π G ξ T).det =
      ∑ σ : Perm (Fin r), ((Perm.sign σ : ℤ) : ℂ) * ∏ i, fixedSiteMatrix ι π G ξ T i (σ i) := by
  rw [← det_transpose, det_apply']
  rfl

theorem sum_sign_mul_overlapSum_eq {ι : Fin r × Fin r → Fin n} (hι : Function.Injective ι)
    (π : Perm (Fin n)) (G : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (ξ : Fin r → Fin r → ℂ) :
    ∑ σ : Perm (Fin r), ((Perm.sign σ : ℤ) : ℂ) *
        ((∏ i, ξ i (σ i)) * overlapSum π G (selectedSet ι σ)) =
      2 ^ n * ((∏ q ∈ fixedSet π \ univ.image ι, fixedValue (G q) 0) *
        ∑ T ∈ (movedSet π ∩ univ.image ι).powerset,
          walshCoefficient (movedProduct π G) T * (fixedSiteMatrix ι π G ξ T).det) := by
  simp only [prod_mul_overlapSum_eq hι, det_fixedSiteMatrix_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun σ _ => by ring

theorem sum_sq_walshCoefficient_movedProduct_le (π : Perm (Fin n))
    {G : Fin n → Matrix (Fin 2) (Fin 2) ℂ} (hG : ∀ q, G q ∈ unitaryGroup (Fin 2) ℂ) :
    ∑ T ∈ (movedSet π).powerset, ‖walshCoefficient (movedProduct π G) T‖ ^ 2 ≤
      (1 / 2) ^ (movedSet π).card *
        ((movedSet π).powerset.filter fun F => F.map π.toEmbedding = F).card := by
  calc ∑ T ∈ (movedSet π).powerset, ‖walshCoefficient (movedProduct π G) T‖ ^ 2
      ≤ ∑ T ∈ (univ : Finset (Fin n)).powerset, ‖walshCoefficient (movedProduct π G) T‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.powerset_mono.mpr (Finset.subset_univ _)) fun _ _ _ => sq_nonneg _
    _ = (∑ y, ‖movedProduct π G y‖ ^ 2) / 2 ^ n := by
        rw [sum_norm_sq_walshCoefficient, Fintype.card_fin]
    _ ≤ (1 / 2) ^ (movedSet π).card *
          (((movedSet π).powerset.filter fun F => F.map π.toEmbedding = F).card * 2 ^ n) /
            2 ^ n := by
        gcongr
        exact sum_norm_sq_movedProduct_le π hG
    _ = _ := by
        rw [mul_div_assoc, mul_div_cancel_right₀ _ (by positivity : (2 : ℝ) ^ n ≠ 0)]

theorem sum_norm_walshCoefficient_mul_pow_le (π : Perm (Fin n))
    {G : Fin n → Matrix (Fin 2) (Fin 2) ℂ} (hG : ∀ q, G q ∈ unitaryGroup (Fin 2) ℂ) :
    ∑ T ∈ (movedSet π).powerset, ‖walshCoefficient (movedProduct π G) T‖ *
      Real.sqrt (Real.sqrt 2 - 1) ^ T.card ≤ 1 := by
  set t := Real.sqrt (Real.sqrt 2 - 1)
  obtain ⟨m, hm⟩ : ∃ m, (movedSet π).card = m := ⟨_, rfl⟩
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ,
      (((movedSet π).powerset.filter fun F => F.map π.toEmbedding = F).card : ℝ) = N :=
    ⟨_, rfl⟩
  have h2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  have ht2 : t ^ 2 = Real.sqrt 2 - 1 := Real.sq_sqrt (by linarith)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hN : N ^ 2 ≤ 2 ^ m := by
    have := card_invariant_sq_le π
    rw [← hNdef, ← hm]
    exact_mod_cast this
  have hS : (Real.sqrt 2 ^ m) ^ 2 = 2 ^ m := by
    rw [← pow_mul, mul_comm, pow_mul, hs2]
  have hN' : N ≤ Real.sqrt 2 ^ m := by
    have h0 : 0 ≤ Real.sqrt 2 ^ m := by positivity
    have hN0 : 0 ≤ N := by
      rw [← hNdef]
      positivity
    nlinarith
  have hA := sum_sq_walshCoefficient_movedProduct_le π hG
  rw [hm, hNdef] at hA
  have hB : ∑ T ∈ (movedSet π).powerset, (t ^ T.card) ^ 2 = Real.sqrt 2 ^ m := by
    have h := Finset.sum_pow_mul_eq_add_pow (t ^ 2) (1 : ℝ) (movedSet π)
    simp only [one_pow, mul_one] at h
    rw [hm] at h
    rw [show t ^ 2 + 1 = Real.sqrt 2 by rw [ht2]; ring] at h
    rw [← h]
    exact Finset.sum_congr rfl fun T _ => by rw [← pow_mul, mul_comm, pow_mul]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (movedSet π).powerset
    (fun T => ‖walshCoefficient (movedProduct π G) T‖) fun T => t ^ T.card
  rw [hB] at hCS
  have hX0 : 0 ≤ ∑ T ∈ (movedSet π).powerset, ‖walshCoefficient (movedProduct π G) T‖ *
      t ^ T.card :=
    Finset.sum_nonneg fun T _ => mul_nonneg (norm_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) _)
  have hhalf : (1 / 2 : ℝ) ^ m * 2 ^ m = 1 := by
    rw [← mul_pow]
    norm_num
  have hX2 : (∑ T ∈ (movedSet π).powerset, ‖walshCoefficient (movedProduct π G) T‖ *
      t ^ T.card) ^ 2 ≤ 1 := by
    calc _ ≤ (∑ T ∈ (movedSet π).powerset, ‖walshCoefficient (movedProduct π G) T‖ ^ 2) *
          Real.sqrt 2 ^ m := hCS
      _ ≤ ((1 / 2) ^ m * N) * Real.sqrt 2 ^ m := by
          gcongr
      _ ≤ ((1 / 2) ^ m * Real.sqrt 2 ^ m) * Real.sqrt 2 ^ m := by
          gcongr
      _ = (1 / 2) ^ m * (Real.sqrt 2 ^ m) ^ 2 := by ring
      _ = 1 := by rw [hS, hhalf]
  nlinarith

theorem norm_sum_sign_mul_overlapSum_le {ι : Fin r × Fin r → Fin n}
    (hι : Function.Injective ι) (π : Perm (Fin n)) {G : Fin n → Matrix (Fin 2) (Fin 2) ℂ}
    (hG : ∀ q, G q ∈ unitaryGroup (Fin 2) ℂ) {ξ : Fin r → Fin r → ℂ}
    (hξ : ∀ i k, ‖ξ i k‖ ≤ 1) :
    ‖∑ σ : Perm (Fin r), ((Perm.sign σ : ℤ) : ℂ) *
        ((∏ i, ξ i (σ i)) * overlapSum π G (selectedSet ι σ))‖ ≤
      2 ^ n * Real.sqrt ((1 + Real.sqrt 2) ^ r) := by
  rw [sum_sign_mul_overlapSum_eq hι]
  set t := Real.sqrt (Real.sqrt 2 - 1)
  set s := Real.sqrt (Real.sqrt 2 + 1)
  have h2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hs2' : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have ht2 : t ^ 2 = Real.sqrt 2 - 1 := Real.sq_sqrt (by linarith)
  have hs2 : s ^ 2 = Real.sqrt 2 + 1 := Real.sq_sqrt (by linarith)
  have hts : t * s = 1 := by
    have h : (t * s) ^ 2 = 1 := by
      rw [mul_pow, ht2, hs2]
      nlinarith
    nlinarith [mul_nonneg ht0 hs0]
  have hs1 : 1 ≤ s := by nlinarith
  have hsr : s ^ r = Real.sqrt ((1 + Real.sqrt 2) ^ r) := by
    rw [← Real.sqrt_sq (pow_nonneg hs0 r), ← pow_mul, mul_comm, pow_mul, hs2, add_comm]
  have hc0 : ‖∏ q ∈ fixedSet π \ univ.image ι, fixedValue (G q) 0‖ ≤ 1 := by
    rw [norm_prod]
    exact prod_le_one_of_nonneg_of_le (fun _ _ => norm_nonneg _)
      fun q _ => norm_fixedValue_le (hG q) 0
  have hterm : ∀ T ∈ (movedSet π ∩ univ.image ι).powerset,
      ‖walshCoefficient (movedProduct π G) T * (fixedSiteMatrix ι π G ξ T).det‖ ≤
        s ^ r * (‖walshCoefficient (movedProduct π G) T‖ * t ^ T.card) := by
    intro T hT
    have hTsub := Finset.mem_powerset.mp hT
    rw [norm_mul]
    by_cases hc : r < T.card
    · have hz : (fixedSiteMatrix ι π G ξ T).det = 0 := by
        rw [det_fixedSiteMatrix_eq]
        exact Finset.sum_eq_zero fun σ _ => by
          rw [prod_fixedSiteMatrix_eq_zero hι π G ξ hTsub hc σ, mul_zero]
      rw [hz, norm_zero, mul_zero]
      positivity
    · have hd := norm_det_fixedSiteMatrix_le ι π hG hξ T
      have h1 : 1 ≤ s ^ r * t ^ T.card := by
        calc (1 : ℝ) = (t * s) ^ T.card := by rw [hts, one_pow]
          _ = t ^ T.card * s ^ T.card := mul_pow _ _ _
          _ ≤ t ^ T.card * s ^ r :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs1 (by omega)) (pow_nonneg ht0 _)
          _ = s ^ r * t ^ T.card := mul_comm _ _
      calc ‖walshCoefficient (movedProduct π G) T‖ * ‖(fixedSiteMatrix ι π G ξ T).det‖
          ≤ ‖walshCoefficient (movedProduct π G) T‖ * 1 := by gcongr
        _ ≤ ‖walshCoefficient (movedProduct π G) T‖ * (s ^ r * t ^ T.card) := by gcongr
        _ = s ^ r * (‖walshCoefficient (movedProduct π G) T‖ * t ^ T.card) := by ring
  have hsub : ∑ T ∈ (movedSet π ∩ univ.image ι).powerset,
      ‖walshCoefficient (movedProduct π G) T‖ * t ^ T.card ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.powerset_mono.mpr Finset.inter_subset_left)
      fun T _ _ => mul_nonneg (norm_nonneg _) (pow_nonneg ht0 _)).trans
      (sum_norm_walshCoefficient_mul_pow_le π hG)
  rw [norm_mul, norm_mul, ← hsr]
  have h2n : ‖(2 : ℂ) ^ n‖ = 2 ^ n := by simp
  rw [h2n]
  calc (2 : ℝ) ^ n * (‖∏ q ∈ fixedSet π \ univ.image ι, fixedValue (G q) 0‖ *
        ‖∑ T ∈ (movedSet π ∩ univ.image ι).powerset,
          walshCoefficient (movedProduct π G) T * (fixedSiteMatrix ι π G ξ T).det‖)
      ≤ 2 ^ n * (1 * ∑ T ∈ (movedSet π ∩ univ.image ι).powerset,
          s ^ r * (‖walshCoefficient (movedProduct π G) T‖ * t ^ T.card)) := by
        gcongr
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _ = 2 ^ n * (s ^ r * ∑ T ∈ (movedSet π ∩ univ.image ι).powerset,
          ‖walshCoefficient (movedProduct π G) T‖ * t ^ T.card) := by
        rw [one_mul, ← Finset.mul_sum]
    _ ≤ 2 ^ n * (s ^ r * 1) := by gcongr
    _ = 2 ^ n * s ^ r := by ring

def selectedOperator (ι : Fin r × Fin r → Fin n) (P : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (σ : Perm (Fin r)) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  productOperator fun q => (if q ∈ selectedSet ι σ then pauliZ else 1) * P q

theorem pauliZ_mul_apply (M : Matrix (Fin 2) (Fin 2) ℂ) (a c : Fin 2) :
    (pauliZ * M) a c = (rademacherValue a : ℂ) * M a c := by
  fin_cases a <;> simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two, rademacherValue]

theorem sum_star_mul_productOperator (π : Perm (Fin n))
    (V O : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ y, ∑ x, star ((permutationOperator (q := 2) π * productOperator V) y x) *
      productOperator O y x = ∑ y : Fin n → Fin 2, ∏ q, (O q * (V q)ᴴ) (y q) (y (π q)) := by
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [permutationOperator_mul_productOperator_apply, productOperator, star_prod,
    ← Finset.prod_mul_distrib]
  calc ∑ x : Fin n → Fin 2, ∏ q, star (V q (y (π q)) (x q)) * O q (y q) (x q)
      = ∏ q, ∑ b, star (V q (y (π q)) b) * O q (y q) b :=
        (Fintype.prod_sum fun q b => star (V q (y (π q)) b) * O q (y q) b).symm
    _ = _ := by
        refine Finset.prod_congr rfl fun q _ => ?_
        simp only [Matrix.mul_apply, conjTranspose_apply]
        exact Finset.sum_congr rfl fun b _ => mul_comm _ _

theorem sum_star_mul_selectedOperator (π : Perm (Fin n)) (V P : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (ι : Fin r × Fin r → Fin n) (σ : Perm (Fin r)) :
    ∑ y, ∑ x, star ((permutationOperator (q := 2) π * productOperator V) y x) *
      selectedOperator ι P σ y x = overlapSum π (fun q => P q * (V q)ᴴ) (selectedSet ι σ) := by
  rw [selectedOperator, sum_star_mul_productOperator, overlapSum]
  refine Finset.sum_congr rfl fun y _ => Finset.prod_congr rfl fun q _ => ?_
  by_cases hq : q ∈ selectedSet ι σ
  · simp only [hq, ↓reduceIte]
    rw [Matrix.mul_assoc, pauliZ_mul_apply, mul_comm]
  · simp only [hq, ↓reduceIte, Matrix.one_mul, mul_one]

theorem mul_conjTranspose_mem_unitaryGroup {P V : Matrix (Fin 2) (Fin 2) ℂ}
    (hP : P ∈ unitaryGroup (Fin 2) ℂ) (hV : V ∈ unitaryGroup (Fin 2) ℂ) :
    P * Vᴴ ∈ unitaryGroup (Fin 2) ℂ := by
  have h1 : Pᴴ * P = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hP
  have h2 : V * Vᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hV
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc Pᴴ, h1, Matrix.one_mul, h2]

theorem norm_sum_sign_mul_selectedOperator_le {ι : Fin r × Fin r → Fin n}
    (hι : Function.Injective ι) {ξ : Fin r → Fin r → ℂ} (hξ : ∀ i k, ‖ξ i k‖ ≤ 1)
    {P V : Fin n → Matrix (Fin 2) (Fin 2) ℂ} (hP : ∀ q, P q ∈ unitaryGroup (Fin 2) ℂ)
    (hV : ∀ q, V q ∈ unitaryGroup (Fin 2) ℂ) (π : Perm (Fin n)) :
    ‖∑ σ : Perm (Fin r), ((Perm.sign σ : ℤ) : ℂ) * ((∏ i, ξ i (σ i)) *
        ∑ y, ∑ x, star ((permutationOperator (q := 2) π * productOperator V) y x) *
          selectedOperator ι P σ y x)‖ ≤ 2 ^ n * Real.sqrt ((1 + Real.sqrt 2) ^ r) := by
  simp only [sum_star_mul_selectedOperator]
  exact norm_sum_sign_mul_overlapSum_le hι π
    (fun q => mul_conjTranspose_mem_unitaryGroup (hP q) (hV q)) hξ

end B0208
