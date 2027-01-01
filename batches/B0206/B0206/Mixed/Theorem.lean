module

public import B0206.Mixed.Lower

@[expose] public section

namespace B0206.Mixed

open Finset Matrix

theorem tensorW_matrix_le (hW : Auxiliary.WNormIsNorm) (hF : Auxiliary.ForestCoupleNorms)
    (T : HilbertForest)
    {r s c p : ℝ} (hr : 1 ≤ r) (hrs : r ≤ s) (hp : 1 < p) (hc : 0 ≤ c) {m n : ℕ}
    (M : Matrix (Fin n) (Fin m) ℝ) (hM : MatrixNormLE r s M c) (F : Fin m → T.toNormed.Family) :
    T.toNormed.tensorW p s n (matrixTensorLin M F) ≤ c * T.toNormed.tensorW p r m F := by
  have hA := ((hF T.toNormed).2.2 r hr m).1
  have hB := ((hF T.toNormed).2.2 r hr m).2
  exact kNorm_map_le hA hB ((hF T.toNormed).2.2 s (hr.trans hrs) n).1
    ((hF T.toNormed).2.2 s (hr.trans hrs) n).2 (matrixTensorLin M) hc (by linarith)
    (Hilbert.tensorA_matrix_le T hr hrs M hM) (Hilbert.tensorB_matrix_le T hr hrs hc M hM) F
    ((hW _ _ _ hA hB p hp).2.1 F)

theorem circTensor_matrix_le (hW : Auxiliary.WNormIsNorm) (hDN : Auxiliary.DualCoupleNorms)
    (T : HilbertForest)
    {r s c p : ℝ} (hr : 1 ≤ r) (hrs : r ≤ s) (hp : 1 < p) (hc : 0 ≤ c) {m n : ℕ}
    (M : Matrix (Fin n) (Fin m) ℝ) (hM : MatrixNormLE r s M c)
    (Φ : Fin m → T.toNormed.DualFamily) :
    T.toNormed.circTensor p s n (matrixTensorLin M Φ) ≤ c * T.toNormed.circTensor p r m Φ := by
  have hA := ((hDN T.toNormed).2.2 r hr m).1
  have hB := ((hDN T.toNormed).2.2 r hr m).2
  exact kNorm_map_le hA hB ((hDN T.toNormed).2.2 s (hr.trans hrs) n).1
    ((hDN T.toNormed).2.2 s (hr.trans hrs) n).2 (matrixTensorLin M) hc (by linarith)
    (Hilbert.dualTensorA_matrix_le T hr hrs M hM)
    (Hilbert.dualTensorB_matrix_le T hr hrs hc M hM) Φ ((hW _ _ _ hA hB p hp).2.1 Φ)

theorem matrixBoundFun_of_empty {V : Type*} [AddCommGroup V] [Module ℝ V] {N : V → ℝ}
    (hN : IsNormFun N) {r s K : ℝ} (hr : 0 < r) (hs : 0 < s) {n : ℕ}
    (M : Matrix (Fin n) (Fin 0) ℝ) (c : ℝ) (x : Fin 0 → V) :
    (∑ i, N (∑ j, M i j • x j) ^ s) ^ (1 / s) ≤ K * c * (∑ j, N (x j) ^ r) ^ (1 / r) := by
  simp [normFun_zero hN, Real.zero_rpow hs.ne', Real.zero_rpow (inv_pos.2 hs).ne',
    Real.zero_rpow (inv_pos.2 hr).ne']

theorem interpolation_wNorm (hW : Auxiliary.WNormIsNorm) (hC : Auxiliary.CoupleEquivalence)
    (hF : Auxiliary.ForestCoupleNorms) (hP : Auxiliary.PathVariationBounds)
    (hD : Auxiliary.ForestDuality)
    (hB : Auxiliary.BlockVariationBounds) (hDN : Auxiliary.DualCoupleNorms) {r p s : ℝ} (hr : 1 < r)
    (hrp : r < p) (hps : p < s) (T : HilbertForest) (hT : T.toNormed.TransferLE 2) :
    MatrixBoundFun (T.toNormed.wNorm p) r s (cRPS r p s) := by
  intro m n M c hM x
  have hp : 1 < p := by linarith
  have hN := isNormFun_wNorm hW hF T.toNormed hp
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    exact matrixBoundFun_of_empty hN (by linarith) (by linarith) M c x
  have hc := matrixNormLE_nonneg hm hM
  have h1 := forest_lower hW hC hF hD hB hDN T.toNormed hT hp hps n (matrixTensorLin M x)
  have h2 := tensorW_matrix_le hW hF T (p := p) hr.le (by linarith) hp hc M hM x
  have h3 := forest_upper hC hF hP T.toNormed hT hr hrp m x
  have hK0 : 0 ≤ 3 * cCircRP (conj s) (conj p) * kappa p := by
    have := (cCircRP_pos (conj_gt_one (by linarith : 1 < s)) (conj_lt_conj hp hps)).le
    have := (kappa_pos hp).le
    positivity
  calc (∑ i, T.toNormed.wNorm p (∑ j, M i j • x j) ^ s) ^ (1 / s)
      = (∑ i, T.toNormed.wNorm p (matrixTensorLin M x i) ^ s) ^ (1 / s) := rfl
    _ ≤ 3 * cCircRP (conj s) (conj p) * kappa p * T.toNormed.tensorW p s n (matrixTensorLin M x) :=
        h1
    _ ≤ 3 * cCircRP (conj s) (conj p) * kappa p *
        (c * (cRP r p * (∑ j, T.toNormed.wNorm p (x j) ^ r) ^ (1 / r))) :=
        mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 hc)) hK0
    _ = cRPS r p s * c * (∑ j, T.toNormed.wNorm p (x j) ^ r) ^ (1 / r) := by
        unfold cRPS
        ring

theorem interpolation_circNorm (hW : Auxiliary.WNormIsNorm) (hC : Auxiliary.CoupleEquivalence)
    (hF : Auxiliary.ForestCoupleNorms) (hP : Auxiliary.PathVariationBounds)
    (hD : Auxiliary.ForestDuality)
    (hB : Auxiliary.BlockVariationBounds) (hDN : Auxiliary.DualCoupleNorms) {r p s : ℝ} (hr : 1 < r)
    (hrp : r < p) (hps : p < s) (T : HilbertForest) (hT : T.toNormed.TransferLE 2) :
    MatrixBoundFun (T.toNormed.circNorm p) r s (cCircRPS r p s) := by
  intro m n M c hM x
  have hp : 1 < p := by linarith
  have hN := isNormFun_circNorm hW hDN T.toNormed hp
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    exact matrixBoundFun_of_empty hN (by linarith) (by linarith) M c x
  have hc := matrixNormLE_nonneg hm hM
  have h1 := forest_dual_lower hW hC hF hP hD hDN T.toNormed hT hp hps n (matrixTensorLin M x)
  have h2 := circTensor_matrix_le hW hDN T (p := p) hr.le (by linarith) hp hc M hM x
  have h3 := forest_dual_upper hC hB hDN T.toNormed hT hr hrp m x
  have hK0 : 0 ≤ 3 * cRP (conj s) (conj p) * kappa p := by
    have := (cRP_pos (conj_gt_one (by linarith : 1 < s)) (conj_lt_conj hp hps)).le
    have := (kappa_pos hp).le
    positivity
  calc (∑ i, T.toNormed.circNorm p (∑ j, M i j • x j) ^ s) ^ (1 / s)
      = (∑ i, T.toNormed.circNorm p (matrixTensorLin M x i) ^ s) ^ (1 / s) := rfl
    _ ≤ 3 * cRP (conj s) (conj p) * kappa p * T.toNormed.circTensor p s n (matrixTensorLin M x) :=
        h1
    _ ≤ 3 * cRP (conj s) (conj p) * kappa p *
        (c * (cCircRP r p * (∑ j, T.toNormed.circNorm p (x j) ^ r) ^ (1 / r))) :=
        mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 hc)) hK0
    _ = cCircRPS r p s * c * (∑ j, T.toNormed.circNorm p (x j) ^ r) ^ (1 / r) := by
        unfold cCircRPS
        ring

theorem interpolation_wDual (hW : Auxiliary.WNormIsNorm) (hC : Auxiliary.CoupleEquivalence)
    (hF : Auxiliary.ForestCoupleNorms) (hP : Auxiliary.PathVariationBounds)
    (hD : Auxiliary.ForestDuality)
    (hB : Auxiliary.BlockVariationBounds) (hDN : Auxiliary.DualCoupleNorms)
    (hPerm : Auxiliary.MatrixPermanence)
    {a p b : ℝ} (hp : 1 < p) (ha : 1 < a) (hap : a < conj p) (hpb : conj p < b)
    (T : HilbertForest) (hT : T.toNormed.TransferLE 2) :
    MatrixBoundFun (T.toNormed.wDual p) a b (cRPS (conj b) p (conj a)) := by
  have hcp := conj_gt_one hp
  have hb : 1 < b := by linarith
  have h1 : 1 < conj b := conj_gt_one hb
  have h2 : conj b < p := by
    have := conj_lt_conj hcp hpb
    rwa [conj_conj hp] at this
  have h3 : p < conj a := by
    have := conj_lt_conj ha hap
    rwa [conj_conj hp] at this
  have hMB := interpolation_wNorm hW hC hF hP hD hB hDN h1 h2 h3 T hT
  have hN := isNormFun_wNorm hW hF T.toNormed hp
  have hperm := (hPerm.2.2.2 T.toNormed.Family (T.toNormed.wNorm p) hN a b
    (cRPS (conj b) p (conj a)) 0 ha hb).1 hMB
  exact matrixBoundFun_comp hperm (Forest.pairLin T.toNormed)

theorem orthogonal_matrixNormLE {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) : MatrixNormLE 2 2 U 1 := by
  intro α
  rw [one_mul]
  apply le_of_eq
  unfold lpNormFin
  congr 1
  simp_rw [Real.rpow_two, sq_abs]
  have hU' : Uᵀ * U = 1 := by
    have h := hU.1
    simpa [Matrix.star_eq_conjTranspose] using h
  have h : (U *ᵥ α) ⬝ᵥ (U *ᵥ α) = α ⬝ᵥ α := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hU',
      Matrix.one_mulVec]
  simpa [dotProduct, pow_two] using h

theorem subquotient_of_ortho (hPerm : Auxiliary.MatrixPermanence) (hE : Auxiliary.EuclidFromOrtho)
    {V : Type}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {N : V → ℝ} (hN : IsNormFun N)
    (hO : ∀ m : ℕ, 1 ≤ m → OrthoBoundFun N m (2.31e7 * Real.logb 2 (m + 1))) :
    SubquotientEuclideanLE N (fun d => 4.62e7 * Real.logb 2 (d + 1)) := by
  intro Y Z hZY F hF
  have hq := isNormFun_quotNormOn hN Y Z
  have hN' : IsNormFun (fun x : F => quotNormOn N Y Z (F.subtype x)) :=
    normFun_comp hq F.subtype F.injective_subtype
  have hO' : ∀ m : ℕ, 1 ≤ m → OrthoBoundFun (fun x : F => quotNormOn N Y Z (F.subtype x)) m
      (2.31e7 * Real.logb 2 (m + 1)) := fun m hm =>
    orthoBoundFun_comp ((hPerm.2.2.1 V N hN Y Z 2 2 _ m hZY one_le_two one_le_two).2 (hO m hm))
      F.subtype
  obtain ⟨L, hL⟩ := hE.2 F _ hN' 2.31e7 (by norm_num) hO' hF
  refine ⟨L, fun x => ⟨(hL x).1, ?_⟩⟩
  have h := (hL x).2
  have e : (2 : ℝ) * 2.31e7 = 4.62e7 := by norm_num
  rw [e] at h
  exact h

theorem forest_interpolation (hW : Auxiliary.WNormIsNorm) (hC : Auxiliary.CoupleEquivalence)
    (hF : Auxiliary.ForestCoupleNorms) (hP : Auxiliary.PathVariationBounds)
    (hD : Auxiliary.ForestDuality)
    (hB : Auxiliary.BlockVariationBounds) (hDN : Auxiliary.DualCoupleNorms)
    (hPerm : Auxiliary.MatrixPermanence)
    (hE : Auxiliary.EuclidFromOrtho) : Statements.ForestInterpolation := by
  have hortho : ∀ T : HilbertForest, T.toNormed.TransferLE 2 → ∀ n : ℕ, 1 ≤ n →
      OrthoBoundFun (T.toNormed.wNorm 2) n (2.31e7 * Real.logb 2 (n + 1)) := by
    intro T hT n hn U hU x
    have hlg := one_le_logb_two hn
    have hsq : 0 ≤ √(Real.logb 2 ((n : ℝ) + 1)) := Real.sqrt_nonneg _
    have h1 := forest_critical_lower hW hC hF hD hB hDN T.toNormed hT hn (matrixTensorLin U x)
    have h2 := tensorW_matrix_le hW hF T (p := 2) one_le_two le_rfl one_lt_two zero_le_one U
      (orthogonal_matrixNormLE hU) x
    have h3 := forest_critical hW hC hF hP T.toNormed hT hn x
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    have hss : √(Real.logb 2 ((n : ℝ) + 1)) * √(Real.logb 2 ((n : ℝ) + 1)) =
        Real.logb 2 ((n : ℝ) + 1) := Real.mul_self_sqrt (by linarith)
    have hX : 0 ≤ √(∑ j, T.toNormed.wNorm 2 (x j) ^ 2) := Real.sqrt_nonneg _
    calc √(∑ i, T.toNormed.wNorm 2 (∑ j, U i j • x j) ^ 2)
        = √(∑ i, T.toNormed.wNorm 2 (matrixTensorLin U x i) ^ 2) := rfl
      _ ≤ 46100 * √(Real.logb 2 ((n : ℝ) + 1)) *
          T.toNormed.tensorW 2 2 n (matrixTensorLin U x) := h1
      _ ≤ 46100 * √(Real.logb 2 ((n : ℝ) + 1)) *
          (500 * √(Real.logb 2 ((n : ℝ) + 1)) * √(∑ j, T.toNormed.wNorm 2 (x j) ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [one_mul] at h2
          exact h2.trans h3
      _ = 500 * 46100 * (√(Real.logb 2 ((n : ℝ) + 1)) * √(Real.logb 2 ((n : ℝ) + 1))) *
          √(∑ j, T.toNormed.wNorm 2 (x j) ^ 2) := by ring
      _ = 500 * 46100 * Real.logb 2 ((n : ℝ) + 1) * √(∑ j, T.toNormed.wNorm 2 (x j) ^ 2) := by
          rw [hss]
      _ ≤ 2.31e7 * Real.logb 2 ((n : ℝ) + 1) * √(∑ j, T.toNormed.wNorm 2 (x j) ^ 2) := by
          have := product_constant
          gcongr
  have hdualiff : ∀ T : HilbertForest, T.toNormed.TransferLE 2 → ∀ n : ℕ, ∀ K : ℝ,
      OrthoBoundFun (T.toNormed.wNorm 2) n K ↔ OrthoBoundFun (T.toNormed.wDual 2) n K := by
    intro T hT n K
    have hN := isNormFun_wNorm hW hF T.toNormed one_lt_two
    have hiff := (hPerm.2.2.2 T.toNormed.Family (T.toNormed.wNorm 2) hN 2 2 K n one_lt_two
      one_lt_two).2
    constructor
    · intro h
      exact orthoBoundFun_comp (hiff.mp h) (Forest.pairLin T.toNormed)
    · intro h
      exact hiff.mpr (orthoBoundFun_of_comp_surjective (Forest.pairLin T.toNormed)
        (Forest.pairLin_surjective T.toNormed) h)
  refine ⟨fun r p s hr hrp hps T hT => interpolation_wNorm hW hC hF hP hD hB hDN hr hrp hps T hT,
    fun r p s hr hrp hps T hT => interpolation_circNorm hW hC hF hP hD hB hDN hr hrp hps T hT,
    fun a p b hp ha hap hpb T hT =>
      interpolation_wDual hW hC hF hP hD hB hDN hPerm hp ha hap hpb T hT,
    fun T hT n hn F => ⟨forest_critical hW hC hF hP T hT hn F,
      forest_critical_lower hW hC hF hD hB hDN T hT hn F⟩,
    fun T hT n hn => ⟨hortho T hT n hn, hdualiff T hT n⟩, fun T hT => ⟨?_, ?_⟩⟩
  · exact subquotient_of_ortho hPerm hE (isNormFun_wNorm hW hF T.toNormed one_lt_two)
      (fun m hm => hortho T hT m hm)
  · have hN := isNormFun_wNorm hW hF T.toNormed one_lt_two
    have hNd : IsNormFun (T.toNormed.wDual 2) :=
      normFun_comp (isNormFun_dualOf hN) (Forest.pairLin T.toNormed)
        (Forest.pairLin_injective T.toNormed)
    exact subquotient_of_ortho hPerm hE hNd
      (fun m hm => (hdualiff T hT m _).mp (hortho T hT m hm))

end B0206.Mixed
