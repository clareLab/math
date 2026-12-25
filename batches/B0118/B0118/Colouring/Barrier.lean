module

public import B0118.Colouring.TraceInverse
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

namespace B0118

open Finset Matrix

noncomputable section

variable {n : ℕ}

theorem exists_orthogonal_diagonalization {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) :
    ∃ (U : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ), Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      M = U * diagonal lam * Uᵀ := by
  have hH : M.IsHermitian := (isHermitian_iff_isSymm).2 hM
  have hU := hH.eigenvectorUnitary.2
  have h1 : star (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    Unitary.star_mul_self_of_mem hU
  have h2 : (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      star (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    Unitary.mul_star_self_of_mem hU
  have h3 := hH.spectral_theorem
  refine ⟨hH.eigenvectorUnitary, hH.eigenvalues, ?_, ?_, ?_⟩
  · simpa [Matrix.star_eq_conjTranspose] using h1
  · simpa [Matrix.star_eq_conjTranspose] using h2
  · simpa [Matrix.star_eq_conjTranspose, RCLike.ofReal_real_eq_id] using h3

theorem trace_inv_conj {U : Matrix (Fin n) (Fin n) ℝ} (h1 : Uᵀ * U = 1) (h2 : U * Uᵀ = 1)
    (X : Matrix (Fin n) (Fin n) ℝ) : trace ((U * X * Uᵀ)⁻¹) = trace X⁻¹ := by
  have hU : U⁻¹ = Uᵀ := inv_eq_left_inv h1
  have hUt : Uᵀ⁻¹ = U := inv_eq_left_inv h2
  rw [Matrix.mul_inv_rev, hUt, Matrix.mul_inv_rev, hU, trace_mul_comm, Matrix.mul_assoc, h1,
    Matrix.mul_one]

theorem trace_inv_diagonal {z : Fin n → ℝ} (hz : ∀ k, z k ≠ 0) :
    trace (diagonal z)⁻¹ = ∑ k, 1 / z k := by
  have h : (diagonal z)⁻¹ = diagonal fun k => 1 / z k := by
    refine inv_eq_left_inv ?_
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext k
    field_simp [hz k]
  rw [h, trace_diagonal]

theorem diagonal_shift (u η : ℝ) (lam : Fin n → ℝ) :
    diagonal (fun k => u - η * lam k) = u • (1 : Matrix (Fin n) (Fin n) ℝ) - η • diagonal lam := by
  ext i j
  by_cases h : i = j
  · subst h
    simp
  · simp [diagonal_apply_ne _ h, one_apply_ne h]

theorem conj_diagonal_shift {U : Matrix (Fin n) (Fin n) ℝ} (h2 : U * Uᵀ = 1) (u η : ℝ)
    (lam : Fin n → ℝ) :
    U * diagonal (fun k => u - η * lam k) * Uᵀ = u • 1 - η • (U * diagonal lam * Uᵀ) := by
  rw [diagonal_shift]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, h2]

theorem conj_isSymm (U : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) :
    (U * diagonal lam * Uᵀ).IsSymm := by
  unfold Matrix.IsSymm
  rw [transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]

theorem dotProduct_conj_mulVec (U X : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    v ⬝ᵥ ((U * X * Uᵀ) *ᵥ v) = (Uᵀ *ᵥ v) ⬝ᵥ (X *ᵥ (Uᵀ *ᵥ v)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]

theorem dotProduct_orthogonal_mulVec {U : Matrix (Fin n) (Fin n) ℝ} (h1 : Uᵀ * U = 1)
    (v : Fin n → ℝ) : (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = v ⬝ᵥ v := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h1, one_mulVec]

theorem dotProduct_self_eq_sum (v : Fin n → ℝ) : v ⬝ᵥ v = ∑ k, v k ^ 2 := by
  simp only [dotProduct, sq]

def BarrierBound (η : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (V : ℝ) : Prop :=
  ∃ (U : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) (u : ℝ), Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
    M = U * diagonal lam * Uᵀ ∧ (∀ k, η * lam k < u) ∧ ∑ k, 1 / (u - η * lam k) ^ 2 ≤ 1 ∧
      u + ∑ k, 1 / (u - η * lam k) ≤ V

theorem barrierBound_zero (hn : 0 < n) (η : ℝ) :
    BarrierBound η (0 : Matrix (Fin n) (Fin n) ℝ) (2 * Real.sqrt n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
  have hs2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn'.le
  refine ⟨1, 0, Real.sqrt n, by simp, by simp, by simp, fun k => by simpa using hs, ?_, ?_⟩
  · simp only [Pi.zero_apply, mul_zero, sub_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hs2]
    rw [mul_one_div_cancel hn'.ne']
  · simp only [Pi.zero_apply, mul_zero, sub_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have h : (n : ℝ) * (1 / Real.sqrt n) = Real.sqrt n := by
      rw [mul_one_div, div_eq_iff hs.ne', Real.mul_self_sqrt hn'.le]
    rw [h]
    linarith

theorem barrierBound_quadratic {η V : ℝ} {M : Matrix (Fin n) (Fin n) ℝ}
    (h : BarrierBound η M V) (v : Fin n → ℝ) : η * (v ⬝ᵥ (M *ᵥ v)) ≤ V * (v ⬝ᵥ v) := by
  obtain ⟨U, lam, u, h1, h2, hM, hlt, -, hV⟩ := h
  have hUt : Uᵀᵀ * Uᵀ = 1 := by rw [transpose_transpose, h2]
  have hnorm := dotProduct_orthogonal_mulVec hUt v
  rw [hM, dotProduct_conj_mulVec, ← hnorm]
  set g := Uᵀ *ᵥ v
  have hu : u ≤ V := by
    have : 0 ≤ ∑ k, 1 / (u - η * lam k) :=
      Finset.sum_nonneg fun k _ => (one_div_pos.2 (sub_pos.2 (hlt k))).le
    linarith
  have e : g ⬝ᵥ (diagonal lam *ᵥ g) = ∑ k, lam k * g k ^ 2 := dotProduct_diagonal_mulVec lam g
  rw [e, dotProduct_self_eq_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hg : 0 ≤ g k ^ 2 := sq_nonneg _
  have := hlt k
  nlinarith

theorem one_div_sub_le (p q : ℝ) (hp : 0 < p) (hpq : p ≤ q) :
    1 / q - 1 / p ≤ -(q - p) * (1 / q ^ 2) := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  have key : 1 / q - 1 / p + (q - p) * (1 / q ^ 2) = -((q - p) ^ 2 / (p * q ^ 2)) := by
    field_simp
    ring
  have : 0 ≤ (q - p) ^ 2 / (p * q ^ 2) := by positivity
  linarith

theorem exists_barrier_shift (hn : 0 < n) (c : Fin n → ℝ) {u : ℝ} (hu : ∀ k, c k < u) :
    ∃ u' : ℝ, u ≤ u' ∧ (∀ k, c k < u') ∧ ∑ k, 1 / (u' - c k) ^ 2 ≤ 1 ∧
      u' + ∑ k, 1 / (u' - c k) ≤ u + ∑ k, 1 / (u - c k) := by
  by_cases h : ∑ k, 1 / (u - c k) ^ 2 ≤ 1
  · exact ⟨u, le_rfl, hu, h, le_rfl⟩
  push Not at h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
  set f : ℝ → ℝ := fun t => ∑ k, 1 / (t - c k) ^ 2 with hf
  have hcont : ContinuousOn f (Set.Icc u (u + Real.sqrt n)) := by
    refine continuousOn_finsetSum _ fun k _ => ?_
    refine ContinuousOn.div continuousOn_const
      ((continuousOn_id.sub continuousOn_const).pow 2) fun t ht => ?_
    exact pow_ne_zero 2 (sub_pos.2 (lt_of_lt_of_le (hu k) ht.1)).ne'
  have hfb : f (u + Real.sqrt n) ≤ 1 := by
    have hterm : ∀ k, 1 / (u + Real.sqrt n - c k) ^ 2 ≤ 1 / n := by
      intro k
      apply one_div_le_one_div_of_le hn'
      have h0 : Real.sqrt n ≤ u + Real.sqrt n - c k := by linarith [hu k]
      calc (n : ℝ) = Real.sqrt n ^ 2 := (Real.sq_sqrt hn'.le).symm
        _ ≤ _ := pow_le_pow_left₀ hs.le h0 2
    calc f (u + Real.sqrt n) ≤ ∑ _k : Fin n, 1 / (n : ℝ) := Finset.sum_le_sum fun k _ => hterm k
      _ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one_div_cancel hn'.ne']
  have hmem : (1 : ℝ) ∈ Set.Icc (f (u + Real.sqrt n)) (f u) := ⟨hfb, h.le⟩
  obtain ⟨u', hu', hfu'⟩ :=
    intermediate_value_Icc' (by linarith : u ≤ u + Real.sqrt n) hcont hmem
  have hlt' : ∀ k, c k < u' := fun k => lt_of_lt_of_le (hu k) hu'.1
  refine ⟨u', hu'.1, hlt', hfu'.le, ?_⟩
  have hterm : ∀ k, 1 / (u' - c k) - 1 / (u - c k) ≤ -(u' - u) * (1 / (u' - c k) ^ 2) := by
    intro k
    have := one_div_sub_le (u - c k) (u' - c k) (sub_pos.2 (hu k)) (by linarith [hu'.1])
    have e : u' - c k - (u - c k) = u' - u := by ring
    rwa [e] at this
  have hsum : ∑ k, 1 / (u' - c k) - ∑ k, 1 / (u - c k) ≤ -(u' - u) * f u' := by
    rw [← Finset.sum_sub_distrib, hf, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => hterm k
  rw [hfu'] at hsum
  linarith

theorem barrierBound_add (hn : 0 < n) {η V u : ℝ} (_hη : 0 < η)
    {M D U : Matrix (Fin n) (Fin n) ℝ} {lam z : Fin n → ℝ} (h1 : Uᵀ * U = 1) (h2 : U * Uᵀ = 1)
    (hM : M = U * diagonal lam * Uᵀ) (hz : ∀ k, z k = u - η * lam k) (hlt : ∀ k, η * lam k < u)
    (hsq : ∑ k, 1 / (u - η * lam k) ^ 2 ≤ 1) (hV : u + ∑ k, 1 / (u - η * lam k) ≤ V)
    (hD : D.IsSymm) (hDv : ∀ v, 2 * η * (v ⬝ᵥ (D *ᵥ v)) ≤ v ⬝ᵥ v) :
    BarrierBound η (M + D) (V + η * ∑ k, (Uᵀ * D * U) k k / z k ^ 2 +
      2 * η ^ 2 * ∑ k, ∑ l, (Uᵀ * D * U) k l ^ 2 / (z k ^ 2 * z l)) := by
  have hshift := conj_diagonal_shift h2 u η lam
  rw [show (fun k => u - η * lam k) = z from (funext hz).symm] at hshift
  have hsqz : ∑ k, 1 / z k ^ 2 ≤ 1 := by
    simp only [hz]
    exact hsq
  have hVz : u + ∑ k, 1 / z k ≤ V := by
    simp only [hz]
    exact hV
  have hzp : ∀ k, 0 < z k := fun k => by rw [hz]; exact sub_pos.2 (hlt k)
  have hz1 : ∀ k, 1 ≤ z k := by
    intro k
    have hk : 1 / z k ^ 2 ≤ 1 :=
      le_trans (Finset.single_le_sum (f := fun l => 1 / z l ^ 2)
        (fun l _ => by have := hzp l; positivity) (mem_univ k)) hsqz
    have h1z : 1 ≤ z k ^ 2 := by
      rwa [div_le_one (by have := hzp k; positivity)] at hk
    nlinarith [hzp k]
  obtain ⟨B, hBdef⟩ : ∃ B : Matrix (Fin n) (Fin n) ℝ, B = η • (Uᵀ * D * U) := ⟨_, rfl⟩
  have hBs : B.IsSymm := by
    unfold Matrix.IsSymm
    rw [hBdef, transpose_smul, transpose_mul, transpose_mul, transpose_transpose, hD.eq,
      Matrix.mul_assoc]
  have hUt : Uᵀᵀ * Uᵀ = 1 := by rw [transpose_transpose, h2]
  have hBz : ∀ v, 2 * (v ⬝ᵥ (B *ᵥ v)) ≤ ∑ k, z k * v k ^ 2 := by
    intro v
    have e1 : v ⬝ᵥ (B *ᵥ v) = η * ((U *ᵥ v) ⬝ᵥ (D *ᵥ (U *ᵥ v))) := by
      have := dotProduct_conj_mulVec Uᵀ D v
      rw [transpose_transpose] at this
      rw [hBdef, smul_mulVec, dotProduct_smul, smul_eq_mul, this]
    have e2 := hDv (U *ᵥ v)
    rw [dotProduct_orthogonal_mulVec h1, dotProduct_self_eq_sum] at e2
    have e3 : ∑ k, v k ^ 2 ≤ ∑ k, z k * v k ^ 2 :=
      Finset.sum_le_sum fun k _ => by nlinarith [hz1 k, sq_nonneg (v k)]
    rw [e1]
    linarith
  have hTr := trace_inv_diagonal_sub_le hzp hBs hBz
  have hUB : U * B * Uᵀ = η • D := by
    rw [hBdef, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc U * (Uᵀ * D * U) * Uᵀ = (U * Uᵀ) * D * (U * Uᵀ) := by simp only [Matrix.mul_assoc]
      _ = D := by rw [h2, Matrix.one_mul, Matrix.mul_one]
  have hP : u • (1 : Matrix (Fin n) (Fin n) ℝ) - η • (M + D) = U * (diagonal z - B) * Uᵀ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hUB, hshift, ← hM, smul_add]
    abel
  have hMs : (M + D).IsSymm := by
    rw [hM]
    exact (conj_isSymm U lam).add hD
  obtain ⟨U', lam', h1', h2', hM'⟩ := exists_orthogonal_diagonalization hMs
  have hshift' := conj_diagonal_shift h2' u η lam'
  rw [← hM'] at hshift'
  have hpos : ∀ k, 0 < u - η * lam' k := by
    intro k
    have ev : U'ᵀ *ᵥ (U' *ᵥ Pi.single k 1) = Pi.single k 1 := by
      rw [mulVec_mulVec, h1', one_mulVec]
    have q1 : (U' *ᵥ Pi.single k 1) ⬝ᵥ ((u • (1 : Matrix (Fin n) (Fin n) ℝ) - η • (M + D)) *ᵥ
        (U' *ᵥ Pi.single k 1)) = u - η * lam' k := by
      rw [← hshift', dotProduct_conj_mulVec, ev]
      simp [mulVec_diagonal, dotProduct, Pi.single_apply]
    have q2 : (U' *ᵥ Pi.single k 1) ⬝ᵥ ((u • (1 : Matrix (Fin n) (Fin n) ℝ) - η • (M + D)) *ᵥ
        (U' *ᵥ Pi.single k 1)) =
        ∑ j, z j * (Uᵀ *ᵥ (U' *ᵥ Pi.single k 1)) j ^ 2 -
          (Uᵀ *ᵥ (U' *ᵥ Pi.single k 1)) ⬝ᵥ (B *ᵥ (Uᵀ *ᵥ (U' *ᵥ Pi.single k 1))) := by
      rw [hP, dotProduct_conj_mulVec, sub_mulVec, dotProduct_sub, dotProduct_diagonal_mulVec]
    have hvv : (Uᵀ *ᵥ (U' *ᵥ Pi.single k 1)) ⬝ᵥ (Uᵀ *ᵥ (U' *ᵥ Pi.single k 1)) = 1 := by
      rw [dotProduct_orthogonal_mulVec hUt, dotProduct_orthogonal_mulVec h1']
      simp [dotProduct, Pi.single_apply]
    rw [dotProduct_self_eq_sum] at hvv
    have hge : 1 ≤ ∑ j, z j * (Uᵀ *ᵥ (U' *ᵥ Pi.single k 1)) j ^ 2 := by
      have hle : ∑ j, (Uᵀ *ᵥ (U' *ᵥ Pi.single k 1)) j ^ 2 ≤
          ∑ j, z j * (Uᵀ *ᵥ (U' *ᵥ Pi.single k 1)) j ^ 2 :=
        Finset.sum_le_sum fun j _ => by
          nlinarith [hz1 j, sq_nonneg ((Uᵀ *ᵥ (U' *ᵥ Pi.single k 1)) j)]
      linarith
    have := hBz (Uᵀ *ᵥ (U' *ᵥ Pi.single k 1))
    rw [← q1, q2]
    linarith
  have hlt' : ∀ k, η * lam' k < u := fun k => sub_pos.1 (hpos k)
  obtain ⟨u', -, hlt'', hsq'', hval⟩ := exists_barrier_shift hn (fun k => η * lam' k) hlt'
  refine ⟨U', lam', u', h1', h2', hM', hlt'', hsq'', ?_⟩
  have htr : ∑ k, 1 / (u - η * lam' k) = trace ((diagonal z - B)⁻¹) := by
    rw [← trace_inv_diagonal (fun k => (hpos k).ne'), ← trace_inv_conj h1' h2', hshift', hP,
      trace_inv_conj h1 h2]
  have hB1 : ∑ k, B k k / z k ^ 2 = η * ∑ k, (Uᵀ * D * U) k k / z k ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hBdef, Matrix.smul_apply, smul_eq_mul, mul_div_assoc]
  have hB2 : ∑ k, ∑ l, B k l ^ 2 / (z k ^ 2 * z l) =
      η ^ 2 * ∑ k, ∑ l, (Uᵀ * D * U) k l ^ 2 / (z k ^ 2 * z l) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hBdef, Matrix.smul_apply, smul_eq_mul, mul_pow, mul_div_assoc]
  rw [htr] at hval
  rw [hB1, hB2] at hTr
  linarith

end

end B0118
