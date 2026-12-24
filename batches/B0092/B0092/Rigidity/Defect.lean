module

public import B0092.Rigidity.Converse
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

namespace B0092

open Finset Matrix B0034 B0034.Statements NumberField Filter Topology
open scoped ComplexOrder

variable {n : ℕ}

noncomputable def gramUnitary (M : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (exists_spectral_gram M).choose

noncomputable def gramEigenvalues (M : Matrix (Fin n) (Fin n) ℂ) : Fin n → ℝ :=
  (exists_spectral_gram M).choose_spec.choose

theorem gramUnitary_star_mul (M : Matrix (Fin n) (Fin n) ℂ) :
    star (gramUnitary M) * gramUnitary M = 1 :=
  (exists_spectral_gram M).choose_spec.choose_spec.1

theorem gramUnitary_mul_star (M : Matrix (Fin n) (Fin n) ℂ) :
    gramUnitary M * star (gramUnitary M) = 1 :=
  (exists_spectral_gram M).choose_spec.choose_spec.2.1

theorem gramEigenvalues_nonneg (M : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    0 ≤ gramEigenvalues M i :=
  (exists_spectral_gram M).choose_spec.choose_spec.2.2.1 i

theorem conjTranspose_mul_self_eq_gram (M : Matrix (Fin n) (Fin n) ℂ) :
    Mᴴ * M = gramUnitary M * diagonal (fun i => (gramEigenvalues M i : ℂ)) *
      star (gramUnitary M) :=
  (exists_spectral_gram M).choose_spec.choose_spec.2.2.2

theorem isUnit_det_of_mul_star {V : Matrix (Fin n) (Fin n) ℂ} (hV : V * star V = 1) :
    IsUnit V.det :=
  ⟨⟨V.det, (star V).det, by rw [← det_mul, hV, det_one],
    by rw [mul_comm, ← det_mul, hV, det_one]⟩, rfl⟩

theorem card_gramSupport (M : Matrix (Fin n) (Fin n) ℂ) :
    (univ.filter fun i => gramEigenvalues M i ≠ 0).card = M.rank := by
  classical
  have hV := gramUnitary_mul_star M
  have hV' : star (gramUnitary M) * star (star (gramUnitary M)) = 1 := by
    rw [star_star, gramUnitary_star_mul]
  rw [← Matrix.rank_conjTranspose_mul_self, conjTranspose_mul_self_eq_gram,
    rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_of_mul_star hV'),
    rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_of_mul_star hV), rank_diagonal,
    Fintype.card_subtype]
  congr 1
  ext i
  simp

theorem minor_smul (M : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (I J : Finset (Fin n)) :
    minor (c • M) I J = c ^ I.card * minor M I J := by
  by_cases h : J.card = I.card
  · rw [minor_eq_det _ rfl h, minor_eq_det _ rfl h]
    rw [show (c • M).submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin h) =
      c • M.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin h) from rfl, det_smul,
      Fintype.card_fin]
  · rw [minor_eq_zero_of_card_ne _ h, minor_eq_zero_of_card_ne _ h, mul_zero]

theorem sq_norm_minor_le_prod (M : Matrix (Fin n) (Fin n) ℂ) (I J : Finset (Fin n))
    (hI : I.card = (univ.filter fun i => gramEigenvalues M i ≠ 0).card) :
    ‖minor M I J‖ ^ 2 ≤ ∏ i ∈ univ.filter (fun i => gramEigenvalues M i ≠ 0),
      gramEigenvalues M i := by
  classical
  set μ := gramEigenvalues M
  set S := univ.filter fun i => μ i ≠ 0
  have hμ := gramEigenvalues_nonneg M
  have key : ∀ ε : ℝ, 0 < ε → ‖minor M I J‖ ^ 2 ≤ ∏ i ∈ S, (ε + μ i) := by
    intro ε hε
    set t : ℝ := 1 / ε with ht
    have htpos : 0 < t := by positivity
    have hsq : ((Real.sqrt t : ℂ) • M)ᴴ * ((Real.sqrt t : ℂ) • M) = (t : ℂ) • (Mᴴ * M) := by
      rw [conjTranspose_smul, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.star_def,
        Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt htpos.le]
    have h1 := re_det_one_add_conjTranspose_mul_self ((Real.sqrt t : ℂ) • M)
    rw [hsq, det_one_add_smul_gram (gramUnitary_mul_star M) (conjTranspose_mul_self_eq_gram M),
      ← Complex.ofReal_prod, Complex.ofReal_re] at h1
    have h2 := single_le_sum (f := fun p : Finset (Fin n) × Finset (Fin n) =>
      ‖minor ((Real.sqrt t : ℂ) • M) p.1 p.2‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ (I, J))
    rw [← h1, minor_smul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, ← pow_mul, mul_comm I.card 2, pow_mul,
      Real.sq_sqrt htpos.le] at h2
    have h3 : ∏ i, (1 + t * μ i) = t ^ S.card * ∏ i ∈ S, (ε + μ i) := by
      rw [← prod_subset (filter_subset (fun i => μ i ≠ 0) univ) fun i _ hi => ?_]
      · rw [← prod_const, ← prod_mul_distrib]
        refine prod_congr rfl fun i _ => ?_
        rw [ht]
        field_simp
      · have : μ i = 0 := by simpa [S] using hi
        rw [this, mul_zero, add_zero]
    rw [h3, hI] at h2
    have htS : 0 < t ^ S.card := by positivity
    exact le_of_mul_le_mul_left (by linarith) htS
  have hc : Continuous fun ε : ℝ => ∏ i ∈ S, (ε + μ i) :=
    continuous_finsetProd _ fun i _ => continuous_id.add continuous_const
  have hlim : Tendsto (fun ε : ℝ => ∏ i ∈ S, (ε + μ i)) (𝓝[>] 0) (𝓝 (∏ i ∈ S, μ i)) := by
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε => key ε hε)

noncomputable def polarFactor (M : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  M * gramUnitary M * diagonal (fun j => ((if gramEigenvalues M j = 0 then 0
    else 1 / Real.sqrt (gramEigenvalues M j) : ℝ) : ℂ)) * star (gramUnitary M)

theorem polarFactor_residual (M : Matrix (Fin n) (Fin n) ℂ) :
    (M - polarFactor M)ᴴ * (M - polarFactor M) = gramUnitary M * diagonal (fun j =>
      ((if gramEigenvalues M j = 0 then 0 else (Real.sqrt (gramEigenvalues M j) - 1) ^ 2 : ℝ) :
        ℂ)) *
        star (gramUnitary M) := by
  set V := gramUnitary M
  set μ := gramEigenvalues M
  set f : Fin n → ℝ := fun j => 1 - (if μ j = 0 then 0 else 1 / Real.sqrt (μ j)) with hf
  have hV1 := gramUnitary_star_mul M
  have hV2 := gramUnitary_mul_star M
  have hdiff : M - polarFactor M = M * V * diagonal (fun j => (f j : ℂ)) * star V := by
    have hd : diagonal (fun j => (f j : ℂ)) = 1 - diagonal (fun j => ((if μ j = 0 then 0
        else 1 / Real.sqrt (μ j) : ℝ) : ℂ)) := by
      ext i j
      rcases eq_or_ne i j with rfl | h
      · simp [hf]
      · simp [h]
    rw [hd, polarFactor, mul_sub, sub_mul, mul_one, mul_assoc M V (star V), hV2, mul_one]
  have hfh : (diagonal (fun j => (f j : ℂ)))ᴴ = diagonal (fun j => (f j : ℂ)) := by
    rw [diagonal_conjTranspose]
    congr 1
    funext j
    simp
  rw [hdiff]
  have e1 : (M * V * diagonal (fun j => (f j : ℂ)) * star V)ᴴ *
      (M * V * diagonal (fun j => (f j : ℂ)) * star V) =
      V * diagonal (fun j => (f j : ℂ)) * (star V * (Mᴴ * M) * V) *
        diagonal (fun j => (f j : ℂ)) * star V := by
    simp only [conjTranspose_mul, hfh, star_eq_conjTranspose, conjTranspose_conjTranspose]
    noncomm_ring
  rw [e1, conjTranspose_mul_self_eq_gram M]
  have e2 : star V * (V * diagonal (fun i => (μ i : ℂ)) * star V) * V =
      diagonal (fun i => (μ i : ℂ)) := by
    rw [show star V * (V * diagonal (fun i => (μ i : ℂ)) * star V) * V =
      (star V * V) * diagonal (fun i => (μ i : ℂ)) * (star V * V) by noncomm_ring, hV1,
      one_mul, mul_one]
  rw [e2, Matrix.mul_assoc V, Matrix.mul_assoc V, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 3
  funext j
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  by_cases hj : μ j = 0
  · simp [hf, hj]
  · have hs : 0 < Real.sqrt (μ j) :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne (gramEigenvalues_nonneg M j) (Ne.symm hj))
    have hss : Real.sqrt (μ j) * Real.sqrt (μ j) = μ j :=
      Real.mul_self_sqrt (gramEigenvalues_nonneg M j)
    simp only [hf, hj, ↓reduceIte]
    have key : ∀ s : ℝ, 0 < s → (1 - 1 / s) * (s * s) * (1 - 1 / s) = (s - 1) ^ 2 := by
      intro s hs'
      field_simp
    have h := key (Real.sqrt (μ j)) hs
    rw [hss] at h
    exact h

theorem log_scalar_nonneg {μ : ℝ} (hμ : 0 < μ) :
    0 ≤ Real.log (1 + μ) - Real.log 2 - Real.log μ / 2 := by
  have hs := Real.sqrt_pos.mpr hμ
  have hss : Real.sqrt μ * Real.sqrt μ = μ := Real.mul_self_sqrt hμ.le
  have h1 : 2 * Real.sqrt μ ≤ 1 + μ := by nlinarith [sq_nonneg (Real.sqrt μ - 1)]
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_mul two_ne_zero hs.ne', Real.log_sqrt hμ.le] at h2
  linarith

theorem log_scalar_residual_le {μ : ℝ} (hμ : 0 < μ) :
    Real.log (1 + (Real.sqrt μ - 1) ^ 2) ≤
      4 * (Real.log (1 + μ) - Real.log 2 - Real.log μ / 2) := by
  set s := Real.sqrt μ with hsdef
  have hs : 0 < s := Real.sqrt_pos.mpr hμ
  have hss : μ = s ^ 2 := (Real.sq_sqrt hμ.le).symm
  have hpoly : (1 + (s - 1) ^ 2) * (2 ^ 4 * s ^ 4) ≤ (1 + s ^ 2) ^ 4 := by
    have key : (1 + s ^ 2) ^ 4 - (1 + (s - 1) ^ 2) * (2 ^ 4 * s ^ 4) =
        (s - 1) ^ 2 * (s ^ 6 + s ^ 3 * (2 * (s - 9 / 4) ^ 2 + 15 / 8) + 7 * s ^ 2 + 2 * s + 1) := by
      ring
    have hpos : 0 ≤ (s - 1) ^ 2 * (s ^ 6 + s ^ 3 * (2 * (s - 9 / 4) ^ 2 + 15 / 8) +
        7 * s ^ 2 + 2 * s + 1) := by positivity
    linarith
  have h2 := Real.log_le_log (by positivity) hpoly
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at h2
  rw [hss, Real.log_pow]
  push_cast at h2 ⊢
  linarith

theorem re_det_one_add_residual (M : Matrix (Fin n) (Fin n) ℂ) :
    Real.log ((1 + (M - polarFactor M)ᴴ * (M - polarFactor M)).det.re) ≤
      4 * ∑ j ∈ univ.filter (fun i => gramEigenvalues M i ≠ 0),
        (Real.log (1 + gramEigenvalues M j) - Real.log 2 - Real.log (gramEigenvalues M j) / 2) := by
  classical
  have h := det_one_add_gram (M := M - polarFactor M) (gramUnitary_mul_star M)
    (polarFactor_residual M)
  rw [h, ← Complex.ofReal_prod, Complex.ofReal_re, Real.log_prod fun j _ => by
    split_ifs <;> positivity, mul_sum]
  rw [← sum_filter_add_sum_filter_not univ fun i => gramEigenvalues M i ≠ 0]
  have h0 : ∑ j ∈ univ.filter (fun i => ¬ gramEigenvalues M i ≠ 0),
      Real.log (1 + if gramEigenvalues M j = 0 then 0 else
        (Real.sqrt (gramEigenvalues M j) - 1) ^ 2) = 0 := by
    refine sum_eq_zero fun j hj => ?_
    have : gramEigenvalues M j = 0 := by simpa using hj
    simp [this]
  rw [h0, add_zero]
  refine sum_le_sum fun j hj => ?_
  have hj' : gramEigenvalues M j ≠ 0 := by simpa using hj
  simp only [hj', ↓reduceIte]
  exact log_scalar_residual_le (lt_of_le_of_ne (gramEigenvalues_nonneg M j) (Ne.symm hj'))

theorem log_re_det_one_add_gram_eq (M : Matrix (Fin n) (Fin n) ℂ) :
    Real.log ((1 + Mᴴ * M).det.re) = ∑ j ∈ univ.filter (fun i => gramEigenvalues M i ≠ 0),
      Real.log (1 + gramEigenvalues M j) := by
  classical
  rw [det_one_add_gram (gramUnitary_mul_star M) (conjTranspose_mul_self_eq_gram M),
    ← Complex.ofReal_prod, Complex.ofReal_re,
    Real.log_prod fun j _ => by linarith [gramEigenvalues_nonneg M j],
    ← sum_filter_add_sum_filter_not univ fun i => gramEigenvalues M i ≠ 0]
  have h0 : ∑ j ∈ univ.filter (fun i => ¬ gramEigenvalues M i ≠ 0),
      Real.log (1 + gramEigenvalues M j) = 0 := by
    refine sum_eq_zero fun j hj => ?_
    have : gramEigenvalues M j = 0 := by simpa using hj
    simp [this]
  rw [h0, add_zero]

theorem exists_minor_ne_zero_card_rank {L : Type*} [Field L] (A : Matrix (Fin n) (Fin n) L) :
    ∃ I J : Finset (Fin n), I.card = A.rank ∧ J.card = A.rank ∧ minor A I J ≠ 0 := by
  obtain ⟨R, S, -, -, h1, h2, h3⟩ := exists_minor_ne_zero A univ univ
  have hr := Matrix.rank_submatrix A (Equiv.subtypeUnivEquiv (mem_univ (α := Fin n)))
    (Equiv.subtypeUnivEquiv (mem_univ (α := Fin n)))
  refine ⟨R, S, h1.trans ?_, h2.trans (h1.trans ?_), h3⟩ <;> convert hr <;> rfl

theorem card_le_rank_of_minor_ne_zero {L : Type*} [Field L] (A : Matrix (Fin n) (Fin n) L)
    {R S : Finset (Fin n)} (h : minor A R S ≠ 0) : R.card ≤ A.rank := by
  obtain ⟨-, h2⟩ := (minor_ne_zero_iff A R S).mp h
  rw [← h2]
  exact Matrix.rank_submatrix_le _ _ _

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in
theorem rank_map_embedding (σ : K →+* ℂ) (A : Matrix (Fin n) (Fin n) K) :
    (A.map σ).rank = A.rank := by
  apply le_antisymm
  · obtain ⟨I, J, hI, -, h⟩ := exists_minor_ne_zero_card_rank (A.map σ)
    rw [minor_map] at h
    rw [← hI]
    exact card_le_rank_of_minor_ne_zero A fun h0 => h (by rw [h0, map_zero])
  · obtain ⟨I, J, hI, -, h⟩ := exists_minor_ne_zero_card_rank A
    rw [← hI]
    refine card_le_rank_of_minor_ne_zero (A.map σ) (S := J) ?_
    rw [minor_map]
    exact (map_ne_zero σ).mpr h

theorem finiteHeight_ge_finsum (A : Matrix (Fin n) (Fin n) K) {x : K} (hx : x ≠ 0)
    (hxA : ∀ v : FinitePlace K, v x ≤ maxMinorAbs v A) :
    ∑ᶠ v : FinitePlace K, Real.log (v x) ≤ finiteHeight A := by
  have hfin : (Function.support fun v : FinitePlace K => Real.log (v x)).Finite := by
    refine (FinitePlace.hasFiniteMulSupport hx).subset fun v hv => ?_
    intro h1
    exact hv (by show Real.log (v x) = 0; rw [show v x = 1 from h1, Real.log_one])
  exact finsum_le_finsum hfin (finite_support_log_maxMinorAbs A) fun v =>
    Real.log_le_log (FinitePlace.pos_iff.mpr hx) (hxA v)

theorem defect_bound (A : Matrix (Fin n) (Fin n) K) :
    finiteHeight A + ∑ σ : K →+* ℂ, ∑ j ∈ univ.filter (fun i => gramEigenvalues (A.map σ) i ≠ 0),
      (Real.log (1 + gramEigenvalues (A.map σ) j) - Real.log 2 -
        Real.log (gramEigenvalues (A.map σ) j) / 2) ≤
      2 * Module.finrank ℚ K * (graphHeight A - Real.log 2 / 2 * A.rank) := by
  classical
  obtain ⟨I, J, hI, hJ, hx⟩ := exists_minor_ne_zero_card_rank A
  set x := minor A I J
  have hσ : ∀ σ : K →+* ℂ, 2 * Real.log ‖σ x‖ ≤
      ∑ j ∈ univ.filter (fun i => gramEigenvalues (A.map σ) i ≠ 0),
        Real.log (gramEigenvalues (A.map σ) j) := by
    intro σ
    have hcard := card_gramSupport (A.map σ)
    rw [rank_map_embedding] at hcard
    have h := sq_norm_minor_le_prod (A.map σ) I J (hI.trans hcard.symm)
    rw [minor_map] at h
    have hpos : 0 < ‖σ x‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr hx)
    have h2 := Real.log_le_log (by positivity) h
    rw [Real.log_pow, Real.log_prod fun j hj => by simpa using hj] at h2
    push_cast at h2
    exact h2
  have hS : ∀ σ : K →+* ℂ, (univ.filter fun i => gramEigenvalues (A.map σ) i ≠ 0).card =
      A.rank := fun σ => (card_gramSupport (A.map σ)).trans (rank_map_embedding σ A)
  have hdet : ∀ σ : K →+* ℂ, Real.log ((1 + (A.map σ)ᴴ * A.map σ).det.re) =
      A.rank * Real.log 2 + (∑ j ∈ univ.filter (fun i => gramEigenvalues (A.map σ) i ≠ 0),
        Real.log (gramEigenvalues (A.map σ) j)) / 2 +
      ∑ j ∈ univ.filter (fun i => gramEigenvalues (A.map σ) i ≠ 0),
        (Real.log (1 + gramEigenvalues (A.map σ) j) - Real.log 2 -
          Real.log (gramEigenvalues (A.map σ) j) / 2) := by
    intro σ
    rw [log_re_det_one_add_gram_eq, sum_sub_distrib, sum_sub_distrib, sum_const, hS σ,
      nsmul_eq_mul, ← sum_div]
    ring
  have hprod := sum_log_embeddings_add_finsum_log x hx
  have hfin := finiteHeight_ge_finsum A hx fun v => abv_minor_le_maxMinorAbs v A I J
  have hsum := sum_le_sum fun σ (_ : σ ∈ (univ : Finset (K →+* ℂ))) => hσ σ
  rw [← mul_sum] at hsum
  have hcard : (Fintype.card (K →+* ℂ) : ℝ) = Module.finrank ℚ K := by
    exact_mod_cast NumberField.Embeddings.card K ℂ
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have htot : ∑ σ : K →+* ℂ, Real.log ((1 + (A.map σ)ᴴ * A.map σ).det.re) =
      Module.finrank ℚ K * (A.rank * Real.log 2) +
        (∑ σ : K →+* ℂ, ∑ j ∈ univ.filter (fun i => gramEigenvalues (A.map σ) i ≠ 0),
          Real.log (gramEigenvalues (A.map σ) j)) / 2 +
        ∑ σ : K →+* ℂ, ∑ j ∈ univ.filter (fun i => gramEigenvalues (A.map σ) i ≠ 0),
          (Real.log (1 + gramEigenvalues (A.map σ) j) - Real.log 2 -
            Real.log (gramEigenvalues (A.map σ) j) / 2) := by
    rw [sum_congr rfl fun σ _ => hdet σ, sum_add_distrib, sum_add_distrib, sum_const, card_univ,
      nsmul_eq_mul, hcard, ← sum_div]
  have hgh : graphHeight A * Module.finrank ℚ K =
      (∑ σ : K →+* ℂ, Real.log ((1 + (A.map σ)ᴴ * A.map σ).det.re)) / 2 + finiteHeight A := by
    rw [graphHeight_eq, div_mul_cancel₀ _ hd.ne']
  nlinarith

theorem residual_bound (A : Matrix (Fin n) (Fin n) K) :
    ∑ σ : K →+* ℂ, Real.log ((1 + (A.map σ - polarFactor (A.map σ))ᴴ *
      (A.map σ - polarFactor (A.map σ))).det.re) ≤
      8 * Module.finrank ℚ K * (graphHeight A - Real.log 2 / 2 * A.rank) := by
  have h1 := defect_bound A
  have h2 := finiteHeight_nonneg A
  have h3 := sum_le_sum fun σ (_ : σ ∈ (univ : Finset (K →+* ℂ))) =>
    re_det_one_add_residual (A.map σ)
  rw [← mul_sum] at h3
  linarith

end B0092
