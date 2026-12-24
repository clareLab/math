module

public import B0092.Sofic.Minors
public import B0034.Height.LowerBound
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace B0092

open Finset Matrix B0034 B0034.Statements B0092.Statements NumberField

universe u v

theorem minor_map_ringHom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (I J : Finset (Fin n)) :
    minor (A.map f) I J = f (minor A I J) := by
  unfold minor
  split_ifs with h
  · rw [RingHom.map_det]
    rfl
  · rw [map_zero]

theorem conjTranspose_monomialMatrix_one {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (monomialMatrix π fun _ => (1 : ℂ))ᴴ = monomialMatrix π⁻¹ fun _ => 1 := by
  ext i j
  by_cases h : j = π i
  · subst h
    simp [monomialMatrix, Matrix.conjTranspose_apply]
  · have h' : i ≠ π.symm j := fun h' => h (by rw [h']; simp)
    simp [monomialMatrix, Matrix.conjTranspose_apply, h, h']

theorem graphHeight_monomialMatrix_one {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (π : Equiv.Perm (Fin n)) :
    graphHeight (monomialMatrix π fun _ => (1 : K)) = n / 2 * Real.log 2 := by
  have hmap : ∀ σ : K →+* ℂ, (monomialMatrix π fun _ => (1 : K)).map σ =
      monomialMatrix π fun _ => (1 : ℂ) := fun σ => by
    rw [monomialMatrix_map]
    simp
  have hct : (monomialMatrix π fun _ => (1 : ℂ))ᴴ * monomialMatrix π (fun _ => 1) = 1 := by
    rw [conjTranspose_monomialMatrix_one, monomialMatrix_mul, inv_mul_cancel]
    simp [monomialMatrix_one]
  have hdet : ((1 + (1 : Matrix (Fin n) (Fin n) ℂ)).det).re = 2 ^ n := by
    rw [← two_smul ℂ (1 : Matrix (Fin n) (Fin n) ℂ), Matrix.det_smul, Matrix.det_one, mul_one,
      Fintype.card_fin]
    have h2 : (2 : ℂ) ^ n = ((2 ^ n : ℝ) : ℂ) := by simp
    rw [h2, Complex.ofReal_re]
  have hfin : ∀ v : FinitePlace K, Real.log (univ.sup' univ_nonempty
      fun p : Finset (Fin n) × Finset (Fin n) =>
        v (minor (monomialMatrix π fun _ => (1 : K)) p.1 p.2)) = 0 := by
    intro v
    have hv : IsNonarchimedean (v ·) := FinitePlace.add_le v
    have e : (monomialMatrix π fun _ => (1 : K)) =
        (monomialMatrix π fun _ => (1 : ℤ)).map (Int.castRingHom K) := by
      rw [monomialMatrix_map]
      simp
    have hle : ∀ p : Finset (Fin n) × Finset (Fin n),
        v (minor (monomialMatrix π fun _ => (1 : K)) p.1 p.2) ≤ 1 := by
      intro p
      rw [e, minor_map_ringHom, eq_intCast]
      exact hv.apply_intCast_le_one (map_zero_le v 1) (map_one v) (map_neg_eq_map v)
    have h1 : univ.sup' univ_nonempty (fun p : Finset (Fin n) × Finset (Fin n) =>
        v (minor (monomialMatrix π fun _ => (1 : K)) p.1 p.2)) = 1 := by
      refine le_antisymm (sup'_le _ _ fun p _ => hle p) ?_
      have := le_sup' (fun p : Finset (Fin n) × Finset (Fin n) =>
        v (minor (monomialMatrix π fun _ => (1 : K)) p.1 p.2))
        (mem_univ ((∅ : Finset (Fin n)), (∅ : Finset (Fin n))))
      simp only [minor_empty, map_one] at this
      exact this
    rw [h1, Real.log_one]
  unfold graphHeight
  have hsum : ∑ σ : K →+* ℂ, Real.log ((1 + ((monomialMatrix π fun _ => (1 : K)).map σ)ᴴ *
      (monomialMatrix π fun _ => (1 : K)).map σ).det.re) =
        Module.finrank ℚ K * (n * Real.log 2) := by
    simp only [hmap, hct, hdet, Real.log_pow, sum_const, card_univ, nsmul_eq_mul]
    rw [NumberField.Embeddings.card K ℂ]
  rw [hsum, finsum_congr hfin, finsum_zero, add_zero]
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  field_simp

theorem numberField_ulift_rat : NumberField (ULift.{v} ℚ) := by
  have : CharZero (ULift.{v} ℚ) := ⟨fun a b h => by
    have := congrArg ULift.down h
    simpa using this⟩
  have : FiniteDimensional ℚ (ULift.{v} ℚ) := by
    refine Module.Finite.of_surjective (LinearMap.toSpanSingleton ℚ (ULift.{v} ℚ) 1)
      fun x => ⟨x.down, ?_⟩
    show x.down • (1 : ULift.{v} ℚ) = x
    rw [Rat.smul_def, mul_one]
    rfl
  exact { }

theorem sofic_iff_low_height (G : Type u) [Group G] :
    (IsSofic G ↔ ∀ (K : Type v) [Field K] [NumberField K] (F : Finset G) (ε : ℝ), 0 < ε →
      ∃ (n : ℕ) (A : G → Matrix (Fin n) (Fin n) K), 0 < n ∧ A 1 = 1 ∧
        (∀ g ∈ F, ∀ h ∈ F, ((A (g * h) - A g * A h).rank : ℝ) ≤ ε * n) ∧
        (∀ g ∈ F, g ≠ 1 → (n : ℝ) / 4 ≤ (A g - 1).rank) ∧
        ∀ g, graphHeight (A g) = n / 2 * Real.log 2) ∧
    (IsSofic G ↔ ∃ c : G → ℝ, (∀ g, g ≠ 1 → 0 < c g) ∧ ∀ (F : Finset G) (ε : ℝ), 0 < ε →
      ∃ (K : Type v) (_ : Field K) (_ : NumberField K) (n : ℕ)
        (A : G → Matrix (Fin n) (Fin n) K), 0 < n ∧ A 1 = 1 ∧
        (∀ g ∈ F, ∀ h ∈ F, ((A (g * h) - A g * A h).rank : ℝ) ≤ ε * n) ∧
        (∀ g ∈ F, g ≠ 1 → c g * n ≤ (A g - 1).rank) ∧
        ∀ g ∈ F, graphHeight (A g) ≤ (Real.log 2 / 2 + ε) * n) := by
  have h12 : IsSofic G → ∀ (K : Type v) [Field K] [NumberField K] (F : Finset G) (ε : ℝ),
      0 < ε → ∃ (n : ℕ) (A : G → Matrix (Fin n) (Fin n) K), 0 < n ∧ A 1 = 1 ∧
        (∀ g ∈ F, ∀ h ∈ F, ((A (g * h) - A g * A h).rank : ℝ) ≤ ε * n) ∧
        (∀ g ∈ F, g ≠ 1 → (n : ℝ) / 4 ≤ (A g - 1).rank) ∧
        ∀ g, graphHeight (A g) = n / 2 * Real.log 2 := by
    intro hs K _ _ F ε hε
    obtain ⟨n, σ, hn, hσ1, hdef, hsep⟩ := exists_perm_matrix_models hs K F hε
    refine ⟨n, fun g => monomialMatrix (σ g) fun _ => 1, hn, ?_, hdef, hsep,
      fun g => graphHeight_monomialMatrix_one (σ g)⟩
    show monomialMatrix (σ 1) (fun _ => (1 : K)) = 1
    rw [hσ1, monomialMatrix_one]
  have h23 : (∀ (K : Type v) [Field K] [NumberField K] (F : Finset G) (ε : ℝ),
      0 < ε → ∃ (n : ℕ) (A : G → Matrix (Fin n) (Fin n) K), 0 < n ∧ A 1 = 1 ∧
        (∀ g ∈ F, ∀ h ∈ F, ((A (g * h) - A g * A h).rank : ℝ) ≤ ε * n) ∧
        (∀ g ∈ F, g ≠ 1 → (n : ℝ) / 4 ≤ (A g - 1).rank) ∧
        ∀ g, graphHeight (A g) = n / 2 * Real.log 2) →
      ∃ c : G → ℝ, (∀ g, g ≠ 1 → 0 < c g) ∧ ∀ (F : Finset G) (ε : ℝ), 0 < ε →
        ∃ (K : Type v) (_ : Field K) (_ : NumberField K) (n : ℕ)
          (A : G → Matrix (Fin n) (Fin n) K), 0 < n ∧ A 1 = 1 ∧
          (∀ g ∈ F, ∀ h ∈ F, ((A (g * h) - A g * A h).rank : ℝ) ≤ ε * n) ∧
          (∀ g ∈ F, g ≠ 1 → c g * n ≤ (A g - 1).rank) ∧
          ∀ g ∈ F, graphHeight (A g) ≤ (Real.log 2 / 2 + ε) * n := by
    intro h2
    have := numberField_ulift_rat.{v}
    refine ⟨fun _ => 1 / 4, fun _ _ => by norm_num, fun F ε hε => ?_⟩
    obtain ⟨n, A, hn, hA1, hdef, hsep, hh⟩ := h2 (ULift.{v} ℚ) F ε hε
    refine ⟨ULift.{v} ℚ, inferInstance, inferInstance, n, A, hn, hA1, hdef,
      fun g hg hg1 => ?_, fun g _ => ?_⟩
    · show (1 / 4 : ℝ) * n ≤ (A g - 1).rank
      have := hsep g hg hg1
      linarith
    · rw [hh g]
      have : (0 : ℝ) ≤ ε * n := by positivity
      linarith
  have h31 : (∃ c : G → ℝ, (∀ g, g ≠ 1 → 0 < c g) ∧ ∀ (F : Finset G) (ε : ℝ), 0 < ε →
        ∃ (K : Type v) (_ : Field K) (_ : NumberField K) (n : ℕ)
          (A : G → Matrix (Fin n) (Fin n) K), 0 < n ∧ A 1 = 1 ∧
          (∀ g ∈ F, ∀ h ∈ F, ((A (g * h) - A g * A h).rank : ℝ) ≤ ε * n) ∧
          (∀ g ∈ F, g ≠ 1 → c g * n ≤ (A g - 1).rank) ∧
          ∀ g ∈ F, graphHeight (A g) ≤ (Real.log 2 / 2 + ε) * n) → IsSofic G := by
    rintro ⟨c, hc, h⟩
    refine isSofic_of_rank_models c hc fun F ε hε => ?_
    obtain ⟨K, _, _, n, A, hn, hA1, hdef, hsep, hh⟩ := h F (ε / 3) (by positivity)
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    refine ⟨K, inferInstance, n, A, hn, hA1, fun g hg g' hg' => ?_, hsep, fun g hg => ?_⟩
    · have := hdef g hg g' hg'
      have : ε / 3 * n ≤ ε * n := by nlinarith
      linarith
    · have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
      have hlog2' : (2 : ℝ) / 3 ≤ Real.log 2 := by
        have := Real.log_two_gt_d9
        norm_num at this
        linarith
      have h1 := log_minorCount_div_two_le_graphHeight (A g)
      have h2 := hh g hg
      rw [← Real.log_div_log, div_le_iff₀ hlog2]
      have hεn : (0 : ℝ) ≤ ε * n := by positivity
      have h3 := mul_le_mul_of_nonneg_left hlog2' hεn
      linarith
  exact ⟨⟨h12, fun h => h31 (h23 h)⟩, ⟨fun h => h23 (h12 h), h31⟩⟩

end B0092
