module

public import B0092.Rigidity.Classes
public import B0092.Rigidity.Covering
public import B0092.Rigidity.Perturbation
public import B0092.Rigidity.PartialIsometry
public import B0092.Orth.Cube
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Combinatorics.Pigeonhole

@[expose] public section

namespace B0092

open Finset Matrix B0034 B0034.Statements NumberField

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem log_re_det_residual_eq (M : Matrix (Fin n) (Fin n) ℂ) :
    Real.log ((1 + (M - polarFactor M)ᴴ * (M - polarFactor M)).det.re) =
      ∑ j, Real.log (1 + (if gramEigenvalues M j = 0 then 0 else
        (Real.sqrt (gramEigenvalues M j) - 1) ^ 2)) := by
  have hpos : ∀ j, 0 < 1 + (if gramEigenvalues M j = 0 then 0 else
      (Real.sqrt (gramEigenvalues M j) - 1) ^ 2) := fun j => by
    split_ifs <;> positivity
  rw [det_one_add_gram (gramUnitary_mul_star M) (polarFactor_residual M), ← Complex.ofReal_prod,
    Complex.ofReal_re, Real.log_prod fun j _ => (hpos j).ne']

theorem exists_fin_map_polar (M : Matrix (Fin n) (Fin n) ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ N : ℕ, (N : ℝ) ≤ Real.exp (8 * Real.log (8 / δ ^ 2) / δ ^ 2 *
      Real.log ((1 + (M - polarFactor M)ᴴ * (M - polarFactor M)).det.re)) ∧
      ∃ f : (Fin n → Bool) → Fin N, ∀ x x', f x = f x' →
        ∑ i, ‖((M - polarFactor M) *ᵥ (indicatorVector x - indicatorVector x')) i‖ ^ 2 ≤
          17 * δ ^ 2 * n := by
  rw [log_re_det_residual_eq]
  refine exists_fin_map_residual (M - polarFactor M) (gramUnitary M) _
    (gramUnitary_mul_star M) (fun j => ?_) (polarFactor_residual M) hδ hδ1
  split_ifs
  · exact le_refl _
  · exact sq_nonneg _

theorem sum_norm_sq_polarFactor_mulVec_le (M : Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ) :
    ∑ i, ‖(polarFactor M *ᵥ z) i‖ ^ 2 ≤ ∑ i, ‖z i‖ ^ 2 := by
  rw [sum_norm_sq_mulVec_eq (polarFactor_conjTranspose_mul M) z,
    ← sum_norm_sq_star_mulVec (gramUnitary_mul_star M) z]
  refine sum_le_sum fun k _ => ?_
  split_ifs
  · rw [zero_mul]
    exact sq_nonneg _
  · rw [one_mul]

theorem sum_norm_sq_indicatorVector_sub_eq (x g : Fin n → Bool) :
    ∑ k, ‖(indicatorVector x - indicatorVector g : Fin n → ℂ) k‖ ^ 2 = hammingDist x g := by
  unfold hammingDist
  rw [card_filter]
  push_cast
  refine sum_congr rfl fun k _ => ?_
  simp only [Pi.sub_apply, indicatorVector]
  cases x k <;> cases g k <;> simp

omit [NumberField K] in
theorem map_indicatorVector (σ : K →+* ℂ) (x : Fin n → Bool) :
    σ ∘ (indicatorVector x : Fin n → K) = indicatorVector x := by
  funext j
  simp only [Function.comp_apply, indicatorVector]
  split_ifs <;> simp

omit [NumberField K] in
theorem isIntegral_indicatorVector (x : Fin n → Bool) (j : Fin n) :
    IsIntegral ℤ ((indicatorVector x : Fin n → K) j) := by
  simp only [indicatorVector]
  split_ifs
  · exact isIntegral_one
  · exact isIntegral_zero

theorem hammingDist_update_le (x : Fin n → Bool) (i : Fin n) (b : Bool) :
    hammingDist (Function.update x i b) x ≤ 1 := by
  unfold hammingDist
  calc (univ.filter fun j => Function.update x i b j ≠ x j).card ≤ ({i} : Finset (Fin n)).card :=
        card_le_card fun j hj => by
          rw [mem_filter] at hj
          rw [mem_singleton]
          by_contra hji
          exact hj.2 (Function.update_of_ne hji _ _)
    _ = 1 := card_singleton i

theorem norm_sub_sq_le (a b : ℂ) : ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := norm_sub_le a b
  have h0 := norm_nonneg (a - b)
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg a, norm_nonneg b]

omit [NumberField K] in
theorem polarEntry_cube_apply (A : Matrix (Fin n) (Fin n) K) (i : Fin n) (x : Fin n → Bool)
    (σ : K →+* ℂ) :
    (∑ j, if x j then polarEntry A i j else 0) σ =
      (polarFactor (A.map σ) *ᵥ indicatorVector x) i := by
  rw [Finset.sum_apply]
  simp only [mulVec, dotProduct, indicatorVector]
  refine sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [mul_one]
    rfl
  · simp

theorem exists_common_point (A : Matrix (Fin n) (Fin n) K) (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) :
    ∃ (y : Fin n → (K →+* ℂ) → ℂ) (lam : Fin n → (Fin n → Bool) → 𝓞 K),
      ∑ i, (∑ x : Fin n → Bool, meanSqNorm ((∑ j, if x j then polarEntry A i j else 0) - y i -
        canonicalEmbedding K (lam i x : K))) / 2 ^ n ≤
      2 * Real.sqrt (n * (finiteHeight A + 8 * Real.log (8 / δ ^ 2) / δ ^ 2 *
        ∑ σ : K →+* ℂ, Real.log ((1 + (A.map σ - polarFactor (A.map σ))ᴴ *
          (A.map σ - polarFactor (A.map σ))).det.re)) / 2) + 34 * δ ^ 2 * n := by
  classical
  obtain ⟨Mt, hMt⟩ : ∃ Mt : ℝ, Mt = finiteHeight A + 8 * Real.log (8 / δ ^ 2) / δ ^ 2 *
      ∑ σ : K →+* ℂ, Real.log ((1 + (A.map σ - polarFactor (A.map σ))ᴴ *
        (A.map σ - polarFactor (A.map σ))).det.re) := ⟨_, rfl⟩
  rw [← hMt]
  obtain ⟨N0, hN0, f0, hf0⟩ := exists_fin_map_integral A
  have hres := fun σ : K →+* ℂ => exists_fin_map_polar (A.map σ) hδ hδ1
  choose Nσ hNσ fσ hfσ using hres
  obtain ⟨F, hF⟩ : ∃ F : (Fin n → Bool) → Fin N0 × ((σ : K →+* ℂ) → Fin (Nσ σ)),
      F = fun x => (f0 (indicatorVector x), fun σ => fσ σ x) := ⟨_, rfl⟩
  have hcardC : (Fintype.card (Fin N0 × ((σ : K →+* ℂ) → Fin (Nσ σ))) : ℝ) ≤ Real.exp Mt := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Nat.cast_mul,
      Nat.cast_prod]
    rw [hMt, Real.exp_add, mul_sum, Real.exp_sum]
    exact mul_le_mul hN0 (prod_le_prod₀ (fun σ _ => Nat.cast_nonneg _) fun σ _ => hNσ σ)
      (prod_nonneg fun σ _ => Nat.cast_nonneg _) (Real.exp_pos _).le
  have hCpos : (0 : ℝ) < Fintype.card (Fin N0 × ((σ : K →+* ℂ) → Fin (Nσ σ))) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨F fun _ => false⟩
  have hcube : (Fintype.card (Fin n → Bool) : ℝ) = 2 ^ n := by simp
  obtain ⟨c0, -, hc0⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := (univ : Finset (Fin n → Bool))) (t := univ) (f := F)
    (b := (2 : ℝ) ^ n / Fintype.card (Fin N0 × ((σ : K →+* ℂ) → Fin (Nσ σ))))
    (fun _ _ => mem_univ _) ⟨F fun _ => false, mem_univ _⟩ (by
      rw [card_univ, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hCpos.ne', hcube])
  obtain ⟨G, hGdef⟩ : ∃ G : Finset (Fin n → Bool), G = univ.filter fun x => F x = c0 :=
    ⟨_, rfl⟩
  rw [← hGdef] at hc0
  have hGmem : ∀ g ∈ G, F g = c0 := fun g hg => by rw [hGdef] at hg; exact (mem_filter.mp hg).2
  have hGlow : 2 ^ n * Real.exp (-Mt) ≤ (G.card : ℝ) := by
    refine le_trans ?_ hc0
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by positivity) hCpos hcardC
  have hGpos : (0 : ℝ) < G.card := lt_of_lt_of_le (by positivity) hGlow
  have hG : G.Nonempty := card_pos.mp (by exact_mod_cast hGpos)
  have hmin := fun x : Fin n → Bool => exists_min_image G (fun g => hammingDist x g) hG
  choose gx hgxG hgxmin using hmin
  obtain ⟨Z, hZ⟩ : ∃ Z : (Fin n → Bool) → ℝ, Z = fun x => (hammingDist x (gx x) : ℝ) :=
    ⟨_, rfl⟩
  have hZle : ∀ x u, hammingDist x u ≤ 1 → Z u ≤ Z x + 1 := by
    intro x u hxu
    rw [hZ]
    have h1 := hgxmin u (gx x) (hgxG x)
    have h2 := hammingDist_triangle u x (gx x)
    rw [hammingDist_comm u x] at h2
    have : hammingDist u (gx u) ≤ hammingDist x (gx x) + 1 := by omega
    show (hammingDist u (gx u) : ℝ) ≤ hammingDist x (gx x) + 1
    exact_mod_cast this
  have hZb : ∀ x i b, |Z (Function.update x i b) - Z x| ≤ 1 := by
    intro x i b
    have h1 := hammingDist_update_le x i b
    have h2 : hammingDist x (Function.update x i b) ≤ 1 := by rwa [hammingDist_comm]
    rw [abs_le]
    constructor
    · linarith [hZle _ _ h1]
    · linarith [hZle _ _ h2]
  have hZ0 : ∀ x, 0 ≤ Z x := fun x => by rw [hZ]; positivity
  have hZG : ∀ g ∈ G, Z g = 0 := by
    intro g hg
    rw [hZ]
    have := hgxmin g g hg
    rw [hammingDist_self] at this
    simp only
    exact_mod_cast Nat.le_zero.mp this
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (∑ x, Z x) / 2 ^ n := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; exact div_nonneg (sum_nonneg fun x _ => hZ0 x) (by positivity)
  have htail := card_le_cube_lower_tail Z hZb hn ht0
  rw [← ht, sub_self] at htail
  have hGsub : G ⊆ univ.filter fun x => Z x ≤ 0 := fun g hg => by
    rw [mem_filter]
    exact ⟨mem_univ _, (hZG g hg).le⟩
  have hcardG : (G.card : ℝ) ≤ 2 ^ n * Real.exp (-2 * t ^ 2 / n) :=
    le_trans (by exact_mod_cast card_le_card hGsub) htail
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hexp : Real.exp (-Mt) ≤ Real.exp (-2 * t ^ 2 / n) := by
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    have := hGlow.trans hcardG
    exact le_of_mul_le_mul_left this h2n
  rw [Real.exp_le_exp] at hexp
  have ht2 : t ^ 2 ≤ n * Mt / 2 := by
    rw [neg_mul, neg_div, neg_le_neg_iff, div_le_iff₀ hn'] at hexp
    linarith
  have htsqrt : t ≤ Real.sqrt (n * Mt / 2) := (le_abs_self t).trans (Real.abs_le_sqrt ht2)
  obtain ⟨x0, hx0⟩ := hG
  have hint : ∀ x i, IsIntegral ℤ ((A *ᵥ (indicatorVector (gx x) - indicatorVector x0)) i) := by
    intro x i
    have hF1 : F (gx x) = F x0 := by rw [hGmem _ (hgxG x), hGmem _ hx0]
    rw [hF] at hF1
    have h1 := congrArg Prod.fst hF1
    simp only at h1
    rw [mulVec_sub]
    exact hf0 _ _ (isIntegral_indicatorVector _) (isIntegral_indicatorVector _) h1 i
  refine ⟨fun i σ => (polarFactor (A.map σ) *ᵥ indicatorVector x0) i,
    fun i x => ⟨(A *ᵥ (indicatorVector (gx x) - indicatorVector x0)) i, hint x i⟩, ?_⟩
  have hd : (0 : ℝ) < Module.finrank ℚ K := finrank_pos_real
  have hx : ∀ x : Fin n → Bool, ∑ i, meanSqNorm ((∑ j, if x j then polarEntry A i j else 0) -
      (fun σ : K →+* ℂ => (polarFactor (A.map σ) *ᵥ indicatorVector x0) i) -
      canonicalEmbedding K (((⟨(A *ᵥ (indicatorVector (gx x) - indicatorVector x0)) i,
        hint x i⟩ : 𝓞 K)) : K)) ≤ 2 * Z x + 34 * δ ^ 2 * n := by
    intro x
    have hF1 : F (gx x) = F x0 := by rw [hGmem _ (hgxG x), hGmem _ hx0]
    rw [hF] at hF1
    have hσeq : ∀ σ, fσ σ (gx x) = fσ σ x0 := fun σ => by
      have h1 := congrArg Prod.snd hF1
      simp only at h1
      exact congrFun h1 σ
    have hσ : ∀ σ : K →+* ℂ, ∑ i, ‖((∑ j, if x j then polarEntry A i j else 0) -
        (fun σ : K →+* ℂ => (polarFactor (A.map σ) *ᵥ indicatorVector x0) i) -
        canonicalEmbedding K (((⟨(A *ᵥ (indicatorVector (gx x) - indicatorVector x0)) i,
          hint x i⟩ : 𝓞 K)) : K)) σ‖ ^ 2 ≤ 2 * Z x + 34 * δ ^ 2 * n := by
      intro σ
      obtain ⟨U, hU⟩ : ∃ U, U = polarFactor (A.map σ) := ⟨_, rfl⟩
      obtain ⟨R, hR⟩ : ∃ R, R = A.map σ - U := ⟨_, rfl⟩
      have hcomp : (fun j => σ ((indicatorVector (gx x) - indicatorVector x0 : Fin n → K) j)) =
          (indicatorVector (gx x) - indicatorVector x0 : Fin n → ℂ) := by
        funext j
        rw [Pi.sub_apply, map_sub, Pi.sub_apply]
        have h1 := congrFun (map_indicatorVector σ (gx x)) j
        have h2 := congrFun (map_indicatorVector σ x0) j
        simp only [Function.comp_apply] at h1 h2
        rw [h1, h2]
      have hsplit : ∀ v : Fin n → ℂ, A.map σ *ᵥ v = U *ᵥ v + R *ᵥ v := fun v => by
        rw [hR, sub_mulVec]
        abel
      have hterm : ∀ i, ((∑ j, if x j then polarEntry A i j else 0) -
          (fun σ : K →+* ℂ => (polarFactor (A.map σ) *ᵥ indicatorVector x0) i) -
          canonicalEmbedding K (((⟨(A *ᵥ (indicatorVector (gx x) - indicatorVector x0)) i,
            hint x i⟩ : 𝓞 K)) : K)) σ =
          (U *ᵥ (indicatorVector x - indicatorVector (gx x))) i -
            (R *ᵥ (indicatorVector (gx x) - indicatorVector x0)) i := by
        intro i
        rw [Pi.sub_apply, Pi.sub_apply, polarEntry_cube_apply, canonicalEmbedding.apply_at]
        change _ - (polarFactor (A.map σ) *ᵥ indicatorVector x0) i -
          σ ((A *ᵥ (indicatorVector (gx x) - indicatorVector x0)) i) = _
        rw [RingHom.map_mulVec, Function.comp_def, hcomp, hsplit, ← hU]
        simp only [mulVec_sub, Pi.add_apply, Pi.sub_apply]
        ring
      simp only [hterm]
      calc ∑ i, ‖(U *ᵥ (indicatorVector x - indicatorVector (gx x))) i -
            (R *ᵥ (indicatorVector (gx x) - indicatorVector x0)) i‖ ^ 2 ≤
            ∑ i, (2 * ‖(U *ᵥ (indicatorVector x - indicatorVector (gx x))) i‖ ^ 2 +
              2 * ‖(R *ᵥ (indicatorVector (gx x) - indicatorVector x0)) i‖ ^ 2) :=
            sum_le_sum fun i _ => norm_sub_sq_le _ _
        _ = 2 * ∑ i, ‖(U *ᵥ (indicatorVector x - indicatorVector (gx x))) i‖ ^ 2 +
              2 * ∑ i, ‖(R *ᵥ (indicatorVector (gx x) - indicatorVector x0)) i‖ ^ 2 := by
            rw [sum_add_distrib, mul_sum, mul_sum]
        _ ≤ 2 * Z x + 2 * (17 * δ ^ 2 * n) := by
            have h1 := sum_norm_sq_polarFactor_mulVec_le (A.map σ)
              (indicatorVector x - indicatorVector (gx x))
            rw [sum_norm_sq_indicatorVector_sub_eq, ← hU] at h1
            have h2 := hfσ σ (gx x) x0 (hσeq σ)
            rw [← hU, ← hR] at h2
            have hZx : Z x = hammingDist x (gx x) := by rw [hZ]
            rw [hZx]
            linarith
        _ = 2 * Z x + 34 * δ ^ 2 * n := by ring
    unfold meanSqNorm
    rw [← sum_div, sum_comm, div_le_iff₀ hd]
    calc ∑ σ : K →+* ℂ, ∑ i, ‖((∑ j, if x j then polarEntry A i j else 0) -
          (fun σ : K →+* ℂ => (polarFactor (A.map σ) *ᵥ indicatorVector x0) i) -
          canonicalEmbedding K (((⟨(A *ᵥ (indicatorVector (gx x) - indicatorVector x0)) i,
            hint x i⟩ : 𝓞 K)) : K)) σ‖ ^ 2 ≤ ∑ _σ : K →+* ℂ, (2 * Z x + 34 * δ ^ 2 * n) :=
          sum_le_sum fun σ _ => hσ σ
      _ = (2 * Z x + 34 * δ ^ 2 * n) * Module.finrank ℚ K := by
          rw [sum_const, card_univ, nsmul_eq_mul, card_embeddings_real, mul_comm]
  rw [← sum_div, sum_comm, div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)]
  calc ∑ x : Fin n → Bool, ∑ i, meanSqNorm ((∑ j, if x j then polarEntry A i j else 0) -
        (fun σ : K →+* ℂ => (polarFactor (A.map σ) *ᵥ indicatorVector x0) i) -
        canonicalEmbedding K (((⟨(A *ᵥ (indicatorVector (gx x) - indicatorVector x0)) i,
          hint x i⟩ : 𝓞 K)) : K)) ≤ ∑ x : Fin n → Bool, (2 * Z x + 34 * δ ^ 2 * n) :=
        sum_le_sum fun x _ => hx x
    _ = 2 * (t * 2 ^ n) + 34 * δ ^ 2 * n * 2 ^ n := by
        rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, hcube, ht,
          div_mul_cancel₀ _ (by positivity : (2 : ℝ) ^ n ≠ 0)]
        ring
    _ ≤ (2 * Real.sqrt (n * Mt / 2) + 34 * δ ^ 2 * n) * 2 ^ n := by
        have h2n : (0 : ℝ) < 2 ^ n := by positivity
        nlinarith [mul_le_mul_of_nonneg_right htsqrt h2n.le]

end B0092
