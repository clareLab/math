module

public import B0198.Arithmetic.RayMassBound

@[expose] public section

namespace B0198.Arithmetic

open NumberField Module Finset Units.dirichletUnitTheorem
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]
variable {m : IntegralIdeal K} {B : logSpace K → ℝ} {z : ℂ} {A Y R C : ℝ} {p : ℕ}

noncomputable def weightedSum (χ : RayCharacter K) (W : ℝ → ℂ) (Y : ℝ) :=
  ∑ᶠ I : IntegralIdeal K, W (idealNorm I / Y) * χ.value I.val

variable {W : ℝ → ℂ}

theorem weightedSum_cutoff (χ : RayCharacter K) (ha : 0 < A) (hy : 0 < Y)
    (hw : ∀ x, A < x → W x = 0) :
    weightedSum χ W Y = ∑ I ∈ idealsUpTo K (A * Y), W (idealNorm I / Y) * χ.value I.val := by
  apply finsum_eq_sum_of_support_subset
  intro I hI
  rw [mem_coe, mem_idealsUpTo (mul_pos ha hy).le]
  by_contra! h
  exact hI (by simp [hw _ ((lt_div_iff₀ hy).mpr h)])

theorem weightedSum_trivial (χ : RayCharacter K) (ha : 0 < A) (hy : 0 < Y)
    (hw : ∀ x, A < x → W x = 0) (hc : ∀ x, ‖W x‖ ≤ C) :
    ‖weightedSum χ W Y‖ ≤ ((idealsUpTo K (A * Y)).card : ℝ) * C := by
  rw [weightedSum_cutoff χ ha hy hw, ← nsmul_eq_mul, ← sum_const]
  refine (norm_sum_le _ _).trans (sum_le_sum fun I _ => ?_)
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one I)).trans (hc _)

theorem weightedSum_classes (χ : RayCharacter K) (hm : χ.modulus = m)
    [Fintype (RayClass m)] (ha : 0 < A) (hy : 0 < Y)
    (hw : ∀ x, A < x → W x = 0) :
    weightedSum χ W Y = ∑ c : RayClass m,
      (∑ I ∈ rayIdealSublevel m (representative c) (A * Y), W (idealNorm I / Y)) *
        χ.value (representative c).val := by
  subst m
  let F := rayIdeals (m := χ.modulus) (fun _ => True) (A * Y)
  let g (I : IntegralIdeal K) := W (idealNorm I / Y) * χ.value I.val
  have he : univ.biUnion F =
      (idealsUpTo K (A * Y)).filter fun I => IsCoprime I.val χ.modulus.val := by
    ext I
    simp only [F, rayIdeals, mem_biUnion, mem_filter]
    constructor
    · rintro ⟨c, _, hi, _, hr⟩
      exact ⟨hi, hr.coprime (representative_coprime c)⟩
    · rintro ⟨hi, hc⟩
      exact ⟨classOfIdeal _ _ hc, mem_univ _, hi, trivial, representative_classOfIdeal hc⟩
  have hs : ∑ I ∈ univ.biUnion F, g I = ∑ I ∈ idealsUpTo K (A * Y), g I := by
    rw [he]
    exact sum_subset (filter_subset _ _) fun I hi hh => by
      unfold g
      rw [χ.vanishes I (fun h => hh (mem_filter.mpr ⟨hi, h⟩)), mul_zero]
  rw [weightedSum_cutoff χ ha hy hw, ← hs, sum_biUnion (rayIdeals_disjoint _ _ _)]
  refine sum_congr rfl fun c _ => ?_
  have h : F c = rayIdealSublevel χ.modulus (representative c) (A * Y) := by
    ext; simp [F, rayIdeals, rayIdealSublevel]
  unfold F at h
  rw [sum_mul, h]
  exact sum_congr rfl fun I hI => congrArg (W (idealNorm I / Y) * ·)
    (χ.eq_of_rayEquivalent (mem_filter.mp hI).2.2)

theorem weightedSum_bound (χ : RayCharacter K) (hm : χ.modulus = m)
    [Fintype (RayClass m)] (hn : χ.Nonprincipal) (h : SignedEstimate B W z p C)
    (hr : 0 < R) (hy : R ^ finrank ℚ K = Y) (hR : residueRadius m ≤ R)
    (ha : 0 < A) (h0 : W 0 = 0) (hw : ∀ x, A < x → W x = 0) :
    ‖weightedSum χ W Y‖ ≤ Fintype.card (RayClass m) *
      (rayMass m B * Y * (C * (residueRadius m / R) ^ p)) := by
  let a := (rayMass m B * Y) • z
  let g (c : RayClass m) := ∑ I ∈ rayIdealSublevel m (representative c) (A * Y),
    W (idealNorm I / Y)
  let f (c : RayClass m) := χ.value (representative c).val
  have he : weightedSum χ W Y = ∑ c, (g c - a) * f c := by
    rw [weightedSum_classes χ hm ha (hy ▸ pow_pos hr _) hw]
    simp only [sub_mul, sum_sub_distrib, ← mul_sum]
    rw [show ∑ c, f c = 0 from rayClass_sum_zero χ hm hn, mul_zero, sub_zero]
  rw [he, ← card_univ, ← nsmul_eq_mul, ← sum_const]
  refine (norm_sum_le _ _).trans (sum_le_sum fun c _ => ?_)
  have hf : ‖f c‖ = 1 := χ.norm_eq _ (by rw [hm]; exact representative_coprime c)
  rw [norm_mul, hf, mul_one]
  exact h.ray (representative_coprime c) hr hy hR ha h0 hw

end B0198.Arithmetic
