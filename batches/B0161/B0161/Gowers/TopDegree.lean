module

public import B0161.Poly.Expansion
public import B0161.Statements.Main

@[expose] public section

namespace B0161

open B0055 B0055.Statements
open B0057 hiding toCircle toCircle_add toCircle_zero toCircleHom toCircleHom_apply
  mixedDiff_comp_add mixedDiff_comp_hom mixedDiff_single cubeDiff_eq_mixedDiff
open Finset Function
open scoped BigOperators ComplexConjugate

noncomputable section

section

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem gowersNorm_pow_two_pow (s : ℕ) (f : G → ℂ) :
    gowersNorm s f ^ 2 ^ s = ‖gowersAvg s f‖ := by
  rw [gowersNorm_eq]
  have hn : (2 : ℝ) ^ s = ((2 ^ s : ℕ) : ℝ) := by push_cast; rfl
  rw [hn, Real.rpow_inv_natCast_pow (norm_nonneg _) (by positivity)]

theorem coe_norm_gowersAvg {s : ℕ} (hs : 1 ≤ s) (f : G → ℂ) :
    ((‖gowersAvg s f‖ : ℝ) : ℂ) = gowersAvg s f := by
  rw [norm_gowersAvg hs]
  exact (gowersAvg_eq_re hs f).symm

theorem norm_gowersInner_le_one {s : ℕ} (F : (Fin s → Bool) → G → ℂ)
    (hF : ∀ ω x, ‖F ω x‖ ≤ 1) : ‖gowersInner s F‖ ≤ 1 :=
  norm_expect_le_one _ fun x => norm_expect_le_one _ fun h => norm_cubeProduct_le_one F hF x h

theorem norm_gowersAvg_toCircle_le_one (s : ℕ) (P : G → UnitAddCircle) :
    ‖gowersAvg s (fun y => (AddCircle.toCircle (P y) : ℂ))‖ ≤ 1 :=
  norm_gowersInner_le_one _ fun _ x => by rw [Circle.norm_coe]

theorem gowersNorm_nonneg (s : ℕ) (f : G → ℂ) : 0 ≤ gowersNorm s f := by
  rw [gowersNorm_eq]
  exact Real.rpow_nonneg (norm_nonneg _) _

theorem gowersNorm_toCircle_le_one (s : ℕ) (P : G → UnitAddCircle) :
    gowersNorm s (fun y => (AddCircle.toCircle (P y) : ℂ)) ≤ 1 := by
  rw [gowersNorm_eq]
  exact Real.rpow_le_one (norm_nonneg _) (norm_gowersAvg_toCircle_le_one s P) (by positivity)

theorem norm_expect_toCircle_sub_le_gowersNorm (s : ℕ) (P Q : G → UnitAddCircle)
    (hQ : IsNonclassicalPoly s Q) :
    ‖𝔼 x, (AddCircle.toCircle (P x - Q x) : ℂ)‖ ≤
      gowersNorm (s + 1) (fun y => (AddCircle.toCircle (P y) : ℂ)) := by
  simp only [coe_toCircle_sub]
  exact norm_expect_mul_conj_le_gowersNorm (fun y => (AddCircle.toCircle (P y) : ℂ)) Q hQ

theorem exists_le_norm_expect_sub {J : Type*} [Fintype J] [Nonempty J] (P : G → UnitAddCircle)
    (R : J → G → UnitAddCircle) (c : ℝ)
    (hR : ∀ x, (c : ℂ) * (AddCircle.toCircle (P x) : ℂ) = 𝔼 j, (AddCircle.toCircle (R j x) : ℂ)) :
    ∃ j, c ≤ ‖𝔼 x, (AddCircle.toCircle (P x - R j x) : ℂ)‖ := by
  obtain ⟨j₀, -, hj₀⟩ := exists_max_image univ
    (fun j => ‖𝔼 x, (AddCircle.toCircle (P x - R j x) : ℂ)‖) univ_nonempty
  refine ⟨j₀, ?_⟩
  have e1 : ∀ j x, conj (AddCircle.toCircle (P x - R j x) : ℂ) =
      (AddCircle.toCircle (R j x) : ℂ) * conj (AddCircle.toCircle (P x) : ℂ) := by
    intro j x
    rw [← coe_toCircle_neg, neg_sub, coe_toCircle_sub]
  have e2 : ∀ x, (c : ℂ) * (AddCircle.toCircle (P x) : ℂ) *
      conj (AddCircle.toCircle (P x) : ℂ) = c := by
    intro x
    rw [mul_assoc, ← coe_toCircle_neg, ← coe_toCircle_add, add_neg_cancel, coe_toCircle_zero,
      mul_one]
  have key : (c : ℂ) = 𝔼 j, conj (𝔼 x, (AddCircle.toCircle (P x - R j x) : ℂ)) := by
    simp only [conj_expect, e1]
    rw [Finset.expect_comm]
    simp only [← Finset.expect_mul, ← hR, e2]
    exact (Finset.expect_const univ_nonempty _).symm
  calc c ≤ ‖(c : ℂ)‖ := by rw [Complex.norm_real]; exact Real.le_norm_self c
    _ = ‖𝔼 j, conj (𝔼 x, (AddCircle.toCircle (P x - R j x) : ℂ))‖ := by rw [← key]
    _ ≤ 𝔼 j, ‖conj (𝔼 x, (AddCircle.toCircle (P x - R j x) : ℂ))‖ :=
        RCLike.norm_expect_le (K := ℝ)
    _ ≤ 𝔼 _j : J, ‖𝔼 x, (AddCircle.toCircle (P x - R j₀ x) : ℂ)‖ :=
        expect_le_expect fun j _ => by rw [RCLike.norm_conj]; exact hj₀ j (mem_univ _)
    _ = _ := Finset.expect_const univ_nonempty _

end

theorem lowerDegreeExpansion : Statements.LowerDegreeExpansion := by
  intro p _ D n P hD hDp hP
  obtain ⟨k, rfl⟩ : ∃ k, D = k + 1 := ⟨D - 1, by omega⟩
  refine ⟨(Fin k → Fin n → ZMod p) × (Fin n → ZMod p), inferInstance,
    lowerDegreeTerm p k P, ?_, fun q => ?_, fun x => ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    ring
  · rw [Nat.add_sub_cancel]
    exact isNonclassicalPoly_lowerDegreeTerm hP hDp q
  · rw [gowersNorm_pow_two_pow, coe_norm_gowersAvg (Nat.succ_pos k)]
    exact gowersAvg_mul_toCircle_eq_expect hP hDp x

theorem topDegreeCorrelation :
    ∀ (p : ℕ) [Fact p.Prime] (D n : ℕ) (P : (Fin n → ZMod p) → UnitAddCircle),
      1 ≤ D → D < p → IsNonclassicalPoly D P →
      (∃ Q : (Fin n → ZMod p) → UnitAddCircle, IsNonclassicalPoly (D - 1) Q ∧
        gowersNorm D (fun y => (AddCircle.toCircle (P y) : ℂ)) ^ 2 ^ D ≤
          ‖𝔼 x, (AddCircle.toCircle (P x - Q x) : ℂ)‖) ∧
      ∀ Q : (Fin n → ZMod p) → UnitAddCircle, IsNonclassicalPoly (D - 1) Q →
        ‖𝔼 x, (AddCircle.toCircle (P x - Q x) : ℂ)‖ ≤
          gowersNorm D (fun y => (AddCircle.toCircle (P y) : ℂ)) := by
  intro p _ D n P hD hDp hP
  refine ⟨?_, fun Q hQ => ?_⟩
  · obtain ⟨J, _, R, hJ, hRdeg, hR⟩ := lowerDegreeExpansion p D n P hD hDp hP
    have : Nonempty J := Fintype.card_pos_iff.1 (hJ ▸ pow_pos (Fact.out : p.Prime).pos _)
    obtain ⟨j, hj⟩ := exists_le_norm_expect_sub P R _ hR
    exact ⟨R j, hRdeg j, hj⟩
  · have h := norm_expect_toCircle_sub_le_gowersNorm (D - 1) P Q hQ
    rwa [Nat.sub_add_cancel hD] at h

end

end B0161
