module

public import B0198.Arithmetic.SharpWeight
public import B0198.Arithmetic.IdealCountRadius
public import B0198.Arithmetic.ModulusCancellation

public section

namespace B0198.Arithmetic

open NumberField Module Finset MeasureTheory Units.dirichletUnitTheorem
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]
variable {m : IntegralIdeal K} {B : logSpace K → ℝ} {z : ℂ} {C R : ℝ}

theorem rayMass_le_count (hs : SignedEstimate B sharpWeight z 1 C)
    (hr : 0 < R) (hR : residueRadius m ≤ R) (hc : 2 * C * (residueRadius m / R) ≤ ‖z‖)
    (J : IntegralIdeal K) (hj : IsCoprime J.val m.val) :
    rayMass m B * R ^ finrank ℚ K * (‖z‖ / 2) ≤
      rayCount m J (fun _ => True) (R ^ finrank ℚ K) := by
  let Y := R ^ finrank ℚ K
  have hp : 0 < Y := pow_pos hr _
  have he := hs.ray hj hr (show R ^ finrank ℚ K = Y from rfl) hR one_pos
    (by simp [sharpWeight]) (fun x hx => by simp [sharpWeight, hx.not_ge])
  have ht (I : IntegralIdeal K) (hI : I ∈ rayIdealSublevel m J Y) :
      sharpWeight (idealNorm I / Y) = 1 :=
    ite_eq_left ⟨div_pos (idealNorm_pos _) hp, (div_le_one hp).mpr
      ((mem_idealsUpTo hp.le I).mp (mem_filter.mp hI).1)⟩
  rw [one_mul, sum_congr rfl ht, sum_const, nsmul_eq_mul, mul_one, pow_one] at he
  let c := rayMass m B * Y
  have hpos : 0 < c := mul_pos (rayMass_pos m hs.2.2.1) hp
  have h := (norm_sub_norm_le (c • z) ((rayIdealSublevel m J Y).card : ℂ))
  rw [norm_sub_rev, norm_smul, Real.norm_eq_abs, abs_of_pos hpos, Complex.norm_natCast] at h
  have hr' : rayCount m J (fun _ => True) Y = ((rayIdealSublevel m J Y).card : ℝ) := by
    unfold rayCount rayIdealSublevel
    congr 2
    ext
    simp
  rw [hr']
  linarith only [h.trans he, mul_le_mul_of_nonneg_left hc hpos.le]

theorem total_rayMass_le [Fintype (RayClass m)] (hs : SignedEstimate B sharpWeight z 1 C)
    (hz : 0 < ‖z‖) (hr : 0 < R) (hR : residueRadius m ≤ R)
    (hc : 2 * C * (residueRadius m / R) ≤ ‖z‖) {D : ℝ}
    (hd : ((idealsUpTo K (R ^ finrank ℚ K)).card : ℝ) ≤ D * R * R ^ finrank ℚ K) :
    Fintype.card (RayClass m) * rayMass m B ≤ 2 * D / ‖z‖ * R := by
  let Y := R ^ finrank ℚ K
  have hp : 0 < Y := pow_pos hr _
  let F := rayIdeals (m := m) (fun _ => True) Y
  have h : univ.biUnion F ⊆ idealsUpTo K Y := by
    intro I hI
    obtain ⟨_, _, hi⟩ := mem_biUnion.mp hI
    simp only [F, rayIdeals, mem_filter] at hi
    exact hi.1
  have hu := (Nat.cast_le.mpr (card_le_card h)).trans hd
  unfold F at hu
  rw [ray_count_sum] at hu
  have hl := (sum_le_sum (s := univ) (fun c _ =>
    rayMass_le_count hs hr hR hc _ (representative_coprime c))).trans hu
  rw [sum_const, nsmul_eq_mul, card_univ] at hl
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hz]
  linarith only [hl]

theorem rayMass_compare (m : IntegralIdeal K) {B' : logSpace K → ℝ}
    (hb : 0 < ∫ t, B t) (hb' : 0 < ∫ t, B' t) :
    rayMass m B' = rayMass m B * ((∫ t, B t) / (∫ t, B' t)) := by
  unfold rayMass
  field_simp

end B0198.Arithmetic
