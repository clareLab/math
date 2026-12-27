module

public import B0078.Bundles.ClassPhi

@[expose] public section

open Module Function
open scoped nonZeroDivisors WithZero

namespace B0078

noncomputable section

namespace Curve

open IsDedekindDomain KMod DetClass WeierstrassCurve.Affine

theorem finrank_ΩV_zero : finrank K (ΩV KMod.zero) = 0 := by
  have h := finrank_ΩV_sum KMod.zero KMod.zero
  rw [finrank_ΩV_congr (Iso.zeroSum KMod.zero KMod.zero)] at h
  omega

theorem χΦ_zero : χΦ KMod.zero = 0 := by
  have h := χΦ_sum KMod.zero KMod.zero
  rw [χΦ_congr (Iso.zeroSum KMod.zero KMod.zero)] at h
  linarith

theorem cΦ_zero : cΦ KMod.zero = 1 := by
  have h := cΦ_sum KMod.zero KMod.zero
  rw [cΦ_congr (Iso.zeroSum KMod.zero KMod.zero)] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

theorem finrank_ΩV_copies (n : ℕ) (V : KMod) :
    finrank K (ΩV (copies (n + 1) V)) = (n + 1) * finrank K (ΩV V) := by
  induction n with
  | zero =>
    change finrank K (ΩV (sum KMod.zero V)) = _
    rw [finrank_ΩV_sum, finrank_ΩV_zero]; ring
  | succ n ih =>
    change finrank K (ΩV (sum (copies (n + 1) V) V)) = _
    rw [finrank_ΩV_sum, ih]; ring

theorem χΦ_copies (n : ℕ) (V : KMod) : χΦ (copies (n + 1) V) = (n + 1) * χΦ V := by
  induction n with
  | zero =>
    change χΦ (sum KMod.zero V) = _
    rw [χΦ_sum, χΦ_zero]; push_cast; ring
  | succ n ih =>
    change χΦ (sum (copies (n + 1) V) V) = _
    rw [χΦ_sum, ih]; push_cast; ring

theorem cΦ_copies (n : ℕ) (V : KMod) : cΦ (copies (n + 1) V) = cΦ V ^ (n + 1) := by
  induction n with
  | zero =>
    change cΦ (sum KMod.zero V) = _
    rw [cΦ_sum, cΦ_zero, mul_one, zero_add, pow_one]
  | succ n ih =>
    change cΦ (sum (copies (n + 1) V) V) = _
    rw [cΦ_sum, ih, pow_succ (cΦ V) (n + 1)]
    exact mul_comm _ _

lemma p_nonsingular : W.toAffine.Nonsingular 3 5 := by
  rw [nonsingular_iff, equation_iff]
  refine ⟨by simp [W]; norm_num, Or.inr (by simp [W]; norm_num)⟩

def pt : W.toAffine.Point := .some 3 5 p_nonsingular

abbrev Mk : KMod := sum (F 0) (F 0)

abbrev Nk : KMod := sum (F (divN₁ vp)) (F divN₂)

lemma deg_zero_le : deg (0 : Divisor) ≤ 3 := by simp

lemma deg_divN₁_le : deg (divN₁ vp) ≤ 3 := by rw [deg_divN₁]; norm_num

lemma deg_divN₂_le : deg divN₂ ≤ 3 := (deg_divN₂).le

theorem finrank_ΩV_Mk : finrank K (ΩV Mk) = 2 := by
  rw [finrank_ΩV_sum, finrank_ΩV_F deg_zero_le]

theorem finrank_ΩV_Nk : finrank K (ΩV Nk) = 2 := by
  rw [finrank_ΩV_sum, finrank_ΩV_F deg_divN₁_le, finrank_ΩV_F deg_divN₂_le]

theorem χΦ_Mk_eq_Nk : χΦ Mk = χΦ Nk := by
  rw [χΦ_sum, χΦ_sum, χΦ_F deg_zero_le, χΦ_F deg_divN₁_le, χΦ_F deg_divN₂_le]
  have := χ_divN₁_add_χ_divN₂ vp
  rw [divN₁, divN₂]
  linarith

lemma PaffR_zero : PaffR 0 = 1 := by
  ext f
  rw [mem_PaffR, Submodule.mem_one]
  constructor
  · intro hf
    exact mem_range_of_mem_Paff_zero hf
  · rintro ⟨r, rfl⟩
    exact algebraMap_mem_Paff_zero r

lemma class_eq_one_of_coe_eq_one (I : (FractionalIdeal R⁰ K)ˣ)
    (hI : ((I : FractionalIdeal R⁰ K) : Submodule R K) = 1) : ClassGroup.mk K I = 1 := by
  have : I = 1 := by
    apply Units.ext
    apply FractionalIdeal.coeToSubmodule_injective
    dsimp only
    rw [hI, Units.val_one, FractionalIdeal.coeToSubmodule_one]
  rw [this, map_one]

theorem cΦ_F_zero : cΦ (F 0) = 1 := by
  obtain ⟨I, hI, hc⟩ := cΦ_F deg_zero_le
  rw [hc]
  exact class_eq_one_of_coe_eq_one I (by rw [hI, PaffR_zero])

theorem cΦ_F_divN₂ : cΦ (F divN₂) = 1 := by
  obtain ⟨I, hI, hc⟩ := cΦ_F deg_divN₂_le
  rw [hc]
  refine class_eq_one_of_coe_eq_one I ?_
  rw [hI, ← PaffR_zero]
  ext f
  rw [mem_PaffR, mem_PaffR]
  constructor
  · exact fun h => Paff_le_of_affine (fun v => by simp [divN₂, oD]) h
  · exact fun h => Paff_le_of_affine (fun v => by simp [divN₂, oD]) h

lemma divN₁_apply_vp : divN₁ vp (some vp) = -1 := by simp [divN₁, oD, pointDiv]

lemma divN₁_apply_ne {v : HeightOneSpectrum R} (hv : v ≠ vp) : divN₁ vp (some v) = 0 := by
  simp [divN₁, oD, pointDiv, Ne.symm hv]

lemma PaffR_divN₁ :
    PaffR (divN₁ vp) = ((CoordinateRing.XYIdeal W.toAffine 3 (Polynomial.C 5) :
      FractionalIdeal R⁰ K) : Submodule R K) := by
  ext f
  rw [mem_PaffR, FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.mem_coeIdeal]
  constructor
  · intro hf
    have hle : ∀ v : HeightOneSpectrum R, val (some v) f ≤ 1 := by
      intro v
      refine (hf (some v) (Option.some_ne_none v)).trans ?_
      by_cases hv : v = vp
      · subst hv; rw [divN₁_apply_vp]; exact WithZero.exp_le_one_iff.mpr (by norm_num)
      · rw [divN₁_apply_ne hv, WithZero.exp_zero]
    obtain ⟨r, rfl⟩ := mem_range_of_val_le_one hle
    refine ⟨r, ?_, rfl⟩
    have h1 := hf (some vp) (Option.some_ne_none vp)
    rw [divN₁_apply_vp] at h1
    have h2 : vp.valuation K (algebraMap R K r) < 1 :=
      lt_of_le_of_lt h1 (WithZero.exp_lt_one_iff.mpr (by norm_num))
    exact (vp.valuation_lt_one_iff_mem (K := K) r).mp h2
  · rintro ⟨r, hr, rfl⟩ q hq
    obtain ⟨v, rfl⟩ := Option.ne_none_iff_exists'.mp hq
    by_cases hv : v = vp
    · subst hv
      rw [divN₁_apply_vp]
      have h2 : vp.valuation K (algebraMap R K r) < 1 :=
        (vp.valuation_lt_one_iff_mem (K := K) r).mpr hr
      exact le_exp_neg_one_of_lt_one h2
    · rw [divN₁_apply_ne hv, WithZero.exp_zero]; exact val_some_algebraMap_le_one v r

theorem cΦ_F_divN₁ : cΦ (F (divN₁ vp)) = Additive.toMul (Point.toClass pt) := by
  obtain ⟨I, hI, hc⟩ := cΦ_F deg_divN₁_le
  rw [hc]
  have : I = CoordinateRing.XYIdeal' p_nonsingular := by
    apply Units.ext
    apply FractionalIdeal.coeToSubmodule_injective
    dsimp only
    rw [hI, PaffR_divN₁, CoordinateRing.XYIdeal'_eq]
  rw [this]
  rfl

theorem cΦ_Mk : cΦ Mk = 1 := by
  rw [cΦ_sum, cΦ_F_zero, one_mul]

theorem cΦ_Nk : cΦ Nk = Additive.toMul (Point.toClass pt) := by
  rw [cΦ_sum, cΦ_F_divN₂, cΦ_F_divN₁, one_mul]

theorem obstruction (n : ℕ) (Z W' : KMod)
    (s : SES (sum (copies (n + 1) Nk) Z) (sum (sum (copies (n + 1) Mk) Z) W') W') :
    (n + 1) • pt = 0 := by
  have hr : finrank K (ΩV (sum (sum (copies (n + 1) Mk) Z) W')) =
      finrank K (ΩV W') + finrank K (ΩV (sum (copies (n + 1) Nk) Z)) := by
    rw [finrank_ΩV_sum, finrank_ΩV_sum, finrank_ΩV_sum, finrank_ΩV_copies, finrank_ΩV_copies,
      finrank_ΩV_Mk, finrank_ΩV_Nk]
  have hχ : χΦ (sum (sum (copies (n + 1) Mk) Z) W') = χΦ W' + χΦ (sum (copies (n + 1) Nk) Z) := by
    rw [χΦ_sum, χΦ_sum, χΦ_sum, χΦ_copies, χΦ_copies, χΦ_Mk_eq_Nk]
  have hs := s.compatible_of_finrank_χ hr hχ
  have hc := s.cΦ_mul hs
  rw [cΦ_sum, cΦ_sum, cΦ_sum, cΦ_copies, cΦ_copies, cΦ_Mk, cΦ_Nk, one_pow, mul_one] at hc
  have h1 : Additive.toMul (Point.toClass pt) ^ (n + 1) = 1 := by
    have := mul_left_cancel hc
    have h2 : cΦ Z * Additive.toMul (Point.toClass pt) ^ (n + 1) = cΦ Z * 1 := by
      rw [mul_one]; exact this.symm
    exact mul_left_cancel h2
  apply Point.toClass_injective (W := W.toAffine)
  rw [map_nsmul, map_zero]
  apply Additive.toMul.injective
  rw [toMul_nsmul, h1, toMul_zero]

end Curve

end

end B0078
