module

public import B0108.Cone.Basic
public import B0108.Hadamard.Geodesic

@[expose] public section

open Real

namespace B0108

open B0039

noncomputable section

theorem exists_midpoint_cn_symm {X : Type*} [MetricSpace X] {p q : X}
    (h : ∃ m : X, dist q m = dist q p / 2 ∧ dist m p = dist q p / 2 ∧
      ∀ z, dist z m ^ 2 ≤ dist z q ^ 2 / 2 + dist z p ^ 2 / 2 - dist q p ^ 2 / 4) :
    ∃ m : X, dist p m = dist p q / 2 ∧ dist m q = dist p q / 2 ∧
      ∀ z, dist z m ^ 2 ≤ dist z p ^ 2 / 2 + dist z q ^ 2 / 2 - dist p q ^ 2 / 4 := by
  obtain ⟨m, h1, h2, h3⟩ := h
  refine ⟨m, ?_, ?_, fun z => ?_⟩
  · rw [dist_comm p m, h2, dist_comm q p]
  · rw [dist_comm m q, h1, dist_comm q p]
  · have h := h3 z
    rw [dist_comm q p] at h
    linarith

theorem cos_min_pi_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : cos (min π y) ≤ cos (min π x) :=
  cos_le_cos_of_nonneg_of_le_pi (le_min pi_pos.le hx) (min_le_left _ _) (min_le_min_left _ hxy)

theorem cos_min_add_cos_min_nonpos {B C : ℝ} (h : π ≤ B + C) :
    cos (min π B) + cos (min π C) ≤ 0 := by
  rcases min_cases π B with ⟨e1, h1⟩ | ⟨e1, h1⟩
  · rw [e1, cos_pi]
    linarith [cos_le_one (min π C)]
  rcases min_cases π C with ⟨e2, h2⟩ | ⟨e2, h2⟩
  · rw [e2, cos_pi]
    linarith [cos_le_one (min π B)]
  rw [e1, e2]
  have h3 : cos C ≤ cos (π - B) :=
    cos_le_cos_of_nonneg_of_le_pi (by linarith) h2.le (by linarith)
  rw [cos_pi_sub] at h3
  linarith

section Space

variable {Y : Type*} [MetricSpace Y] {t : ℝ}

theorem cos_add_cos_truncatedDist_nonpos (ht : 0 ≤ t) {y₁ y₂ : Y} (h : π ≤ t * dist y₁ y₂)
    (y₃ : Y) : cos (truncatedDist t y₃ y₁) + cos (truncatedDist t y₃ y₂) ≤ 0 := by
  have h1 : dist y₁ y₂ ≤ dist y₃ y₁ + dist y₃ y₂ := by
    have := dist_triangle y₁ y₃ y₂
    rw [dist_comm y₁ y₃] at this
    exact this
  have h2 := mul_le_mul_of_nonneg_left h1 ht
  rw [mul_add] at h2
  exact cos_min_add_cos_min_nonpos (h.trans h2)

variable [CompleteSpace Y] [IsHadamard Y]

theorem exists_mul_dist_geodesicPoint (_ht : 0 ≤ t) (y₁ y₂ : Y) {l : ℝ} (h0 : 0 ≤ l)
    (h1 : l ≤ 1) : ∃ z : Y, t * dist y₁ z = l * (t * dist y₁ y₂) ∧
      t * dist z y₂ = (1 - l) * (t * dist y₁ y₂) ∧ ∀ w : Y, (t * dist w z) ^ 2 ≤
        (1 - l) * (t * dist w y₁) ^ 2 + l * (t * dist w y₂) ^ 2 -
          l * (1 - l) * (t * dist y₁ y₂) ^ 2 := by
  obtain ⟨z, hz⟩ := exists_geodesicPoint y₁ y₂ h0 h1
  obtain ⟨d1, d2⟩ := dist_of_geodesicPoint h0 h1 hz
  refine ⟨z, by rw [d1]; ring, by rw [d2]; ring, fun w => ?_⟩
  have h := mul_le_mul_of_nonneg_left (hz w) (sq_nonneg t)
  nlinarith [h]

end Space

namespace EuclideanCone

variable {Y : Type*} [MetricSpace Y] {t : ℝ} [Fact (0 < t)] [CompleteSpace Y] [IsHadamard Y]

omit [CompleteSpace Y] [IsHadamard Y] in
theorem exists_midpoint_cn_of_pi {r₁ r₂ : ℝ} (h₁ : 0 ≤ r₁) (h₂ : 0 ≤ r₂) (h21 : r₂ ≤ r₁)
    {y₁ y₂ : Y} (hpi : π ≤ t * dist y₁ y₂) :
    ∃ m : EuclideanCone Y t, dist (mk r₁ y₁) m = dist (mk (t := t) r₁ y₁) (mk r₂ y₂) / 2 ∧
      dist m (mk r₂ y₂) = dist (mk (t := t) r₁ y₁) (mk r₂ y₂) / 2 ∧
      ∀ z, dist z m ^ 2 ≤ dist z (mk r₁ y₁) ^ 2 / 2 + dist z (mk r₂ y₂) ^ 2 / 2 -
        dist (mk (t := t) r₁ y₁) (mk r₂ y₂) ^ 2 / 4 := by
  have ht : 0 < t := Fact.out
  have ha : truncatedDist t y₁ y₂ = π := min_eq_left hpi
  have hm : 0 ≤ (r₁ - r₂) / 2 := by linarith
  have hD : dist (mk r₁ y₁ : EuclideanCone Y t) (mk r₂ y₂) = r₁ + r₂ := by
    rw [dist_mk h₁ h₂, ha, cosineDist_pi h₁ h₂]
  refine ⟨mk ((r₁ - r₂) / 2) y₁, ?_, ?_, fun z => ?_⟩
  · rw [hD, dist_mk h₁ hm, truncatedDist_self]
    exact cosineDist_eq_of_sq (by linarith) (by rw [cos_zero]; ring)
  · rw [hD, dist_mk hm h₂, ha, cosineDist_pi hm h₂]
    ring
  · obtain ⟨r₃, y₃, h₃, rfl⟩ := exists_eq_mk y₁ z
    rw [hD, dist_mk h₃ hm, dist_mk h₃ h₁, dist_mk h₃ h₂, cosineDist_sq, cosineDist_sq,
      cosineDist_sq]
    have hbc := cos_add_cos_truncatedDist_nonpos ht.le hpi y₃
    nlinarith [mul_nonneg (mul_nonneg h₃ h₂) (neg_nonneg.2 hbc)]

theorem exists_midpoint_cn_of_lt_pi {r₁ r₂ : ℝ} (h₁ : 0 ≤ r₁) (h₂ : 0 ≤ r₂) {y₁ y₂ : Y}
    (haπ : truncatedDist t y₁ y₂ < π) :
    ∃ m : EuclideanCone Y t, dist (mk r₁ y₁) m = dist (mk (t := t) r₁ y₁) (mk r₂ y₂) / 2 ∧
      dist m (mk r₂ y₂) = dist (mk (t := t) r₁ y₁) (mk r₂ y₂) / 2 ∧
      ∀ z, dist z m ^ 2 ≤ dist z (mk r₁ y₁) ^ 2 / 2 + dist z (mk r₂ y₂) ^ 2 / 2 -
        dist (mk (t := t) r₁ y₁) (mk r₂ y₂) ^ 2 / 4 := by
  have ht : 0 < t := Fact.out
  set a := truncatedDist t y₁ y₂ with ha_def
  have ha0 : 0 ≤ a := truncatedDist_nonneg ht.le y₁ y₂
  have hat : a = t * dist y₁ y₂ := truncatedDist_eq_of_lt haπ
  have hsa : 0 ≤ sin a := sin_nonneg_of_nonneg_of_le_pi ha0 haπ.le
  set w : ℂ := ⟨r₁ + r₂ * cos a, r₂ * sin a⟩
  set R := ‖w‖
  set φ := Complex.arg w
  have hR0 : 0 ≤ R := norm_nonneg w
  have hRc : R * cos φ = r₁ + r₂ * cos a := Complex.norm_mul_cos_arg w
  have hRs : R * sin φ = r₂ * sin a := Complex.norm_mul_sin_arg w
  have hR2 : R ^ 2 = r₁ ^ 2 + r₂ ^ 2 + 2 * r₁ * r₂ * cos a := by
    have e : R ^ 2 = (R * sin φ) ^ 2 + (R * cos φ) ^ 2 := by
      linear_combination (-R ^ 2) * sin_sq_add_cos_sq φ
    rw [e, hRs, hRc]
    linear_combination r₂ ^ 2 * sin_sq_add_cos_sq a
  have hRs' : R * sin (a - φ) = r₁ * sin a := by
    rw [sin_sub]
    linear_combination (sin a) * hRc - (cos a) * hRs
  have hRc' : R * cos (a - φ) = r₁ * cos a + r₂ := by
    rw [cos_sub]
    linear_combination (cos a) * hRc + (sin a) * hRs + r₂ * sin_sq_add_cos_sq a
  have hφ0 : 0 ≤ φ := Complex.arg_nonneg_iff.2 (mul_nonneg h₂ hsa)
  have hφπ : φ ≤ π := Complex.arg_le_pi w
  have hφa : φ ≤ a := by
    by_contra hlt
    push Not at hlt
    rcases hR0.eq_or_lt with hR | hR
    · have hw : w = 0 := norm_eq_zero.1 hR.symm
      have h0 : φ = 0 := by
        show Complex.arg w = 0
        rw [hw, Complex.arg_zero]
      linarith
    · rcases (show -π ≤ a - φ by linarith).eq_or_lt with he | he
      · have hφ : φ = π := by linarith
        have ha' : a = 0 := by linarith
        rw [hφ, cos_pi, ha', cos_zero] at hRc
        nlinarith
      · have hs := sin_neg_of_neg_of_neg_pi_lt (by linarith) he
        have hs' : R * sin (a - φ) < 0 := mul_neg_of_pos_of_neg hR hs
        nlinarith [mul_nonneg h₁ hsa]
  set l := φ / a
  have hla : l * a = φ := by
    rcases ha0.eq_or_lt with h | h
    · have : φ = 0 := by linarith
      rw [← h, mul_zero, this]
    · exact div_mul_cancel₀ φ h.ne'
  have hl0 : 0 ≤ l := div_nonneg hφ0 ha0
  have hl1 : l ≤ 1 := by
    rcases ha0.eq_or_lt with h | h
    · rw [show l = φ / a from rfl, ← h, div_zero]
      exact zero_le_one
    · exact (div_le_one h).2 hφa
  obtain ⟨yp, hd1, hd2, hgeo⟩ := exists_mul_dist_geodesicPoint ht.le y₁ y₂ hl0 hl1
  rw [← hat, hla] at hd1
  rw [← hat, sub_mul, one_mul, hla] at hd2
  have hθ1 : truncatedDist t y₁ yp = φ := by
    rw [truncatedDist, hd1]
    exact min_eq_right (by linarith)
  have hθ2 : truncatedDist t yp y₂ = a - φ := by
    rw [truncatedDist, hd2]
    exact min_eq_right (by linarith)
  have hm : 0 ≤ R / 2 := by linarith
  have hD2 := cosineDist_sq r₁ r₂ a
  have hD0 := cosineDist_nonneg r₁ r₂ a
  refine ⟨mk (R / 2) yp, ?_, ?_, fun z => ?_⟩
  · rw [dist_mk h₁ hm, dist_mk h₁ h₂, hθ1, ← ha_def]
    refine cosineDist_eq_of_sq (by linarith) ?_
    linear_combination (-r₁) * hRc + (1 / 4) * hR2 + (-1 / 4) * hD2
  · rw [dist_mk hm h₂, dist_mk h₁ h₂, hθ2, ← ha_def]
    refine cosineDist_eq_of_sq (by linarith) ?_
    linear_combination (-r₂) * hRc' + (1 / 4) * hR2 + (-1 / 4) * hD2
  · obtain ⟨r₃, y₃, h₃, rfl⟩ := exists_eq_mk y₁ z
    have hkey : r₁ * cos (truncatedDist t y₃ y₁) + r₂ * cos (truncatedDist t y₃ y₂) ≤
        R * cos (truncatedDist t y₃ yp) := by
      rcases ha0.eq_or_lt with h | h
      · have hy : y₁ = y₂ := eq_of_truncatedDist_eq_zero ht h.symm
        have hφ : φ = 0 := by linarith
        have hyp : y₁ = yp := eq_of_truncatedDist_eq_zero ht (hθ1.trans hφ)
        rw [← hy, ← hyp]
        rw [hφ, cos_zero, ← h, cos_zero] at hRc
        have hR : R = r₁ + r₂ := by linarith
        have e : R * cos (truncatedDist t y₃ y₁) = (r₁ + r₂) * cos (truncatedDist t y₃ y₁) := by
          rw [hR]
        linarith
      · obtain ⟨B, hBd⟩ : ∃ B, B = t * dist y₃ y₁ := ⟨_, rfl⟩
        obtain ⟨C, hCd⟩ : ∃ C, C = t * dist y₃ y₂ := ⟨_, rfl⟩
        have hB : 0 ≤ B := by
          rw [hBd]
          exact mul_nonneg ht.le dist_nonneg
        have hC : 0 ≤ C := by
          rw [hCd]
          exact mul_nonneg ht.le dist_nonneg
        have t1 : C ≤ a + B := by
          rw [hat, hBd, hCd]
          have := mul_le_mul_of_nonneg_left (dist_triangle y₃ y₁ y₂) ht.le
          linarith
        have t2 : a ≤ B + C := by
          rw [hat, hBd, hCd]
          have := mul_le_mul_of_nonneg_left (dist_triangle_left y₁ y₂ y₃) ht.le
          linarith
        have t3 : B ≤ a + C := by
          rw [hat, hBd, hCd]
          have h1 := mul_le_mul_of_nonneg_left (dist_triangle y₃ y₂ y₁) ht.le
          rw [dist_comm y₂ y₁] at h1
          linarith
        have hcmp := sin_comparison h haπ hB hC t1 t2 t3 hφ0 hφa
        have hsin : 0 < sin a := sin_pos_of_pos_of_lt_pi h haπ
        have hQ : (t * dist y₃ yp) ^ 2 ≤
            B ^ 2 + φ ^ 2 - φ * (a ^ 2 + B ^ 2 - C ^ 2) / a := by
          have e : φ * (a ^ 2 + B ^ 2 - C ^ 2) / a = l * (a ^ 2 + B ^ 2 - C ^ 2) := by
            rw [← hla, show l * a * (a ^ 2 + B ^ 2 - C ^ 2) =
              a * (l * (a ^ 2 + B ^ 2 - C ^ 2)) by ring, mul_div_cancel_left₀ _ h.ne']
          rw [e, ← hla]
          have hg := hgeo y₃
          rw [← hat, ← hBd, ← hCd] at hg
          linarith
        have hsq : t * dist y₃ yp ≤ √(B ^ 2 + φ ^ 2 - φ * (a ^ 2 + B ^ 2 - C ^ 2) / a) :=
          (le_abs_self _).trans (Real.abs_le_sqrt hQ)
        have hcos := cos_min_pi_le (mul_nonneg ht.le dist_nonneg) hsq
        have e1 : sin a * (r₁ * cos (min π B) + r₂ * cos (min π C)) =
            R * (sin (a - φ) * cos (min π B) + sin φ * cos (min π C)) := by
          linear_combination (-cos (min π B)) * hRs' + (-cos (min π C)) * hRs
        have h2 : sin a * (r₁ * cos (min π B) + r₂ * cos (min π C)) ≤
            sin a * (R * cos (min π (t * dist y₃ yp))) := by
          rw [e1]
          refine ((mul_le_mul_of_nonneg_left hcmp hR0).trans
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcos hsa) hR0)).trans
            (le_of_eq (by ring))
        rw [hBd, hCd] at h2
        exact le_of_mul_le_mul_left h2 hsin
    rw [dist_mk h₃ hm, dist_mk h₃ h₁, dist_mk h₃ h₂, dist_mk h₁ h₂, cosineDist_sq, cosineDist_sq,
      cosineDist_sq, cosineDist_sq, ← ha_def]
    linarith [mul_nonneg h₃ (sub_nonneg.2 hkey), hR2]

instance instIsHadamard [Nonempty Y] : IsHadamard (EuclideanCone Y t) where
  midpoint_cn p₁ p₂ := by
    obtain ⟨r₁, y₁, h₁, rfl⟩ := exists_eq_mk (Classical.arbitrary Y) p₁
    obtain ⟨r₂, y₂, h₂, rfl⟩ := exists_eq_mk (Classical.arbitrary Y) p₂
    rcases lt_or_ge (truncatedDist t y₁ y₂) π with ha | ha
    · exact exists_midpoint_cn_of_lt_pi h₁ h₂ ha
    · have hpi : π ≤ t * dist y₁ y₂ := pi_le_of_truncatedDist ha
      rcases le_total r₂ r₁ with h | h
      · exact exists_midpoint_cn_of_pi h₁ h₂ h hpi
      · rw [dist_comm] at hpi
        exact exists_midpoint_cn_symm (exists_midpoint_cn_of_pi h₂ h₁ h hpi)

end EuclideanCone

abbrev coneSpace (Y : HadamardSpace) [Nonempty Y] (t : ℝ) [Fact (0 < t)] : HadamardSpace :=
  ⟨EuclideanCone Y t⟩

end

end B0108
