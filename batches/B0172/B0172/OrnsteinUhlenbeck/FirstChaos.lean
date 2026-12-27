module

public import B0172.OrnsteinUhlenbeck.SpectralGap

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace ENNReal

variable {n : ℕ}

theorem integral_add_mul_ornsteinUhlenbeck_add {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : LinearGrowth f) (hg : LinearGrowth g) {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    ∫ x, (f x + g x) * ornsteinUhlenbeck ρ (fun y ↦ f y + g y) x
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      ∫ x, f x * ornsteinUhlenbeck ρ f x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) +
        2 * ∫ x, g x * ornsteinUhlenbeck ρ f x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) +
        ∫ x, g x * ornsteinUhlenbeck ρ g x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  have ha : |ρ| ≤ 1 := abs_le.2 hρ
  have hTf := linearGrowth_ornsteinUhlenbeck hf ha
  have hTg := linearGrowth_ornsteinUhlenbeck hg ha
  have i1 := hf.integrable_mul hTf
  have i2 := hg.integrable_mul hTf
  have i3 := hg.integrable_mul hTg
  have i4 := hf.integrable_mul hTg
  simp_rw [ornsteinUhlenbeck_add hf hg]
  calc ∫ x, (f x + g x) * (ornsteinUhlenbeck ρ f x + ornsteinUhlenbeck ρ g x)
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      ∫ x, ((f x * ornsteinUhlenbeck ρ f x + 2 * (g x * ornsteinUhlenbeck ρ f x)) +
        g x * ornsteinUhlenbeck ρ g x) +
          (f x * ornsteinUhlenbeck ρ g x - g x * ornsteinUhlenbeck ρ f x)
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
        congr 1
        funext x
        ring
    _ = _ := by
        have j1 : Integrable (fun x ↦ f x * ornsteinUhlenbeck ρ f x +
            2 * (g x * ornsteinUhlenbeck ρ f x)) (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
          i1.add (i2.const_mul 2)
        have j2 : Integrable (fun x ↦ f x * ornsteinUhlenbeck ρ f x +
            2 * (g x * ornsteinUhlenbeck ρ f x) + g x * ornsteinUhlenbeck ρ g x)
            (stdGaussian (EuclideanSpace ℝ (Fin n))) := j1.add i3
        have j3 : Integrable (fun x ↦ f x * ornsteinUhlenbeck ρ g x -
            g x * ornsteinUhlenbeck ρ f x) (stdGaussian (EuclideanSpace ℝ (Fin n))) := i4.sub i2
        rw [integral_add j2 j3, integral_add j1 i3, integral_add i1 (i2.const_mul 2),
          integral_sub i4 i2, integral_const_mul, integral_mul_ornsteinUhlenbeck_comm hf hg hρ]
        ring

theorem integrable_smul_id {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : LinearGrowth h) :
    Integrable (fun x ↦ h x • x) (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  obtain ⟨C, hC⟩ := hh.2
  refine ((integrable_one_add_norm_pow (n := n) 2).const_mul C).mono'
    (hh.1.smul measurable_id').aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have h0 : 0 ≤ C * (1 + ‖x‖) := (abs_nonneg _).trans (hC x)
  rw [norm_smul, Real.norm_eq_abs]
  calc |h x| * ‖x‖ ≤ C * (1 + ‖x‖) * (1 + ‖x‖) :=
        mul_le_mul (hC x) (by linarith [norm_nonneg x]) (norm_nonneg _) h0
    _ = C * (1 + ‖x‖) ^ 2 := by ring

theorem inner_integral_smul_id {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : LinearGrowth h)
    (v : EuclideanSpace ℝ (Fin n)) :
    ⟪v, ∫ x, h x • x ∂stdGaussian (EuclideanSpace ℝ (Fin n))⟫ =
      ∫ x, ⟪v, x⟫ * h x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  rw [← integral_inner (integrable_smul_id hh)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [inner_smul_right]
  ring

theorem integral_sub_sub_inner_eq_zero {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : LinearGrowth h)
    {a : ℝ} (ha : ∫ x, h x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) = a)
    (w : EuclideanSpace ℝ (Fin n)) :
    ∫ x, (h x - a - ⟪w, x⟫) ∂stdGaussian (EuclideanSpace ℝ (Fin n)) = 0 := by
  have i1 : Integrable (fun x ↦ h x - a) (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    (hh.sub (linearGrowth_const a)).integrable
  rw [integral_sub i1 (integrable_inner_stdGaussian w),
    integral_sub hh.integrable (integrable_const a), integral_inner_stdGaussian, ha]
  simp

theorem integral_inner_mul_sub_sub_inner_eq_zero {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : LinearGrowth h) {w : EuclideanSpace ℝ (Fin n)}
    (hw : ∫ x, h x • x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) = w) (a : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ∫ x, ⟪v, x⟫ * (h x - a - ⟪w, x⟫) ∂stdGaussian (EuclideanSpace ℝ (Fin n)) = 0 := by
  have e : (fun x ↦ ⟪v, x⟫ * (h x - a - ⟪w, x⟫)) =
      fun x ↦ (⟪v, x⟫ * h x - a * ⟪v, x⟫) - ⟪v, x⟫ * ⟪w, x⟫ := funext fun x ↦ by ring
  have i1 : Integrable (fun x ↦ ⟪v, x⟫ * h x) (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    (linearGrowth_inner v).integrable_mul hh
  have i2 : Integrable (fun x ↦ a * ⟪v, x⟫) (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    (integrable_inner_stdGaussian v).const_mul a
  have i3 : Integrable (fun x ↦ ⟪v, x⟫ * h x - a * ⟪v, x⟫)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    ((linearGrowth_inner v).integrable_mul hh).sub i2
  have i4 : Integrable (fun x ↦ ⟪v, x⟫ * ⟪w, x⟫) (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    (linearGrowth_inner v).integrable_mul (linearGrowth_inner w)
  rw [e, integral_sub i3 i4, integral_sub i1 i2, integral_const_mul, integral_inner_stdGaussian,
    integral_inner_mul_inner_stdGaussian, ← inner_integral_smul_id hh, hw]
  ring

theorem ornsteinUhlenbeck_const_add_inner (t a : ℝ) (w x : EuclideanSpace ℝ (Fin n)) :
    ornsteinUhlenbeck t (fun y ↦ a + ⟪w, y⟫) x = a + t * ⟪w, x⟫ := by
  rw [ornsteinUhlenbeck_add (linearGrowth_const a) (linearGrowth_inner w),
    ornsteinUhlenbeck_const, ornsteinUhlenbeck_inner]

theorem integral_mul_ornsteinUhlenbeck_eq_add {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : LinearGrowth h) {a : ℝ} (ha : ∫ x, h x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) = a)
    {w : EuclideanSpace ℝ (Fin n)}
    (hw : ∫ x, h x • x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) = w) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) :
    ∫ x, h x * ornsteinUhlenbeck t h x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      a ^ 2 + t * ‖w‖ ^ 2 + ∫ x, (h x - a - ⟪w, x⟫) *
        ornsteinUhlenbeck t (fun y ↦ h y - a - ⟪w, y⟫) x
          ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  have hp : LinearGrowth (fun x : EuclideanSpace ℝ (Fin n) ↦ a + ⟪w, x⟫) :=
    (linearGrowth_const a).add (linearGrowth_inner w)
  have hr : LinearGrowth (fun x ↦ h x - a - ⟪w, x⟫) :=
    (hh.sub (linearGrowth_const a)).sub (linearGrowth_inner w)
  have e : (fun x ↦ h x * ornsteinUhlenbeck t h x) = fun x ↦
      ((a + ⟪w, x⟫) + (h x - a - ⟪w, x⟫)) *
        ornsteinUhlenbeck t (fun y ↦ (a + ⟪w, y⟫) + (h y - a - ⟪w, y⟫)) x := by
    have hs : (fun y ↦ (a + ⟪w, y⟫) + (h y - a - ⟪w, y⟫)) = h := funext fun y ↦ by ring
    rw [hs]
    funext x
    ring
  rw [e, integral_add_mul_ornsteinUhlenbeck_add hp hr ht]
  simp_rw [ornsteinUhlenbeck_const_add_inner]
  have i1 : ∫ x, (a + ⟪w, x⟫) * (a + t * ⟪w, x⟫) ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      a ^ 2 + t * ‖w‖ ^ 2 := by
    have e1 : (fun x : EuclideanSpace ℝ (Fin n) ↦ (a + ⟪w, x⟫) * (a + t * ⟪w, x⟫)) =
        fun x ↦ (a ^ 2 + a * (1 + t) * ⟪w, x⟫) + t * (⟪w, x⟫ * ⟪w, x⟫) :=
      funext fun x ↦ by ring
    have j1 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ a * (1 + t) * ⟪w, x⟫)
        (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
      (integrable_inner_stdGaussian w).const_mul _
    have j2 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ a ^ 2 + a * (1 + t) * ⟪w, x⟫)
        (stdGaussian (EuclideanSpace ℝ (Fin n))) := (integrable_const _).add j1
    have j3 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ t * (⟪w, x⟫ * ⟪w, x⟫))
        (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
      ((linearGrowth_inner w).integrable_mul (linearGrowth_inner w)).const_mul t
    rw [e1, integral_add j2 j3, integral_add (integrable_const _) j1, integral_const_mul,
      integral_const_mul, integral_inner_stdGaussian, integral_inner_mul_inner_stdGaussian,
      real_inner_self_eq_norm_sq]
    simp
  have i2 : ∫ x, (h x - a - ⟪w, x⟫) * (a + t * ⟪w, x⟫)
      ∂stdGaussian (EuclideanSpace ℝ (Fin n)) = 0 := by
    have e2 : (fun x ↦ (h x - a - ⟪w, x⟫) * (a + t * ⟪w, x⟫)) =
        fun x ↦ a * (h x - a - ⟪w, x⟫) + t * (⟪w, x⟫ * (h x - a - ⟪w, x⟫)) :=
      funext fun x ↦ by ring
    have j1 : Integrable (fun x ↦ a * (h x - a - ⟪w, x⟫))
        (stdGaussian (EuclideanSpace ℝ (Fin n))) := hr.integrable.const_mul a
    have j2 : Integrable (fun x ↦ t * (⟪w, x⟫ * (h x - a - ⟪w, x⟫)))
        (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
      ((linearGrowth_inner w).integrable_mul hr).const_mul t
    rw [e2, integral_add j1 j2, integral_const_mul, integral_const_mul,
      integral_sub_sub_inner_eq_zero hh ha, integral_inner_mul_sub_sub_inner_eq_zero hh hw]
    ring
  rw [i1, i2]
  ring

theorem integral_mul_ornsteinUhlenbeck_sub_mem_Icc {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : LinearGrowth h) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∫ x, h x * ornsteinUhlenbeck t h x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) -
        (∫ x, h x ∂stdGaussian (EuclideanSpace ℝ (Fin n))) ^ 2 -
        t * ‖∫ x, h x • x ∂stdGaussian (EuclideanSpace ℝ (Fin n))‖ ^ 2 ∈
      Icc 0 (t ^ 2 * ∫ x, h x ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  set a := ∫ x, h x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) with ha
  set w := ∫ x, h x • x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) with hw
  have hr : LinearGrowth (fun x ↦ h x - a - ⟪w, x⟫) :=
    (hh.sub (linearGrowth_const a)).sub (linearGrowth_inner w)
  have ht' : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
  have h1 := integral_mul_ornsteinUhlenbeck_eq_add hh ha.symm hw.symm ht'
  have h2 := integral_mul_ornsteinUhlenbeck_eq_add hh ha.symm hw.symm
    (show (1 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num)
  simp only [ornsteinUhlenbeck_one] at h2
  have h0 := integral_mul_ornsteinUhlenbeck_nonneg hr ht
  have hle := integral_mul_ornsteinUhlenbeck_le_of_orthogonal hr
    (integral_sub_sub_inner_eq_zero hh ha.symm w)
    (integral_inner_mul_sub_sub_inner_eq_zero hh hw.symm a) ht
  have hr2 : ∫ x, (h x - a - ⟪w, x⟫) ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      ∫ x, (h x - a - ⟪w, x⟫) * (h x - a - ⟪w, x⟫) ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
    simp_rw [sq]
  have hh2 : ∫ x, h x ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      ∫ x, h x * h x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
    simp_rw [sq]
  have hm := mul_nonneg (sq_nonneg t) (add_nonneg (sq_nonneg a) (sq_nonneg ‖w‖))
  have hs : t ^ 2 * ∫ x, h x ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      t ^ 2 * ∫ x, (h x - a - ⟪w, x⟫) ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin n)) +
        t ^ 2 * (a ^ 2 + ‖w‖ ^ 2) := by
    rw [hh2, h2, hr2]
    ring
  rw [h1]
  exact ⟨by linarith, by linarith⟩

end B0172
