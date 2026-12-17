import B0008.Statements.Books
import B0008.Common

namespace B0008

open B0008.Statements
open OAI.LinearAlgebra.SpectralBooks MeasureTheory
open scoped NNReal

universe u

noncomputable section

theorem pentagon_real (x0 x1 x2 y0 y1 : ℝ) :
    |x0 - x1| + |x0 - x2| + |x1 - x2| + |y0 - y1| ≤
      |x0 - y0| + |x0 - y1| + |x1 - y0| + |x1 - y1| + |x2 - y0| + |x2 - y1| := by
  have c00 := abs_sub_comm y0 x0
  have c01 := abs_sub_comm y0 x1
  have c02 := abs_sub_comm y0 x2
  have c10 := abs_sub_comm y1 x0
  have c11 := abs_sub_comm y1 x1
  have c12 := abs_sub_comm y1 x2
  have t0 := abs_sub_le y0 x0 y1
  have t1 := abs_sub_le y0 x1 y1
  have t2 := abs_sub_le y0 x2 y1
  have s010 := abs_sub_le x0 y0 x1
  have s011 := abs_sub_le x0 y1 x1
  have s020 := abs_sub_le x0 y0 x2
  have s021 := abs_sub_le x0 y1 x2
  have s120 := abs_sub_le x1 y0 x2
  have s121 := abs_sub_le x1 y1 x2
  rcases le_total x0 x1 with h01 | h01 <;> rcases le_total x0 x2 with h02 | h02 <;>
    rcases le_total x1 x2 with h12 | h12
  all_goals
    have e01 := abs_of_nonneg (sub_nonneg.2 h01)
    have e02 := abs_of_nonneg (sub_nonneg.2 h02)
    have e12 := abs_of_nonneg (sub_nonneg.2 h12)
    have d01 := abs_sub_comm x0 x1
    have d02 := abs_sub_comm x0 x2
    have d12 := abs_sub_comm x1 x2
    linarith

theorem l1_dist_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f g : Lp ℝ 1 μ) : dist f g = ∫ a, |f a - g a| ∂μ := by
  have h := integral_norm_eq_lintegral_enorm
    ((L1.aestronglyMeasurable_coeFn f).sub (L1.aestronglyMeasurable_coeFn g))
  simp only [Pi.sub_apply, Real.norm_eq_abs] at h
  rw [dist_eq_norm, L1.norm_sub_eq_lintegral, h]

theorem l1_pentagon {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : Fin 5 → Lp ℝ 1 μ) :
    dist (f 0) (f 1) + dist (f 0) (f 2) + dist (f 1) (f 2) + dist (f 3) (f 4) ≤
      dist (f 0) (f 3) + dist (f 0) (f 4) + dist (f 1) (f 3) + dist (f 1) (f 4) +
        dist (f 2) (f 3) + dist (f 2) (f 4) := by
  have I : ∀ i, Integrable (f i) μ := fun i => L1.integrable_coeFn (f i)
  have key := integral_mono (μ := μ) (by fun_prop) (by fun_prop)
    fun a => pentagon_real (f 0 a) (f 1 a) (f 2 a) (f 3 a) (f 4 a)
  simp (disch := fun_prop) only [integral_add] at key
  simpa only [l1_dist_eq_integral] using key

theorem fivePoint_not_l1 : ¬ L1Embeddable.{u} fivePoint := by
  rintro ⟨α, _, μ, f, hf⟩
  have h := l1_pentagon f
  have v : ∀ i j : Fin 5, dist (f i) (f j) = fivePoint i j := hf
  rw [v 0 1, v 0 2, v 1 2, v 3 4, v 0 3, v 0 4, v 1 3, v 1 4, v 2 3, v 2 4] at h
  simp only [fivePoint] at h
  norm_num at h
  have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  nlinarith [Real.sqrt_nonneg 5]

def fivePointMap : Fin 5 → Book ℝ :=
  ![bookPoint 0 1 0, bookPoint 1 1 0, bookPoint 2 1 0, bookSpine (-1 / 2), bookSpine (1 / 2)]

theorem tip_dist (i : Fin 3) {p : ℝ} (hp : p ^ 2 = 1 / 4) :
    dist (bookPoint i 1 0) (bookSpine p) = Real.sqrt 5 / 2 := by
  rw [bookSpine, bookPoint_zero 0 i, book_dist]
  simp only [eq_self, ↓reduceIte]
  rw [Real.dist_eq, sq_abs, sq_abs]
  rw [← Real.sqrt_sq (show (0 : ℝ) ≤ Real.sqrt 5 / 2 by positivity)]
  congr 1
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  push_cast
  nlinarith [hp]

theorem fivePointMap_dist (i j : Fin 5) :
    dist (fivePointMap i) (fivePointMap j) = fivePoint i j := by
  have hm : (-1 / 2 : ℝ) ^ 2 = 1 / 4 := by norm_num
  fin_cases i <;> fin_cases j <;>
    simp [fivePointMap, fivePoint, book_dist_distinct_tips, tip_dist _ hm,
      dist_comm (bookSpine _) (bookPoint _ _ _)] <;>
    norm_num [bookSpine, book_dist, Real.dist_eq]

theorem fivePoint_realizable (K : Type) [Field K] (h : EuclideanSpectral K 2)
    (hCN : GeodesicSpectralCATZero K) : SpectralRealizable K fivePoint := by
  obtain ⟨P⟩ := planarBookPrices_of_hyp h hCN
  exact realizable_of_points P fivePointMap fivePointMap_dist

theorem notL1 : NotL1.{u} :=
  ⟨fun K _ h hCN => fivePoint_realizable K h hCN, fivePoint_not_l1⟩

end

end B0008
