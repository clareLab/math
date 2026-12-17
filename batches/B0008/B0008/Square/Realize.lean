import B0008.Square.Corner
import B0008.Statements.Square

namespace B0008

open B0008.Statements
open OAI.LinearAlgebra.SpectralBooks OAI.HyperbolicObstruction Set
open scoped Classical

noncomputable section

variable {K : Type} [Field K] {X : Type} [MetricSpace X]

theorem corner_add_single_zero :
    (!₂[1, 1] : EuclideanSpace ℝ (Fin 2)) + (1 : ℝ) • EuclideanSpace.single 0 1 = !₂[2, 1] := by
  ext i
  fin_cases i <;> simp
  norm_num

theorem corner_add_single_one :
    (!₂[1, 1] : EuclideanSpace ℝ (Fin 2)) + (1 : ℝ) • EuclideanSpace.single 1 1 = !₂[1, 2] := by
  ext i
  fin_cases i <;> simp
  norm_num

theorem corner_mem_facet (i : Fin 2) :
    (!₂[1, 1] : EuclideanSpace ℝ (Fin 2)) ∈ upperUnitCubeFacet i := by
  refine ⟨vec_mem (by norm_num) (by norm_num), ?_⟩
  fin_cases i <;> rfl

theorem cross_corner {Q : SpectralPlacementPrices K X} (hX : CATZero X)
    (hjoint : Q.JointlyConvexDiagonal hX) (C : SpectralCubeCharts (Fin 2) Q) (i : Fin 2) :
    dist (C.chart false (!₂[1, 1] + (1 : ℝ) • EuclideanSpace.single i 1))
      (C.chart true (!₂[1, 1] + (1 : ℝ) • EuclideanSpace.single i 1)) = 2 := by
  have h := cross_dist_axis hX hjoint C i false (corner_mem_facet i) (corner_mem_facet i)
    (r := 1) (s := 1) ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩
  rw [Bool.not_false] at h
  rw [h, dist_self]
  norm_num

def sevenPoints {Q : SpectralPlacementPrices K X} (C : SpectralCubeCharts (Fin 2) Q) :
    Fin 7 → X :=
  ![C.chart false !₂[1, 1], C.chart false !₂[0, 1], C.chart false !₂[1, 0],
    C.chart false !₂[2, 1], C.chart false !₂[1, 2], C.chart true !₂[2, 1], C.chart true !₂[1, 2]]

theorem sevenPoints_dist {Q : SpectralPlacementPrices K X} (hX : CATZero X)
    (hjoint : Q.JointlyConvexDiagonal hX) (C : SpectralCubeCharts (Fin 2) Q) (i j : Fin 7) :
    dist (sevenPoints C i) (sevenPoints C j) = sevenPoint i j := by
  have hκ : (!₂[1, 1] : EuclideanSpace ℝ (Fin 2)) ∈ coordinateCube (Fin 2) 1 :=
    vec_mem (by norm_num) (by norm_num)
  have hα : (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) ∈ coordinateCube (Fin 2) 1 :=
    vec_mem (by norm_num) (by norm_num)
  have hβ : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ∈ coordinateCube (Fin 2) 1 :=
    vec_mem (by norm_num) (by norm_num)
  have eκ : C.chart false !₂[1, 1] = C.chart true !₂[1, 1] := C.agree hκ
  have eα : C.chart false !₂[0, 1] = C.chart true !₂[0, 1] := C.agree hα
  have eβ : C.chart false !₂[1, 0] = C.chart true !₂[1, 0] := C.agree hβ
  have hb (k : Bool) (a b c d : ℝ) (ha : a ∈ Icc (-2 : ℝ) 2) (hb : b ∈ Icc (-2 : ℝ) 2)
      (hc : c ∈ Icc (-2 : ℝ) 2) (hd : d ∈ Icc (-2 : ℝ) 2) :=
    chart_vec C k ha hb hc hd
  have d01 : dist (C.chart false !₂[1, 1]) (C.chart false !₂[0, 1]) = 1 := by
    rw [hb false 1 1 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
  have d02 : dist (C.chart false !₂[1, 1]) (C.chart false !₂[1, 0]) = 1 := by
    rw [hb false 1 1 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
  have d03 : dist (C.chart false !₂[1, 1]) (C.chart false !₂[2, 1]) = 1 := by
    rw [hb false 1 1 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
  have d04 : dist (C.chart false !₂[1, 1]) (C.chart false !₂[1, 2]) = 1 := by
    rw [hb false 1 1 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
  have d05 : dist (C.chart false !₂[1, 1]) (C.chart true !₂[2, 1]) = 1 := by
    rw [eκ, hb true 1 1 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
  have d06 : dist (C.chart false !₂[1, 1]) (C.chart true !₂[1, 2]) = 1 := by
    rw [eκ, hb true 1 1 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
  have d12 : dist (C.chart false !₂[0, 1]) (C.chart false !₂[1, 0]) = √2 := by
    rw [hb false 0 1 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
  have d13 : dist (C.chart false !₂[0, 1]) (C.chart false !₂[2, 1]) = 2 := by
    rw [hb false 0 1 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have d14 : dist (C.chart false !₂[0, 1]) (C.chart false !₂[1, 2]) = √2 := by
    rw [hb false 0 1 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
  have d15 : dist (C.chart false !₂[0, 1]) (C.chart true !₂[2, 1]) = 2 := by
    rw [eα, hb true 0 1 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have d16 : dist (C.chart false !₂[0, 1]) (C.chart true !₂[1, 2]) = √2 := by
    rw [eα, hb true 0 1 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
  have d23 : dist (C.chart false !₂[1, 0]) (C.chart false !₂[2, 1]) = √2 := by
    rw [hb false 1 0 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
  have d24 : dist (C.chart false !₂[1, 0]) (C.chart false !₂[1, 2]) = 2 := by
    rw [hb false 1 0 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have d25 : dist (C.chart false !₂[1, 0]) (C.chart true !₂[2, 1]) = √2 := by
    rw [eβ, hb true 1 0 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
  have d26 : dist (C.chart false !₂[1, 0]) (C.chart true !₂[1, 2]) = 2 := by
    rw [eβ, hb true 1 0 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have d34 : dist (C.chart false !₂[2, 1]) (C.chart false !₂[1, 2]) = √2 := by
    rw [hb false 2 1 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
  have d35 : dist (C.chart false !₂[2, 1]) (C.chart true !₂[2, 1]) = 2 := by
    have h := cross_corner hX hjoint C 0
    rwa [corner_add_single_zero] at h
  have d36 : dist (C.chart false !₂[2, 1]) (C.chart true !₂[1, 2]) = 2 :=
    corner_dist C false
  have d45 : dist (C.chart false !₂[1, 2]) (C.chart true !₂[2, 1]) = 2 := by
    rw [dist_comm]
    exact corner_dist C true
  have d46 : dist (C.chart false !₂[1, 2]) (C.chart true !₂[1, 2]) = 2 := by
    have h := cross_corner hX hjoint C 1
    rwa [corner_add_single_one] at h
  have d56 : dist (C.chart true !₂[2, 1]) (C.chart true !₂[1, 2]) = √2 := by
    rw [hb true 2 1 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
  fin_cases i <;> fin_cases j <;> simp only [sevenPoints, sevenPoint] <;>
    simp <;>
    first
    | assumption
    | rwa [dist_comm]

theorem sevenPoint_realizable : ∀ (K : Type) [Field K], EuclideanSpectral K 2 →
    GeodesicSpectralCATZero K → SpectralRealizable K sevenPoint := by
  intro K _ h hCN
  obtain ⟨Y, _, Q, hY, hjoint, ⟨C⟩⟩ :=
    spectralCubeCharts_of_euclidean (ι := Fin 2) h (by simp) hCN
  exact realizable_of_points Q (sevenPoints C) (sevenPoints_dist hY hjoint C)

end

end B0008
