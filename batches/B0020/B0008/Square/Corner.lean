import B0008.Square.Width

namespace B0008

open OAI.LinearAlgebra.SpectralBooks Set
open scoped Classical

noncomputable section

variable {K : Type} [Field K] {X : Type} [MetricSpace X]

theorem two_le_dist_of_increment (Q : SpectralPlacementPrices K X) (S : Finset X) (x y w : X)
    (hw : w ∈ S)
    (hind : Q.diagonal (S ∪ {x} ∪ {y}) =
      Q.diagonal (S ∪ {x}) + Q.diagonal (S ∪ {y}) - Q.diagonal S)
    (hinc : Q.diagonal (S ∪ {y}) - Q.diagonal S = (√5 - 1) / 2)
    (hxw : dist x w = 3) (hyw : dist y w = √5) : 2 ≤ dist x y := by
  have hsub := Q.intersectingSubmodular (A := S ∪ {x}) (B := {x, y, w}) ⟨x, by simp⟩
  have hU : S ∪ {x} ∪ {x, y, w} = S ∪ {x} ∪ {y} := by
    ext z
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ((h | h) | h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
      · exact Or.inl (Or.inl (by rw [h]; exact hw))
    · rintro ((h | h) | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr (Or.inl h))
  have hI : ({x, w} : Finset X) ⊆ (S ∪ {x}) ∩ {x, y, w} := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    rcases hz with h | h
    · exact ⟨Or.inr h, Or.inl h⟩
    · exact ⟨Or.inl (by rw [h]; exact hw), Or.inr (Or.inr h)⟩
  have hmono := Q.diagonal_mono hI
  rw [Q.diagonal_pair, hxw] at hmono
  have htri := Q.diagonal_triangle_le_half_perimeter x y w
  rw [hyw, dist_comm w x, hxw] at htri
  rw [hU, hind] at hsub
  linarith

theorem chart_inner {Q : SpectralPlacementPrices K X} (C : SpectralCubeCharts (Fin 2) Q)
    (k : Bool) {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ coordinateCube (Fin 2) 1) :
    C.chart k z = C.chart false z := by
  cases k
  · rfl
  · exact (C.agree hz).symm

theorem cube_one_subset_two :
    coordinateCube (Fin 2) 1 ⊆ coordinateCube (Fin 2) 2 := by
  intro x hx j
  exact ⟨by linarith [(hx j).1], by linarith [(hx j).2]⟩

theorem chart_vec {Q : SpectralPlacementPrices K X} (C : SpectralCubeCharts (Fin 2) Q) (k : Bool)
    {a b c d : ℝ} (ha : a ∈ Icc (-2 : ℝ) 2) (hb : b ∈ Icc (-2 : ℝ) 2) (hc : c ∈ Icc (-2 : ℝ) 2)
    (hd : d ∈ Icc (-2 : ℝ) 2) :
    dist (C.chart k !₂[a, b]) (C.chart k !₂[c, d]) = √((a - c) ^ 2 + (b - d) ^ 2) := by
  rw [C.dist_eq k _ (vec_mem ha hb) _ (vec_mem hc hd), dist_vec]

theorem chart_independence {Q : SpectralPlacementPrices K X} (C : SpectralCubeCharts (Fin 2) Q)
    (k : Bool) {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ coordinateCube (Fin 2) 2)
    (hq : q ∈ coordinateCube (Fin 2) 2) :
    Q.diagonal ((coordinateCubeCorners (Fin 2) 1).image (C.chart false) ∪ {C.chart k p} ∪
        {C.chart (!k) q}) =
      Q.diagonal ((coordinateCubeCorners (Fin 2) 1).image (C.chart false) ∪ {C.chart k p}) +
        Q.diagonal ((coordinateCubeCorners (Fin 2) 1).image (C.chart false) ∪
          {C.chart (!k) q}) -
        Q.diagonal ((coordinateCubeCorners (Fin 2) 1).image (C.chart false)) := by
  cases k
  · have h := C.independence {p} {q} (by simpa using hp) (by simpa using hq)
    simp only [Finset.image_singleton] at h
    simpa only [Bool.not_false] using h
  · have h := C.independence {q} {p} (by simpa using hq) (by simpa using hp)
    simp only [Finset.image_singleton] at h
    simp only [Bool.not_true]
    rw [Finset.union_right_comm]
    linarith

theorem chart_increment {Q : SpectralPlacementPrices K X} (C : SpectralCubeCharts (Fin 2) Q)
    (k : Bool) :
    Q.diagonal ((coordinateCubeCorners (Fin 2) 1).image (C.chart false) ∪
        {C.chart k !₂[1, 2]}) -
      Q.diagonal ((coordinateCubeCorners (Fin 2) 1).image (C.chart false)) = (√5 - 1) / 2 := by
  have hcorner := corners_subset (r := 1) zero_le_one
  have hK : (coordinateCubeCorners (Fin 2) 1).image (C.chart false) =
      (coordinateCubeCorners (Fin 2) 1).image (C.chart k) :=
    Finset.image_congr (fun z hz => (chart_inner C k (hcorner hz)).symm)
  have hq : (!₂[1, 2] : EuclideanSpace ℝ (Fin 2)) ∈ coordinateCube (Fin 2) 2 :=
    vec_mem (by norm_num) (by norm_num)
  have hsub : ((insert !₂[1, 2] (coordinateCubeCorners (Fin 2) 1) : Finset _) : Set _) ⊆
      coordinateCube (Fin 2) 2 := by
    intro z hz
    rcases Finset.mem_insert.mp hz with h | h
    · rw [h]; exact hq
    · exact cube_one_subset_two (hcorner h)
  have hwide := C.width k _ (Finset.insert_nonempty _ _) hsub
  have hbase := C.width false _ (coordinateCubeCorners_nonempty (Fin 2) 1)
    (fun z hz => cube_one_subset_two (hcorner hz))
  rw [meanWidth_pentagon, Finset.image_insert, Finset.insert_eq, Finset.union_comm, ← hK]
    at hwide
  rw [hwide, hbase, innerCubeWidth]
  ring

theorem corner_dist {Q : SpectralPlacementPrices K X} (C : SpectralCubeCharts (Fin 2) Q)
    (k : Bool) : dist (C.chart k !₂[2, 1]) (C.chart (!k) !₂[1, 2]) = 2 := by
  have hk1 : (!₂[-1, 1] : EuclideanSpace ℝ (Fin 2)) ∈ coordinateCube (Fin 2) 1 :=
    vec_mem (by norm_num) (by norm_num)
  have hκ : (!₂[1, 1] : EuclideanSpace ℝ (Fin 2)) ∈ coordinateCube (Fin 2) 1 :=
    vec_mem (by norm_num) (by norm_num)
  have hw : C.chart false !₂[-1, 1] ∈ (coordinateCubeCorners (Fin 2) 1).image (C.chart false) :=
    Finset.mem_image_of_mem _ (by rw [corners_eq]; simp)
  have hxw : dist (C.chart k !₂[2, 1]) (C.chart false !₂[-1, 1]) = 3 := by
    rw [← chart_inner C k hk1, chart_vec C k (by norm_num) (by norm_num) (by norm_num)
      (by norm_num), show ((2 : ℝ) - -1) ^ 2 + (1 - 1) ^ 2 = 3 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hyw : dist (C.chart (!k) !₂[1, 2]) (C.chart false !₂[-1, 1]) = √5 := by
    rw [← chart_inner C (!k) hk1, chart_vec C (!k) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)]
    norm_num
  have hlow := two_le_dist_of_increment Q _ _ _ _ hw
    (chart_independence C k (vec_mem (by norm_num) (by norm_num))
      (vec_mem (by norm_num) (by norm_num)))
    (chart_increment C (!k)) hxw hyw
  have h1 : dist (C.chart k !₂[2, 1]) (C.chart k !₂[1, 1]) = 1 := by
    rw [chart_vec C k (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have h2 : dist (C.chart k !₂[1, 1]) (C.chart (!k) !₂[1, 2]) = 1 := by
    rw [chart_inner C k hκ, ← chart_inner C (!k) hκ,
      chart_vec C (!k) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hup := dist_triangle (C.chart k !₂[2, 1]) (C.chart k !₂[1, 1]) (C.chart (!k) !₂[1, 2])
  linarith

end

end B0008
