import B0008.Books.GridCharts

namespace B0008

open B0008.Statements
open OAI.LinearAlgebra.SpectralBooks OAI.HyperbolicObstruction OAI.MatrixMultiplication
open Filter Set
open scoped Classical

noncomputable section

variable {K : Type} [Field K] {ι : Type} [Fintype ι]

theorem corners_subset_cube_one :
    (coordinateCubeCorners ι 1 : Set (EuclideanSpace ℝ ι)) ⊆ coordinateCube ι 1 := by
  rw [← convexHull_coordinateCubeCorners (by norm_num : (0 : ℝ) ≤ 1)]
  exact subset_convexHull _ _

theorem corners_subset_cube_two (a : ℝ) (ha : 0 ≤ a) (ha2 : a ≤ 2) :
    (coordinateCubeCorners ι a : Set (EuclideanSpace ℝ ι)) ⊆ coordinateCube ι 2 := by
  intro z hz j
  rcases mem_coordinateCubeCorners_iff.mp hz j with h | h <;> rw [h] <;>
    exact ⟨by linarith, by linarith⟩

theorem meanWidth_of_corners_subset (S : Finset (EuclideanSpace ℝ ι)) (hS : S.Nonempty)
    (h1 : coordinateCubeCorners ι 2 ⊆ S) (h2 : (S : Set _) ⊆ coordinateCube ι 2) :
    meanWidth S hS = 2 * innerCubeWidth ι := by
  have h := meanWidth_union_of_subset_convexHull (coordinateCubeCorners_nonempty ι 2) (T := S)
    (by rw [convexHull_coordinateCubeCorners (by norm_num : (0 : ℝ) ≤ 2)]; exact h2)
  rw [meanWidth_doubled_cube_corners] at h
  convert h using 2
  exact ((@Finset.union_eq_right _ (fun x y => Classical.propDecidable (x = y)) _ _).mpr h1).symm

theorem biUnion_cornerSet {Z : Type} (f : ℕ → EuclideanSpace ℝ ι → Z) (k : ℕ) :
    (Finset.range k).biUnion (fun l => cornerSet (f l)) =
      Finset.univ.image
        (fun a : {l // l ∈ Finset.range k} × Option (coordinateCubeCorners ι 1) =>
          f a.1.val (cornerPoint a.2)) := by
  ext y
  simp [cornerSet]

theorem corner_union_of_total {Z : Type} [MetricSpace Z] (P : SpectralPlacementPrices K Z)
    (χ : ℕ → EuclideanSpace ℝ ι → Z) {k : ℕ}
    (hagree : ∀ a b, (coordinateCube ι 1).EqOn (χ a) (χ b))
    (hwidth : ∀ l (S : Finset (EuclideanSpace ℝ ι)) (hS : S.Nonempty),
      (S : Set _) ⊆ coordinateCube ι 2 → P.diagonal (S.image (χ l)) = meanWidth S hS)
    (htotal : ((k : ℝ) + 1) * innerCubeWidth ι ≤
      P.diagonal ((Finset.range k).biUnion fun l => cornerSet (χ l)))
    {a b : ℕ} (ha : a < k) (hb : b < k) (hab : a ≠ b) :
    P.diagonal ((coordinateCubeCorners ι 2).image (χ a) ∪
      (coordinateCubeCorners ι 2).image (χ b)) = 3 * innerCubeWidth ι := by
  have hmono : ∀ ⦃S T : Finset Z⦄, S.Nonempty → S ⊆ T → P.diagonal S ≤ P.diagonal T :=
    fun _ _ _ h => P.diagonal_mono h
  have hsub : IntersectingSubmodular P.diagonal := P.intersectingSubmodular
  obtain ⟨Zs, hZs⟩ : ∃ Zs : Finset (EuclideanSpace ℝ ι),
      Zs = Finset.univ.image cornerPoint := ⟨_, rfl⟩
  obtain ⟨Ds, hDs⟩ : ∃ Ds, Ds = coordinateCubeCorners ι 1 ∪ Zs := ⟨_, rfl⟩
  have hC1 := corners_subset_cube_one (ι := ι)
  have hC1' := corners_subset_cube_two (ι := ι) 1 (by norm_num) (by norm_num)
  have hC2' := corners_subset_cube_two (ι := ι) 2 (by norm_num) (by norm_num)
  have hZs2 : (Zs : Set _) ⊆ coordinateCube ι 2 := by
    intro x hx
    rw [hZs] at hx
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hx
    exact cornerPoint_mem_cube w
  have hC2Zs : coordinateCubeCorners ι 2 ⊆ Zs := by
    intro x hx
    rw [doubled_cube_corners] at hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    rw [hZs]
    exact Finset.mem_image.mpr ⟨some ⟨z, hz⟩, Finset.mem_univ _, rfl⟩
  have hDs2 : (Ds : Set _) ⊆ coordinateCube ι 2 := by
    rw [hDs, Finset.coe_union]
    exact Set.union_subset hC1' hZs2
  have hDne : Ds.Nonempty := by
    rw [hDs]
    exact (coordinateCubeCorners_nonempty ι 1).mono Finset.subset_union_left
  have hDW : ∀ l, P.diagonal (Ds.image (χ l)) = 2 * innerCubeWidth ι := fun l =>
    (hwidth l Ds hDne hDs2).trans (meanWidth_of_corners_subset Ds hDne
      (hC2Zs.trans (by rw [hDs]; exact Finset.subset_union_right)) hDs2)
  obtain ⟨Kc, hKc⟩ : ∃ Kc, Kc = (coordinateCubeCorners ι 1).image (χ 0) := ⟨_, rfl⟩
  have hK : ∀ l, (coordinateCubeCorners ι 1).image (χ l) = Kc := by
    intro l
    rw [hKc]
    exact Finset.image_congr (fun z hz => hagree l 0 (hC1 hz))
  have hKW : P.diagonal Kc = innerCubeWidth ι := by
    rw [hKc, hwidth 0 _ (coordinateCubeCorners_nonempty ι 1) hC1']
    rfl
  have hKD : ∀ l, Kc ⊆ Ds.image (χ l) := by
    intro l
    rw [← hK l, hDs]
    exact Finset.image_subset_image Finset.subset_union_left
  have hKne : Kc.Nonempty := by
    rw [hKc]
    exact (coordinateCubeCorners_nonempty ι 1).image _
  have hZD : ∀ l, cornerSet (χ l) ⊆ Ds.image (χ l) := by
    intro l
    have e : cornerSet (χ l) = Zs.image (χ l) := by
      rw [hZs, cornerSet, Finset.image_image]
      rfl
    rw [e, hDs]
    exact Finset.image_subset_image Finset.subset_union_right
  have hCD : ∀ l, (coordinateCubeCorners ι 2).image (χ l) ⊆ Ds.image (χ l) := by
    intro l
    apply Finset.image_subset_image
    rw [hDs]
    exact hC2Zs.trans Finset.subset_union_right
  have hC2W : ∀ l, P.diagonal ((coordinateCubeCorners ι 2).image (χ l)) =
      2 * innerCubeWidth ι := fun l =>
    (hwidth l _ (coordinateCubeCorners_nonempty ι 2) hC2').trans meanWidth_doubled_cube_corners
  have hup : P.diagonal (Ds.image (χ a) ∪ Ds.image (χ b)) ≤ 3 * innerCubeWidth ι := by
    have hI : Kc ⊆ Ds.image (χ a) ∩ Ds.image (χ b) := Finset.subset_inter (hKD a) (hKD b)
    have h : P.diagonal (Ds.image (χ a) ∪ Ds.image (χ b)) +
        P.diagonal (Ds.image (χ a) ∩ Ds.image (χ b)) ≤
        P.diagonal (Ds.image (χ a)) + P.diagonal (Ds.image (χ b)) := hsub (hKne.mono hI)
    have h' := hmono hKne hI
    linarith [hDW a, hDW b]
  have hind : ∀ R : Finset ℕ, ∀ A : Finset Z, Kc ⊆ A →
      P.diagonal (A ∪ R.biUnion fun l => Ds.image (χ l)) ≤
        P.diagonal A + R.card * innerCubeWidth ι := by
    intro R
    induction R using Finset.induction_on with
    | empty =>
      intro A _
      simp
    | @insert l R hl ih =>
      intro A hA
      have h := intersectingSubmodular_union_increment hsub hmono hKne
        (hA.trans (Finset.subset_union_left (s₂ := R.biUnion fun l => Ds.image (χ l))))
        (Ds.image (χ l))
      rw [Finset.union_eq_right.mpr (hKD l), hDW l, hKW] at h
      rw [Finset.biUnion_insert, Finset.union_comm (Ds.image (χ l)), ← Finset.union_assoc,
        Finset.card_insert_of_notMem hl]
      have h2 := ih A hA
      push_cast
      linarith
  obtain ⟨Rr, hRr⟩ : ∃ Rr, Rr = ((Finset.range k).erase a).erase b := ⟨_, rfl⟩
  have hcard : Rr.card + 2 = k := by
    have hb' : b ∈ (Finset.range k).erase a :=
      Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_range.mpr hb⟩
    rw [hRr, Finset.card_erase_of_mem hb',
      Finset.card_erase_of_mem (Finset.mem_range.mpr ha), Finset.card_range]
    omega
  have hcover : (Finset.range k).biUnion (fun l => cornerSet (χ l)) ⊆
      (Ds.image (χ a) ∪ Ds.image (χ b)) ∪ Rr.biUnion fun l => Ds.image (χ l) := by
    intro y hy
    obtain ⟨l, hl, hy⟩ := Finset.mem_biUnion.mp hy
    by_cases hla : l = a
    · rw [hla] at hy
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (hZD a hy))
    by_cases hlb : l = b
    · rw [hlb] at hy
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (hZD b hy))
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨l, ?_, hZD l hy⟩)
    rw [hRr]
    exact Finset.mem_erase.mpr ⟨hlb, Finset.mem_erase.mpr ⟨hla, hl⟩⟩
  have hlow := hind Rr (Ds.image (χ a) ∪ Ds.image (χ b))
    ((hKD a).trans Finset.subset_union_left)
  have hm := P.diagonal_mono hcover
  have hc : ((Rr.card : ℕ) : ℝ) + 2 = (k : ℝ) := by exact_mod_cast hcard
  have key : ((k : ℝ) + 1) * innerCubeWidth ι =
      (Rr.card : ℝ) * innerCubeWidth ι + 3 * innerCubeWidth ι := by
    rw [← hc]
    ring
  have heq := union_price_eq_of_eq_on_subsets hsub hmono
    ((coordinateCubeCorners_nonempty ι 2).image (χ a))
    ((coordinateCubeCorners_nonempty ι 2).image (χ b)) (hCD a) (hCD b)
    ((hC2W a).trans (hDW a).symm) ((hC2W b).trans (hDW b).symm)
  rw [heq]
  linarith

variable {Y : ℕ → Type} [∀ n, MetricSpace (Y n)] {Q : ∀ n, SpectralPlacementPrices K (Y n)}
  {k : ℕ}

def doubledGridFamily (T : ∀ n, GridCharts (Q n) ι n k) (l : ℕ) :
    DoubledGridFamily ι (fun n => (T n).o) :=
  ⟨fun n kb x => cond kb ((T n).chart l x.val) ((T n).chart 0 x.val),
    fun n kb => by cases kb <;> exact (T n).center _,
    fun n kb x y => by cases kb <;> exact (T n).dist_eq _ _ x.prop _ y.prop,
    fun n z hz => by
      obtain ⟨p, h1, h2, h3⟩ := (T n).aux l z hz
      exact ⟨p, h1, fun kb => by cases kb <;> assumption⟩⟩

def limitChart (T : ∀ n, GridCharts (Q n) ι n k) (U : Ultrafilter ℕ) (l : ℕ) :
    EuclideanSpace ℝ ι → MetricLimit.Space (U := U) (X := Y) (o := fun n => (T n).o) :=
  (doubledGridFamily T l).chart U true

theorem doubledGridFamily_chart_false (T : ∀ n, GridCharts (Q n) ι n k) (U : Ultrafilter ℕ)
    (l : ℕ) :
    (doubledGridFamily T l).chart U false = limitChart T U 0 := rfl

theorem limit_total (T : ∀ n, GridCharts (Q n) ι n k) (U : Ultrafilter ℕ) (hk : 0 < k) :
    ((k : ℝ) + 1) * innerCubeWidth ι ≤
      (SpectralPlacementPrices.metricLimit (o := fun n => (T n).o) U Q).diagonal
        ((Finset.range k).biUnion fun l => cornerSet (limitChart T U l)) := by
  have : Nonempty ({l // l ∈ Finset.range k} × Option (coordinateCubeCorners ι 1)) :=
    ⟨(⟨0, Finset.mem_range.mpr hk⟩, none)⟩
  let p : {l // l ∈ Finset.range k} × Option (coordinateCubeCorners ι 1) →
      MetricLimit.Bounded U Y (fun n => (T n).o) :=
    fun a => (doubledGridFamily T a.1.val).gridSection U true (cornerPoint a.2)
  have hl := tendsto_metricLimitDiagonal (fun n => (Q n).diagonal)
    (fun n => (Q n).diagonal_singleton) (fun n _ p q => (Q n).diagonal_transport p q) p
  have him : Finset.univ.image (MetricLimit.point ∘ p) =
      (Finset.range k).biUnion fun l => cornerSet (limitChart T U l) := by
    rw [biUnion_cornerSet]
    rfl
  have hmesh : ∀ n, Finset.univ.image (fun a => (p a).val n) =
      (Finset.range k).biUnion fun l => cornerSet ((T n).chart l) := by
    intro n
    rw [biUnion_cornerSet]
    apply Finset.image_congr
    intro a _
    exact congrArg ((T n).chart a.1.val) (gridPoint_eq_of_mem (cornerPoint_mem_grid n a.2))
  rw [SpectralPlacementPrices.metricLimit_diagonal, ← him]
  exact ge_of_tendsto' hl (fun n => by rw [hmesh n]; exact (T n).total)

theorem exists_limit_charts [Nonempty ι] (hk : 2 ≤ k) (hCN : GeodesicSpectralCATZero K)
    (hS : ∀ n, ∃ (X : Type) (_ : MetricSpace X) (_ : Finite X)
      (P : SpectralPlacementPrices K X), Nonempty (GridCharts P ι n k)) :
    ∃ (Z : Type) (_ : MetricSpace Z) (R : SpectralPlacementPrices K Z) (hZ : CATZero Z),
      R.JointlyConvexDiagonal hZ ∧ ∃ χ : ℕ → EuclideanSpace ℝ ι → Z,
        (∀ l, ∀ x ∈ coordinateCube ι 2, ∀ y ∈ coordinateCube ι 2,
          dist (χ l x) (χ l y) = dist x y) ∧
        (∀ a b, (coordinateCube ι 1).EqOn (χ a) (χ b)) ∧
        (∀ a b, a < k → b < k → a ≠ b →
          R.diagonal ((coordinateCubeCorners ι 2).image (χ a) ∪
            (coordinateCubeCorners ι 2).image (χ b)) = 3 * innerCubeWidth ι) := by
  choose X mX fX P S using hS
  have hext : ∀ n, ∃ (Z : Type) (_ : MetricSpace Z) (R : SpectralPlacementPrices K Z),
      CATZero Z ∧ Nonempty (PriceEmbedding (P n) R) := fun n =>
    SpectralPlacementPrices.exists_finite_midpoint_extension.exists_catZero_extension hCN
      ⟨X n, mX n, fX n, P n⟩ ⟨(S n).some.o⟩
  choose Z mZ R hZ E using hext
  let T : ∀ n, GridCharts (R n) ι n k := fun n => (S n).some.map (E n).some
  let U : Ultrafilter ℕ := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hc : CATZero (MetricLimit.Space (U := U) (X := Z) (o := fun n => (T n).o)) :=
    MetricLimit.catZero hZ
  have hJn : ∀ n, (R n).JointlyConvexDiagonal (hZ n) := fun n =>
    (R n).jointlyConvexDiagonal_of_raw (hZ n) (SiteTensor.rawDiagonalJointConvexity K)
  have hj : (SpectralPlacementPrices.metricLimit (o := fun n => (T n).o) U R).JointlyConvexDiagonal
      hc := SpectralPlacementPrices.metricLimit_jointlyConvexDiagonal U R hZ hJn
  have hdist : ∀ l, ∀ x ∈ coordinateCube ι 2, ∀ y ∈ coordinateCube ι 2,
      dist (limitChart T U l x) (limitChart T U l y) = dist x y :=
    fun l x hx y hy => (doubledGridFamily T l).chart_dist U hU true hx hy
  have hagree : ∀ a b, (coordinateCube ι 1).EqOn (limitChart T U a) (limitChart T U b) := by
    intro a b x hx
    have ha := (doubledGridFamily T a).charts_agree U hU hZ hx
    have hb := (doubledGridFamily T b).charts_agree U hU hZ hx
    rw [doubledGridFamily_chart_false] at ha hb
    exact ha.symm.trans hb
  refine ⟨MetricLimit.Space (U := U) (X := Z) (o := fun n => (T n).o), inferInstance,
    SpectralPlacementPrices.metricLimit U R, hc, hj, limitChart T U, hdist, hagree, ?_⟩
  intro a b ha hb hab
  exact corner_union_of_total _ _ hagree
    (fun l S hS hSC => SpectralPlacementPrices.flatDiagonalLaw_chart _ hc hj
      (convex_coordinateCube (by norm_num)) (hdist l) S hS hSC)
    (limit_total T U (by omega)) ha hb hab

end

end B0008
