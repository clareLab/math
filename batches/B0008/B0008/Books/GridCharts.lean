import B0008.Common
import B0008.Statements.Attachment
import OAI.LinearAlgebra.SpectralBooks.GridCubeConstruction

namespace B0008

open B0008.Statements
open OAI.LinearAlgebra.SpectralBooks OAI.HyperbolicObstruction OAI.MatrixMultiplication
open Set
open scoped Classical

noncomputable section

variable {K : Type} [Field K] {ι : Type} [Fintype ι]

def cornerPoint : Option (coordinateCubeCorners ι 1) → EuclideanSpace ℝ ι
  | none => 0
  | some z => (2 : ℝ) • z.val

def cornerSet {X : Type} (s : EuclideanSpace ℝ ι → X) : Finset X :=
  Finset.univ.image fun w => s (cornerPoint w)

theorem cornerPoint_mem_grid (n : ℕ) (w : Option (coordinateCubeCorners ι 1)) :
    cornerPoint w ∈ cubeGrid ι n := by
  cases w with
  | none => exact zero_mem_cubeGrid ι n
  | some z => exact double_corner_mem_cubeGrid n z.prop

theorem cornerPoint_mem_cube (w : Option (coordinateCubeCorners ι 1)) :
    cornerPoint w ∈ coordinateCube ι 2 :=
  cubeGrid_subset ι 0 (cornerPoint_mem_grid 0 w)

theorem cornerSet_comp {X Y : Type} (f : X → Y) (s : EuclideanSpace ℝ ι → X) :
    cornerSet (f ∘ s) = (cornerSet s).image f := by
  simp only [cornerSet, Finset.image_image]
  rfl

theorem cornerSet_eq {X : Type} (s : EuclideanSpace ℝ ι → X) :
    cornerSet s = insert (s 0) (Finset.univ.image fun z : coordinateCubeCorners ι 1 =>
      s ((2 : ℝ) • z.val)) := by
  ext y
  simp only [cornerSet, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Option.exists, cornerPoint]
  constructor
  · rintro (h | ⟨z, h⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨z, h⟩
  · rintro (h | ⟨z, h⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨z, h⟩

theorem cornerSet_subset_grid {X : Type} (s : EuclideanSpace ℝ ι → X) (n : ℕ) :
    cornerSet s ⊆ (cubeGrid ι n).image s := by
  intro y hy
  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hy
  exact Finset.mem_image_of_mem s (cornerPoint_mem_grid n w)

theorem center_mem_cornerSet {X : Type} (s : EuclideanSpace ℝ ι → X) : s 0 ∈ cornerSet s :=
  Finset.mem_image.mpr ⟨none, Finset.mem_univ _, rfl⟩

theorem corner_norm_pos [Nonempty ι] {z : EuclideanSpace ℝ ι}
    (hz : z ∈ coordinateCubeCorners ι 1) : 0 < ‖z‖ := by
  apply norm_pos_iff.mpr
  intro h0
  have h := mem_coordinateCubeCorners_iff.mp hz (Classical.arbitrary ι)
  rw [h0] at h
  norm_num at h

theorem diagonal_image_eq {X Y : Type} [MetricSpace X] [MetricSpace Y]
    (P : SpectralPlacementPrices K X) (Q : SpectralPlacementPrices K Y) (f : X → Y)
    (S : Finset X)
    (h : ∀ (I : Type) [Fintype I] (T : SiteTensor.Raw.{0} I K) (p : I → X), (∀ i, p i ∈ S) →
      Q.price T (f ∘ p) = P.price T p) :
    Q.diagonal (S.image f) = P.diagonal S := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  have : Nonempty S := hS.to_subtype
  have h1 := P.price_binaryDiagonal_eq (fun i : S => i.val)
  have h2 := Q.price_binaryDiagonal_eq (f ∘ fun i : S => i.val)
  have e1 : Finset.univ.image (fun i : S => i.val) = S := by simp
  have e2 : Finset.univ.image (f ∘ fun i : S => i.val) = S.image f := by
    rw [← Finset.image_image, e1]
  rw [e1] at h1
  rw [e2] at h2
  rw [← h1, ← h2]
  exact h S _ _ (fun i => i.prop)

theorem diagonal_map {X Y : Type} [MetricSpace X] [MetricSpace Y]
    {P : SpectralPlacementPrices K X} {Q : SpectralPlacementPrices K Y} (e : PriceEmbedding P Q)
    (S : Finset X) : Q.diagonal (S.image e.map) = P.diagonal S :=
  diagonal_image_eq P Q e.map S (fun _ _ T p _ => e.price T p)

theorem diagonal_union_le {X : Type} [MetricSpace X] (P : SpectralPlacementPrices K X)
    {A B B' : Finset X} (hB' : B'.Nonempty) (hsub : B' ⊆ B)
    (hle : P.diagonal B ≤ P.diagonal B') : P.diagonal (A ∪ B) ≤ P.diagonal (A ∪ B') := by
  have hi : B' ⊆ (A ∪ B') ∩ B := Finset.subset_inter Finset.subset_union_right hsub
  have h : P.diagonal ((A ∪ B') ∪ B) + P.diagonal ((A ∪ B') ∩ B) ≤
      P.diagonal (A ∪ B') + P.diagonal B := P.intersectingSubmodular (hB'.mono hi)
  have h2 : (A ∪ B') ∪ B = A ∪ B := by
    rw [Finset.union_assoc, Finset.union_eq_right.mpr hsub]
  have h3 := P.diagonal_mono hi
  rw [h2] at h
  linarith

structure GridCharts {X : Type} [MetricSpace X] (P : SpectralPlacementPrices K X) (ι : Type)
    [Fintype ι] (n k : ℕ) where
  o : X
  chart : ℕ → EuclideanSpace ℝ ι → X
  center : ∀ l, chart l 0 = o
  dist_eq : ∀ l, ∀ x ∈ cubeGrid ι n, ∀ y ∈ cubeGrid ι n, dist (chart l x) (chart l y) = dist x y
  grid : P.diagonal ((cubeGrid ι n).image (chart 0)) = 2 * innerCubeWidth ι
  corner : P.diagonal (cornerSet (chart 0)) = 2 * innerCubeWidth ι
  aux : ∀ l, ∀ z ∈ coordinateCubeCorners ι 1, ∃ p, dist o p ≤ ‖z‖ ∧
    dist (chart 0 ((2 : ℝ) • z)) p ≤ ‖z‖ ∧ dist (chart l ((2 : ℝ) • z)) p ≤ ‖z‖
  total : ((k : ℝ) + 1) * innerCubeWidth ι ≤
    P.diagonal ((Finset.range k).biUnion fun l => cornerSet (chart l))

namespace GridCharts

variable {X Y : Type} [MetricSpace X] [MetricSpace Y] {P : SpectralPlacementPrices K X}
  {Q : SpectralPlacementPrices K Y} {n k : ℕ}

def map (S : GridCharts P ι n k) (e : PriceEmbedding P Q) : GridCharts Q ι n k where
  o := e.map S.o
  chart l := e.map ∘ S.chart l
  center l := by simp [S.center l]
  dist_eq l x hx y hy := by simp [e.isometry.dist_eq, S.dist_eq l x hx y hy]
  grid := by rw [← Finset.image_image, diagonal_map, S.grid]
  corner := by rw [cornerSet_comp, diagonal_map, S.corner]
  aux l z hz := by
    obtain ⟨p, h1, h2, h3⟩ := S.aux l z hz
    exact ⟨e.map p, by simpa [e.isometry.dist_eq] using h1, by simpa [e.isometry.dist_eq] using h2,
      by simpa [e.isometry.dist_eq] using h3⟩
  total := by
    simp only [cornerSet_comp]
    rw [← Finset.biUnion_image, diagonal_map]
    exact S.total

end GridCharts

theorem image_dite_grid {X : Type} (n : ℕ) (f : cubeGrid ι n → X) (c : X) :
    (cubeGrid ι n).image (fun x => if hx : x ∈ cubeGrid ι n then f ⟨x, hx⟩ else c) =
      Finset.univ.image f := by
  ext y
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, by simp [hx]⟩
  · rintro ⟨⟨x, hx⟩, rfl⟩
    exact ⟨x, hx, by simp [hx]⟩

theorem exists_gridCharts_two [Nonempty ι] (H : SpectralPlacementPrices K (EuclideanSpace ℝ ι))
    (hflat : ∀ (S : Finset (EuclideanSpace ℝ ι)) (hS : S.Nonempty),
      H.diagonal S = meanWidth S hS) (n : ℕ) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Finite X) (P : SpectralPlacementPrices K X),
      Nonempty (GridCharts P ι n 2) := by
  obtain ⟨A, ⟨G⟩⟩ := exists_finite_realizedGridDoubling H hflat
  let D := G.gridPrices hflat (fun n _ _ _ h => (A n).prices.diagonal_mono h)
    (fun n => (A n).prices.intersectingSubmodular)
  let F := D.family
  let s : ℕ → EuclideanSpace ℝ ι → (A n).carrier := fun l x =>
    if hx : x ∈ cubeGrid ι n then F.site n (decide (l = 1)) ⟨x, hx⟩ else D.place n gridCenter
  have hs : ∀ l x (hx : x ∈ cubeGrid ι n), s l x = F.site n (decide (l = 1)) ⟨x, hx⟩ :=
    fun l x hx => by simp [s, hx]
  have hcs : ∀ l, cornerSet (s l) = F.cornerSites n (decide (l = 1)) := by
    intro l
    rw [cornerSet_eq, hs l 0 (zero_mem_cubeGrid ι n), F.center]
    simp only [DoubledGridFamily.cornerSites]
    congr 1
    apply Finset.image_congr
    intro z _
    exact hs l _ (double_corner_mem_cubeGrid n z.prop)
  refine ⟨(A n).carrier, inferInstance, inferInstance, (A n).prices, ⟨{
    o := D.place n gridCenter
    chart := s
    center := fun l => by rw [hs l 0 (zero_mem_cubeGrid ι n)]; exact F.center n _
    dist_eq := fun l x hx y hy => by
      rw [hs l x hx, hs l y hy]
      exact F.wire n _ ⟨x, hx⟩ ⟨y, hy⟩
    grid := by
      have h := D.grid_price n false
      simp only [DoubledGridFamily.gridSites] at h
      rw [← image_dite_grid n (F.site n false) (D.place n gridCenter)] at h
      exact h
    corner := by
      rw [hcs 0]
      exact D.corner_price n false
    aux := fun l z hz => by
      obtain ⟨p, h1, h2⟩ := F.auxiliary n z hz
      refine ⟨p, h1, ?_, ?_⟩
      · rw [hs 0 _ (double_corner_mem_cubeGrid n hz)]
        exact h2 _
      · rw [hs l _ (double_corner_mem_cubeGrid n hz)]
        exact h2 _
    total := by
      have h := D.corner_union_price n
      have e : (Finset.range 2).biUnion (fun l => cornerSet (s l)) =
          F.cornerSites n false ∪ F.cornerSites n true := by
        rw [show Finset.range 2 = {1, 0} by decide, Finset.biUnion_insert,
          Finset.singleton_biUnion, hcs 0, hcs 1, Finset.union_comm]
        rfl
      have h3 : (((2 : ℕ) : ℝ) + 1) * innerCubeWidth ι = 3 * innerCubeWidth ι := by norm_num
      rw [e, h3]
      exact h.ge }⟩⟩

theorem exists_gridCharts_succ (hA : Attachment) [Nonempty ι] {X : Type} [MetricSpace X] [Finite X]
    {P : SpectralPlacementPrices K X} {n k : ℕ} (S : GridCharts P ι n k) (hk : 0 < k) :
    ∃ (X' : Type) (_ : MetricSpace X') (_ : Finite X') (P' : SpectralPlacementPrices K X'),
      Nonempty (GridCharts P' ι n (k + 1)) := by
  have := Fintype.ofFinite X
  obtain ⟨G0, hG0⟩ : ∃ G0, G0 = (cubeGrid ι n).image (S.chart 0) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = G0.erase S.o := ⟨_, rfl⟩
  have hoG : S.o ∈ G0 := by
    rw [hG0, ← S.center 0]
    exact Finset.mem_image_of_mem _ (zero_mem_cubeGrid ι n)
  have hinsert : insert S.o C = G0 := by rw [hC]; exact Finset.insert_erase hoG
  have hCG : C ⊆ G0 := by rw [hC]; exact Finset.erase_subset _ _
  have hoC : S.o ∉ C := by rw [hC]; exact Finset.notMem_erase _ _
  have hmemG : ∀ a ∈ G0, a = S.o ∨ a ∈ C := by
    intro a ha
    by_cases h : a = S.o
    · exact Or.inl h
    · exact Or.inr (by rw [hC]; exact Finset.mem_erase.mpr ⟨h, ha⟩)
  have hsG : ∀ x ∈ cubeGrid ι n, S.chart 0 x ∈ G0 := by
    intro x hx
    rw [hG0]
    exact Finset.mem_image_of_mem _ hx
  obtain ⟨X', m', hf', P', e, j, w, hju, hpr, hdiag, haux⟩ :=
    hA K X P S.o C C 1 hoC subset_rfl zero_le_one
  have hcopy : ∀ T ⊆ G0, P'.diagonal (T.image j) = P.diagonal T := by
    intro T hT
    exact diagonal_image_eq P P' j T
      (fun I _ R p hp => hpr I R p (fun i => hmemG _ (hT (hp i))))
  have hjdist : ∀ a ∈ G0, ∀ b ∈ G0, dist (j a) (j b) = dist a b := by
    intro a ha b hb
    have hab : ({a, b} : Finset X) ⊆ G0 := by
      intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hc
      · exact ha
      · rw [Finset.mem_singleton.mp hc]
        exact hb
    have h := hcopy {a, b} hab
    rwa [Finset.image_insert, Finset.image_singleton, P'.diagonal_pair, P.diagonal_pair] at h
  obtain ⟨chart, h1, h2⟩ : ∃ chart : ℕ → EuclideanSpace ℝ ι → X',
      (∀ l, l ≠ k → chart l = e.map ∘ S.chart l) ∧ chart k = j ∘ S.chart 0 :=
    ⟨fun l => if l = k then j ∘ S.chart 0 else e.map ∘ S.chart l, fun l hl => by simp [hl],
      by simp⟩
  have h0 : chart 0 = e.map ∘ S.chart 0 := h1 0 (by omega)
  have hW : P.diagonal G0 = 2 * innerCubeWidth ι := by rw [hG0]; exact S.grid
  have hcG : cornerSet (S.chart 0) ⊆ G0 := by rw [hG0]; exact cornerSet_subset_grid _ n
  refine ⟨X', m', hf', P', ⟨{
    o := e.map S.o
    chart := chart
    center := fun l => by
      by_cases hl : l = k
      · rw [hl, h2, Function.comp_apply, S.center 0, hju]
      · rw [h1 l hl, Function.comp_apply, S.center l]
    dist_eq := fun l x hx y hy => by
      by_cases hl : l = k
      · rw [hl, h2, Function.comp_apply, Function.comp_apply, hjdist _ (hsG x hx) _ (hsG y hy)]
        exact S.dist_eq 0 x hx y hy
      · rw [h1 l hl, Function.comp_apply, Function.comp_apply, e.isometry.dist_eq]
        exact S.dist_eq l x hx y hy
    grid := by rw [h0, ← Finset.image_image, diagonal_map, S.grid]
    corner := by rw [h0, cornerSet_comp, diagonal_map, S.corner]
    aux := fun l z hz => by
      by_cases hl : l = k
      · have hd : dist S.o (S.chart 0 ((2 : ℝ) • z)) = 2 * ‖z‖ := by
          have h := S.dist_eq 0 0 (zero_mem_cubeGrid ι n) _ (double_corner_mem_cubeGrid n hz)
          rw [S.center 0, dist_zero_left, norm_smul] at h
          rw [h]
          norm_num
        have hpos := corner_norm_pos hz
        have hyC : S.chart 0 ((2 : ℝ) • z) ∈ C := by
          rcases hmemG _ (hsG _ (double_corner_mem_cubeGrid n hz)) with hy | hy
          · rw [hy, dist_self] at hd
            linarith
          · exact hy
        obtain ⟨ha1, ha2, ha3⟩ := haux _ hyC
        refine ⟨w (S.chart 0 ((2 : ℝ) • z)), ?_, ?_, ?_⟩
        · rw [dist_comm, ha1, hd]
          linarith
        · rw [h0, Function.comp_apply, dist_comm, ha2, hd]
          linarith
        · rw [hl, h2, Function.comp_apply, dist_comm, ha3, hd]
          linarith
      · obtain ⟨p, q1, q2, q3⟩ := S.aux l z hz
        refine ⟨e.map p, ?_, ?_, ?_⟩
        · rwa [e.isometry.dist_eq]
        · rwa [h0, Function.comp_apply, e.isometry.dist_eq]
        · rwa [h1 l hl, Function.comp_apply, e.isometry.dist_eq]
    total := by
      have hsplit : (Finset.range (k + 1)).biUnion (fun l => cornerSet (chart l)) =
          (cornerSet (S.chart 0)).image j ∪
            ((Finset.range k).biUnion fun l => cornerSet (S.chart l)).image e.map := by
        rw [Finset.range_add_one, Finset.biUnion_insert, h2, cornerSet_comp,
          Finset.biUnion_image]
        congr 1
        apply Finset.biUnion_congr rfl
        intro l hl
        rw [h1 l (Finset.mem_range.mp hl).ne, cornerSet_comp]
      obtain ⟨Gs, hGs⟩ : ∃ Gs, Gs = (Finset.range k).biUnion fun l => cornerSet (S.chart l) :=
        ⟨_, rfl⟩
      rw [← hGs] at hsplit
      have htot : ((k : ℝ) + 1) * innerCubeWidth ι ≤ P.diagonal Gs := by
        rw [hGs]
        exact S.total
      have hGne : Gs.Nonempty := ⟨S.o, by
        rw [hGs]
        exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr hk,
          by rw [← S.center 0]; exact center_mem_cornerSet _⟩⟩
      have hGX : Gs ⊆ Finset.univ := Finset.subset_univ _
      have hsub1 : Finset.univ.image e.map ∪ C.image j ⊆
          (Gs.image e.map ∪ G0.image j) ∪ Finset.univ.image e.map := by
        intro y hy
        rcases Finset.mem_union.mp hy with hy | hy
        · exact Finset.mem_union_right _ hy
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.image_subset_image hCG hy))
      have hI : Gs.image e.map ⊆ (Gs.image e.map ∪ G0.image j) ∩ Finset.univ.image e.map :=
        Finset.subset_inter Finset.subset_union_left (Finset.image_subset_image hGX)
      have hsm : P'.diagonal ((Gs.image e.map ∪ G0.image j) ∪ Finset.univ.image e.map) +
          P'.diagonal ((Gs.image e.map ∪ G0.image j) ∩ Finset.univ.image e.map) ≤
          P'.diagonal (Gs.image e.map ∪ G0.image j) + P'.diagonal (Finset.univ.image e.map) :=
        P'.intersectingSubmodular ((hGne.image _).mono hI)
      have hm1 := P'.diagonal_mono hsub1
      have hm2 := P'.diagonal_mono hI
      have hB : P'.diagonal (Finset.univ.image e.map) = P.diagonal Finset.univ :=
        diagonal_map e _
      have hGe : P'.diagonal (Gs.image e.map) = P.diagonal Gs := diagonal_map e _
      rw [hinsert, hW] at hdiag
      have hred : P'.diagonal (Gs.image e.map ∪ G0.image j) ≤
          P'.diagonal (Gs.image e.map ∪ (cornerSet (S.chart 0)).image j) := by
        have hle : P'.diagonal (G0.image j) ≤ P'.diagonal ((cornerSet (S.chart 0)).image j) := by
          rw [hcopy _ subset_rfl, hcopy _ hcG, hW, S.corner]
        exact diagonal_union_le P' ((Finset.univ_nonempty.image _).image _)
          (Finset.image_subset_image hcG) hle
      rw [hsplit, Finset.union_comm]
      push_cast
      have h2W : 2 * innerCubeWidth ι / (1 + 1) = innerCubeWidth ι := by ring
      linarith }⟩⟩

theorem exists_gridCharts (hA : Attachment) [Nonempty ι]
    (H : SpectralPlacementPrices K (EuclideanSpace ℝ ι))
    (hflat : ∀ (S : Finset (EuclideanSpace ℝ ι)) (hS : S.Nonempty),
      H.diagonal S = meanWidth S hS) (n t : ℕ) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Finite X) (P : SpectralPlacementPrices K X),
      Nonempty (GridCharts P ι n (t + 2)) := by
  induction t with
  | zero => exact exists_gridCharts_two H hflat n
  | succ t ih =>
    obtain ⟨X, _, _, P, ⟨S⟩⟩ := ih
    rw [show t + 1 + 2 = t + 2 + 1 by omega]
    exact exists_gridCharts_succ hA S (by omega)

end

end B0008
