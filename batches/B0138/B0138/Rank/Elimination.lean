module

public import B0138.Rank.EliminationForm
public import B0138.Rank.LargeField
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Projection

@[expose] public section

namespace B0138

open Finset B0055 Function Matrix MultilinearSystem

variable {K : Type} [Field K] {n : ℕ}

noncomputable def equationMatrix (Γ : MultilinearSystem K (Fin n → K) 2) (x : Fin n → K) :
    Matrix (Fin n) (Fin n) K :=
  fun i k => if h : (i : ℕ) < Γ.size then
    (if 1 ∈ Γ.support ⟨i, h⟩ then Γ.form ⟨i, h⟩ ![x, Pi.single k 1] else 0) else 0

noncomputable def equationFunctional (Γ : MultilinearSystem K (Fin n → K) 2) (j : Fin Γ.size) :
    (Fin n → K) →ₗ[K] K where
  toFun x := Γ.form j (update 0 0 x) - Γ.form j (update 0 0 0)
  map_add' x y := form_update_sub_add (Γ.isMultilinearOn j) 0 0 x y
  map_smul' r x := by
    rw [RingHom.id_apply, smul_eq_mul]
    exact form_update_sub_smul (Γ.isMultilinearOn j) 0 0 r x

theorem form_vecCons_add {s : Finset (Fin 2)} {f : (Fin 2 → Fin n → K) → K}
    (hf : IsMultilinearOn s f) (x y w : Fin n → K) :
    f ![x + y, w] - f ![0, w] = (f ![x, w] - f ![0, w]) + (f ![y, w] - f ![0, w]) := by
  have h := form_update_sub_add hf ![0, w] 0 x y
  simpa only [← vecCons_eq_update_zero] using h

theorem form_vecCons_smul {s : Finset (Fin 2)} {f : (Fin 2 → Fin n → K) → K}
    (hf : IsMultilinearOn s f) (r : K) (x w : Fin n → K) :
    f ![r • x, w] - f ![0, w] = r * (f ![x, w] - f ![0, w]) := by
  have h := form_update_sub_smul hf ![0, w] 0 r x
  simpa only [← vecCons_eq_update_zero] using h

noncomputable def equationMatrixLinear (Γ : MultilinearSystem K (Fin n → K) 2) :
    (Fin n → K) →ₗ[K] Matrix (Fin n) (Fin n) K where
  toFun x := equationMatrix Γ x - equationMatrix Γ 0
  map_add' x y := by
    ext i k
    simp only [Matrix.sub_apply, Matrix.add_apply, equationMatrix]
    split_ifs
    · exact form_vecCons_add (Γ.isMultilinearOn _) x y _
    · ring
    · ring
  map_smul' r x := by
    ext i k
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, equationMatrix,
      RingHom.id_apply]
    split_ifs
    · exact form_vecCons_smul (Γ.isMultilinearOn _) r x _
    · ring
    · ring

theorem equationMatrix_add_smul (Γ : MultilinearSystem K (Fin n → K) 2) (a u : Fin n → K)
    (ξ : K) :
    equationMatrix Γ (a + ξ • u) = equationMatrix Γ a + ξ • equationMatrixLinear Γ u := by
  have h := (equationMatrixLinear Γ).map_add a (ξ • u)
  rw [map_smul] at h
  have h' : equationMatrixLinear Γ (a + ξ • u) =
      equationMatrix Γ (a + ξ • u) - equationMatrix Γ 0 := rfl
  have h'' : equationMatrixLinear Γ a = equationMatrix Γ a - equationMatrix Γ 0 := rfl
  rw [h', h'', sub_eq_iff_eq_add] at h
  rw [h]
  abel

theorem mem_variety_of_equationMatrix {Γ : MultilinearSystem K (Fin n → K) 2}
    (hs : Γ.size ≤ n) (h0 : (0 : Fin 2 → Fin n → K) ∈ Γ.variety) {x y : Fin n → K}
    (hx : ∀ j, 1 ∉ Γ.support j → equationFunctional Γ j x = 0)
    (hy : equationMatrix Γ x *ᵥ y = 0) : ![x, y] ∈ Γ.variety := by
  rw [mem_variety]
  intro j
  by_cases hj : 1 ∈ Γ.support j
  · have hrow := congrFun hy ⟨j, lt_of_lt_of_le j.2 hs⟩
    have hE : ∀ k, equationMatrix Γ x ⟨j, lt_of_lt_of_le j.2 hs⟩ k =
        Γ.form j ![x, Pi.single k 1] := fun k => by
      simp [equationMatrix, hj]
    simp only [mulVec, dotProduct, hE, Pi.zero_apply] at hrow
    rw [vecCons_eq_update x y, form_update_eq_sum (Γ.isMultilinearOn j) ![x, 0] hj y]
    simp only [← vecCons_eq_update]
    calc ∑ k, y k * Γ.form j ![x, Pi.single k 1] = ∑ k, Γ.form j ![x, Pi.single k 1] * y k :=
          sum_congr rfl fun k _ => mul_comm _ _
      _ = 0 := hrow
  · have e₁ : Γ.form j ![x, y] = Γ.form j ![x, 0] := by
      rw [vecCons_eq_update x y]
      exact form_update_eq_of_notMem Γ ![x, 0] hj y
    have e₂ : (update 0 0 x : Fin 2 → Fin n → K) = ![x, 0] := by
      funext l
      fin_cases l <;> simp
    have e₃ : (update 0 0 0 : Fin 2 → Fin n → K) = 0 := by
      funext l
      fin_cases l <;> simp
    have h := hx j hj
    simp only [equationFunctional, LinearMap.coe_mk, AddHom.coe_mk, e₂, e₃] at h
    rw [mem_variety.1 h0 j, sub_zero] at h
    rw [e₁]
    exact h

theorem rank_equationMatrix_le (Γ : MultilinearSystem K (Fin n → K) 2) (x : Fin n → K) :
    (equationMatrix Γ x).rank ≤ #(univ.filter fun j : Fin Γ.size => 1 ∈ Γ.support j) := by
  classical
  let w : Fin n → K := fun i =>
    if h : (i : ℕ) < Γ.size then (if 1 ∈ Γ.support ⟨i, h⟩ then 1 else 0) else 0
  have hM : equationMatrix Γ x = diagonal w * equationMatrix Γ x := by
    ext i k
    rw [diagonal_mul]
    simp only [w, equationMatrix]
    split_ifs <;> simp
  rw [hM]
  refine (rank_mul_le_left _ _).trans ?_
  rw [rank_diagonal]
  have key : ∀ i : {i : Fin n // w i ≠ 0},
      ∃ h : ((i : Fin n) : ℕ) < Γ.size, 1 ∈ Γ.support ⟨i, h⟩ := by
    rintro ⟨i, hi⟩
    simp only [w] at hi
    split_ifs at hi with h1 h2
    · exact ⟨h1, h2⟩
    · exact absurd rfl hi
    · exact absurd rfl hi
  choose hlt hmem using key
  calc Fintype.card {i // w i ≠ 0} ≤ Fintype.card {j : Fin Γ.size // 1 ∈ Γ.support j} :=
      Fintype.card_le_of_injective (fun i => ⟨⟨i.1, hlt i⟩, hmem i⟩) fun i i' hii' =>
        Subtype.ext (Fin.ext (by simpa using congrArg (fun j => ((j.1 : Fin Γ.size) : ℕ)) hii'))
    _ = _ := by rw [Fintype.card_subtype]

theorem exists_elimination [Fintype K] [DecidableEq K] (S : (Fin 4 → Fin n → K) →ₘₗ[K] K)
    (Γ : MultilinearSystem K (Fin n → K) 2) (t : ℝ) (m : ℕ) (hm : 2 ≤ m)
    (hmq : m ≤ Fintype.card K) (ht : 0 ≤ t) (h0 : (0 : Fin 2 → Fin n → K) ∈ Γ.variety)
    (hrank : ∀ x ∈ Γ.variety, ((fibreMatrix S x).rank : ℝ) ≤ t) :
    ∃ T' : (Fin 4 → Fin n → K) →ₘₗ[K] K, Statements.PartitionRankLE ⇑(S - T') (2 * Γ.size) ∧
      AnalyticRankLE T' (Γ.size / (m - 1) + m * t) := by
  classical
  have hm1 : (0 : ℝ) < m - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hr0 : (0 : ℝ) ≤ Γ.size / (m - 1) + m * t := by positivity
  by_cases hsn : n ≤ Γ.size
  · refine ⟨0, ?_, analyticRankLE_zero hr0⟩
    rw [sub_zero]
    exact partitionRankLE_mono (by norm_num) (partitionRankLE_card S) (by omega)
  push Not at hsn
  have hJ : #(univ.filter fun j : Fin Γ.size => 1 ∈ Γ.support j) +
      #(univ.filter fun j : Fin Γ.size => 1 ∉ Γ.support j) = Γ.size := by
    rw [card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
  let Φ : (Fin n → K) →ₗ[K] (univ.filter fun j : Fin Γ.size => 1 ∉ Γ.support j) → K :=
    LinearMap.pi fun j => equationFunctional Γ j.1
  let U := LinearMap.ker Φ
  have hUeq : ∀ x ∈ U, ∀ j, 1 ∉ Γ.support j → equationFunctional Γ j x = 0 :=
    fun x hx j hj => by
      have := congrFun (LinearMap.mem_ker.1 hx) ⟨j, mem_filter.2 ⟨mem_univ _, hj⟩⟩
      simpa [Φ] using this
  have hUdim : n ≤ Module.finrank K U +
      #(univ.filter fun j : Fin Γ.size => 1 ∉ Γ.support j) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker Φ
    have h2 := Submodule.finrank_le (LinearMap.range Φ)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h2
    rw [Module.finrank_fin_fun] at h1
    have hU : Module.finrank K U = Module.finrank K (LinearMap.ker Φ) := rfl
    omega
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl U
  have hCdim := Submodule.finrank_add_eq_of_isCompl hC
  rw [Module.finrank_fin_fun] at hCdim
  let π : (Fin n → K) →ₗ[K] Fin n → K := U.subtype ∘ₗ U.projectionOnto C hC
  let b := Module.finBasis K C
  let μ : Fin (Module.finrank K C) → (Fin n → K) →ₗ[K] K := fun i =>
    LinearMap.proj i ∘ₗ (b.equivFun : C →ₗ[K] Fin (Module.finrank K C) → K) ∘ₗ
      C.projectionOnto U hC.symm
  have hπ : ∀ x, x = π x + ∑ i, μ i x • (b i : Fin n → K) := fun x => by
    have h1 := congrArg (fun f : (Fin n → K) →ₗ[K] Fin n → K => f x)
      (Submodule.subtype_comp_projectionOnto_add_eq_id hC)
    simp only [LinearMap.add_apply, LinearMap.comp_apply, Submodule.subtype_apply,
      LinearMap.id_apply] at h1
    have h3 : ((C.projectionOnto U hC.symm x : C) : Fin n → K) =
        ∑ i, μ i x • (b i : Fin n → K) := by
      conv_lhs => rw [← b.sum_equivFun (C.projectionOnto U hC.symm x)]
      rw [Submodule.coe_sum]
      simp [μ]
    rw [← h3]
    exact h1.symm
  have hπU : ∀ x, π x ∈ U := fun x => Submodule.coe_mem _
  obtain ⟨a, haU, hamax⟩ := exists_max_image (univ.filter fun x => x ∈ U)
    (fun x => (equationMatrix Γ x).rank) ⟨0, mem_filter.2 ⟨mem_univ _, U.zero_mem⟩⟩
  have ha : a ∈ U := (mem_filter.1 haU).2
  have hmax : ∀ x ∈ U, (equationMatrix Γ x).rank ≤ (equationMatrix Γ a).rank :=
    fun x hx => hamax x (mem_filter.2 ⟨mem_univ _, hx⟩)
  have haξ : ∀ (x : Fin n → K) (ξ : K), a + ξ • π x ∈ U := fun x ξ =>
    U.add_mem ha (U.smul_mem ξ (hπU x))
  have hℓJ := rank_equationMatrix_le Γ a
  have hℓn : (equationMatrix Γ a).rank ≤ n := rank_le_width _
  obtain ⟨V, P, e, hV, hP, hVP⟩ := exists_rank_normal_form (equationMatrix Γ a)
  have hV' : IsUnit V.det := (isUnit_iff_isUnit_det V).1 hV
  have hP' : IsUnit P.det := (isUnit_iff_isUnit_det P).1 hP
  have hNa : normalizedMatrix V P e (equationMatrix Γ a) = fromBlocks 1 0 0 0 := by
    rw [normalizedMatrix, hVP, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]
  let B := upperRightBlock V P e (equationMatrixLinear Γ)
  obtain ⟨hT, hPR⟩ := isMultilinearOn_eliminationForm S e hP' a π B μ
    (fun i => (b i : Fin n → K)) hπ
  obtain ⟨Δ, h0Δ, hΔ⟩ : ∃ Δ : Finset K, (0 : K) ∈ Δ ∧ #Δ = m := by
    obtain ⟨D, hDsub, hDcard⟩ := exists_subset_card_eq (s := univ.erase (0 : K)) (n := m - 1)
      (by rw [card_erase_of_mem (mem_univ _), card_univ]; omega)
    refine ⟨insert 0 D, mem_insert_self _ _, ?_⟩
    rw [card_insert_of_notMem fun h => by simpa using hDsub h, hDcard]
    omega
  refine ⟨B0055.toMultilinearMap _ hT, ?_, ?_⟩
  · refine partitionRankLE_mono (by norm_num) (partitionRankLE_congr hPR fun h => rfl) ?_
    omega
  refine analyticRankLE_mono
    (analyticRankLE_of_sum _ (((equationMatrix Γ a).rank : ℝ) / (m - 1) + m * t) fun x => ?_) ?_
  swap
  · have h1 : ((equationMatrix Γ a).rank : ℝ) ≤ Γ.size := by
      have := card_le_univ (univ.filter fun j : Fin Γ.size => 1 ∈ Γ.support j)
      rw [Fintype.card_fin] at this
      exact_mod_cast hℓJ.trans this
    have := div_le_div_of_nonneg_right h1 hm1.le
    linarith
  obtain ⟨N, hNdef⟩ : ∃ N, normalizedMatrix V P e (equationMatrixLinear Γ (π x)) = N :=
    ⟨_, rfl⟩
  have hB : B (π x) = N.toBlocks₁₂ := by
    rw [← hNdef]
    rfl
  have hN : ∀ ξ : K, normalizedMatrix V P e (equationMatrix Γ (a + ξ • π x)) =
      fromBlocks (1 + ξ • N.toBlocks₁₁) (ξ • N.toBlocks₁₂) (ξ • N.toBlocks₂₁)
        (ξ • N.toBlocks₂₂) := fun ξ => by
    rw [equationMatrix_add_smul, normalizedMatrix_add, normalizedMatrix_smul, hNa, hNdef]
    conv_lhs => rw [← fromBlocks_toBlocks N, fromBlocks_smul, fromBlocks_add]
    simp only [zero_add]
  have hNr : ∀ ξ ∈ Δ, (fromBlocks (1 + ξ • N.toBlocks₁₁) (ξ • N.toBlocks₁₂)
      (ξ • N.toBlocks₂₁) (ξ • N.toBlocks₂₂)).rank ≤ (equationMatrix Γ a).rank := fun ξ _ => by
    rw [← hN ξ]
    exact (rank_normalizedMatrix_le V P e _).trans (hmax _ (haξ x ξ))
  obtain ⟨G, hGc, hGv⟩ := exists_kernel_interpolation N.toBlocks₁₁ N.toBlocks₁₂ N.toBlocks₂₁
    N.toBlocks₂₂ Δ h0Δ hNr
  rw [hΔ] at hGc
  have hg : Module.finrank K G ≤ Fintype.card (Fin n) - (equationMatrix Γ a).rank := by
    have := Submodule.finrank_le G
    rwa [Module.finrank_fin_fun] at this
  have hYrank : ∀ y ∈ univ.filter fun y : Fin n → K => coordinates P e y ∘ Sum.inr ∈ G,
      ((fibreMatrix (B0055.toMultilinearMap _ hT) ![x, y]).rank : ℝ) ≤ m * t := by
    intro y hy
    obtain ⟨v, hv₀, hv₁, hv₂⟩ := hGv _ (mem_filter.1 hy).2
    rw [← hB] at hv₁
    rw [fibreMatrix_eliminationForm_eq_sum S P e a π B hT x y Δ v hv₁ hv₂]
    calc ((∑ ξ ∈ Δ, fibreMatrix S ![a + ξ • π x, coordinateVector P e (v ξ)]).rank : ℝ)
        ≤ ∑ ξ ∈ Δ, ((fibreMatrix S ![a + ξ • π x, coordinateVector P e (v ξ)]).rank : ℝ) := by
          exact_mod_cast rank_sum_le Δ _
      _ ≤ ∑ ξ ∈ Δ, t := sum_le_sum fun ξ hξ => by
          have h := hv₀ ξ hξ
          rw [← hN ξ] at h
          exact hrank _ (mem_variety_of_equationMatrix hsn.le h0 (hUeq _ (haξ x ξ))
            (mulVec_eq_zero_of_normalizedMatrix P e hV' h))
      _ = m * t := by rw [sum_const, hΔ, nsmul_eq_mul]
  have hsum := card_mul_rpow_le_sum (B0055.toMultilinearMap _ hT) x _ hYrank
  have hq : (1 : ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hn : n = (equationMatrix Γ a).rank + (Fintype.card (Fin n) - (equationMatrix Γ a).rank) := by
    rw [Fintype.card_fin]
    omega
  refine pow_le_rpow_mul_of_count hq hn hg hm hGc ?_
  calc (Fintype.card K : ℝ) ^ (((equationMatrix Γ a).rank + Module.finrank K G : ℕ) : ℝ) *
        (Fintype.card K : ℝ) ^ ((n : ℝ) - m * t)
      = (#(univ.filter fun y : Fin n → K => coordinates P e y ∘ Sum.inr ∈ G) : ℝ) *
        (Fintype.card K : ℝ) ^ ((n : ℝ) - m * t) := by
        rw [card_filter_coordinates_mem e hP' G, Real.rpow_natCast, Nat.cast_pow]
    _ ≤ _ := hsum

end B0138
