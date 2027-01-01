module

public import B0206.Statements.Auxiliary
public import Mathlib.LinearAlgebra.Basis.Bilinear

@[expose] public section

namespace B0206.Embedding

noncomputable section

open B0206 B0206.Base Module

structure CarnotData : Type 1 where
  carrier : Type
  [lieRing : LieRing carrier]
  [lieAlgebra : LieAlgebra ℝ carrier]
  [finiteDimensional : FiniteDimensional ℝ carrier]
  strat : Stratification carrier

attribute [instance] CarnotData.lieRing CarnotData.lieAlgebra CarnotData.finiteDimensional

abbrev Code : Type := ℕ × ℕ × ℕ × (ℕ → ℕ → ℕ → ℝ) × (ℕ → ℕ → ℝ)

section Code

variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤]

def structureConstant (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
    (i j k : ℕ) : ℝ :=
  if h : i < finrank ℝ 𝔤 ∧ j < finrank ℝ 𝔤 ∧ k < finrank ℝ 𝔤 then
    (finBasis ℝ 𝔤).coord ⟨k, h.2.2⟩ ⁅finBasis ℝ 𝔤 ⟨i, h.1⟩, finBasis ℝ 𝔤 ⟨j, h.2.1⟩⁆
  else 0

def horizontalCoordinate (σ : Stratification 𝔤) (i k : ℕ) : ℝ :=
  if h : i < σ.horizontalRank ∧ k < finrank ℝ 𝔤 then
    (finBasis ℝ 𝔤).coord ⟨k, h.2⟩ (σ.horizontalBasis ⟨i, h.1⟩ : 𝔤)
  else 0

def code (σ : Stratification 𝔤) : Code :=
  (finrank ℝ 𝔤, σ.horizontalRank, σ.step, structureConstant 𝔤, horizontalCoordinate σ)

theorem structureConstant_fin (i j k : Fin (finrank ℝ 𝔤)) :
    structureConstant 𝔤 i j k = (finBasis ℝ 𝔤).coord k ⁅finBasis ℝ 𝔤 i, finBasis ℝ 𝔤 j⁆ := by
  unfold structureConstant
  split_ifs with h
  · rfl
  · exact absurd ⟨i.2, j.2, k.2⟩ h

theorem horizontalCoordinate_fin (σ : Stratification 𝔤) (i : Fin σ.horizontalRank)
    (k : Fin (finrank ℝ 𝔤)) :
    horizontalCoordinate σ i k = (finBasis ℝ 𝔤).coord k (σ.horizontalBasis i : 𝔤) := by
  unfold horizontalCoordinate
  split_ifs with h
  · rfl
  · exact absurd ⟨i.2, k.2⟩ h

theorem lie_finBasis (i j : Fin (finrank ℝ 𝔤)) :
    ⁅finBasis ℝ 𝔤 i, finBasis ℝ 𝔤 j⁆ =
      ∑ k : Fin (finrank ℝ 𝔤), structureConstant 𝔤 i j k • finBasis ℝ 𝔤 k := by
  simp only [structureConstant_fin, Basis.coord_apply]
  exact ((finBasis ℝ 𝔤).sum_repr _).symm

theorem horizontalBasis_eq_sum (σ : Stratification 𝔤) (i : Fin σ.horizontalRank) :
    (σ.horizontalBasis i : 𝔤) =
      ∑ k : Fin (finrank ℝ 𝔤), horizontalCoordinate σ i k • finBasis ℝ 𝔤 k := by
  simp only [horizontalCoordinate_fin, Basis.coord_apply]
  exact ((finBasis ℝ 𝔤).sum_repr _).symm

end Code

section Transfer

variable {𝔤 𝔤' : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [LieRing 𝔤'] [LieAlgebra ℝ 𝔤'] [FiniteDimensional ℝ 𝔤']

theorem inner_sum_horizontalBasis (σ : Stratification 𝔤) (a : Fin σ.horizontalRank → ℝ) :
    σ.inner (∑ i, a i • σ.horizontalBasis i) (∑ i, a i • σ.horizontalBasis i) =
      ∑ i, a i * a i := by
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    σ.inner_horizontalBasis, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

theorem dist_map_le (σ : Stratification 𝔤) (σ' : Stratification 𝔤') (h2 : 2 ≤ σ.step)
    (φ : 𝔤 →ₗ[ℝ] 𝔤') (hφ : ∀ x y, φ ⁅x, y⁆ = ⁅φ x, φ y⁆) (hs : σ.step = σ'.step)
    (e : Fin σ.horizontalRank ≃ Fin σ'.horizontalRank)
    (he : ∀ i, φ (σ.horizontalBasis i) = σ'.horizontalBasis (e i)) (x y : 𝔤) :
    carnotCaratheodoryDist σ' (φ x) (φ y) ≤ carnotCaratheodoryDist σ x y := by
  have hmem : ∀ w : σ.layer 1, φ w ∈ σ'.layer 1 := by
    intro w
    rw [← σ.horizontalBasis.sum_repr w]
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, he]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (σ'.horizontalBasis (e i)).2
  let f : σ.layer 1 → σ'.layer 1 := fun w => ⟨φ w, hmem w⟩
  have hinner : ∀ w, σ'.inner (f w) (f w) = σ.inner w w := by
    intro w
    set a := σ.horizontalBasis.repr w
    have hw : w = ∑ i, a i • σ.horizontalBasis i := (σ.horizontalBasis.sum_repr w).symm
    have hfw : f w = ∑ j, a (e.symm j) • σ'.horizontalBasis j := by
      apply Subtype.ext
      change φ w = _
      conv_lhs => rw [hw]
      simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, he]
      exact Fintype.sum_equiv e _ _ fun i => by simp
    rw [hfw, inner_sum_horizontalBasis, hw, inner_sum_horizontalBasis]
    exact Fintype.sum_equiv e.symm _ _ fun j => rfl
  have hfold : ∀ (l : List (σ.layer 1)) (z : 𝔤), φ ((l.map Subtype.val).foldl
      (bchProduct σ.step) z) = ((l.map f).map Subtype.val).foldl (bchProduct σ'.step) (φ z) := by
    intro l
    induction l with
    | nil => intro z; rfl
    | cons w l ih =>
      intro z
      simp only [List.map_cons, List.foldl_cons]
      rw [ih, map_bchProduct φ hφ, hs]
  have hlen : ∀ l : List (σ.layer 1), σ'.polygonLength (l.map f) = σ.polygonLength l := by
    intro l
    simp only [Stratification.polygonLength, List.map_map]
    congr 1
    exact List.map_congr_left fun w _ => by simp only [Function.comp_apply, hinner]
  refine σ.le_carnotCaratheodoryDist h2 fun v hv => ?_
  rw [← hlen]
  exact σ'.carnotCaratheodoryDist_le _ (by rw [← hfold, hv])

theorem exists_dist_eq_of_code_eq (σ : Stratification 𝔤) (σ' : Stratification 𝔤')
    (h2 : 2 ≤ σ.step) (hc : code σ = code σ') :
    ∃ φ : 𝔤 ≃ₗ[ℝ] 𝔤', ∀ x y, carnotCaratheodoryDist σ' (φ x) (φ y) =
      carnotCaratheodoryDist σ x y := by
  simp only [code, Prod.mk.injEq] at hc
  obtain ⟨hn, hh, hs, hcst, hhor⟩ := hc
  set b := finBasis ℝ 𝔤
  set b' := finBasis ℝ 𝔤'
  let e : Fin (finrank ℝ 𝔤) ≃ Fin (finrank ℝ 𝔤') := finCongr hn
  let eh : Fin σ.horizontalRank ≃ Fin σ'.horizontalRank := finCongr hh
  let φ : 𝔤 ≃ₗ[ℝ] 𝔤' := b.equiv b' e
  have hφb : ∀ i, φ (b i) = b' (e i) := fun i => by simp only [φ, Basis.equiv_apply]
  have he : ∀ k, ((e k : Fin (finrank ℝ 𝔤')) : ℕ) = k := fun k => by simp [e]
  have heh : ∀ i, ((eh i : Fin σ'.horizontalRank) : ℕ) = i := fun i => by simp [eh]
  have hsum : ∀ c : ℕ → ℝ, φ (∑ k : Fin (finrank ℝ 𝔤), c k • b k) =
      ∑ k : Fin (finrank ℝ 𝔤'), c k • b' k := by
    intro c
    simp only [map_sum, map_smul, hφb]
    exact Fintype.sum_equiv e _ _ fun k => by rw [he]
  have hlie : ∀ x y, φ ⁅x, y⁆ = ⁅φ x, φ y⁆ := by
    let B₁ : 𝔤 →ₗ[ℝ] 𝔤 →ₗ[ℝ] 𝔤' := LinearMap.mk₂ ℝ (fun x y => φ ⁅x, y⁆)
      (fun x y z => by simp [add_lie]) (fun c x y => by simp [smul_lie])
      (fun x y z => by simp [lie_add]) (fun c x y => by simp [lie_smul])
    let B₂ : 𝔤 →ₗ[ℝ] 𝔤 →ₗ[ℝ] 𝔤' := LinearMap.mk₂ ℝ (fun x y => ⁅φ x, φ y⁆)
      (fun x y z => by simp [add_lie]) (fun c x y => by simp [smul_lie])
      (fun x y z => by simp [lie_add]) (fun c x y => by simp [lie_smul])
    have hB : B₁ = B₂ := by
      refine LinearMap.ext_basis b b fun i j => ?_
      simp only [B₁, B₂, LinearMap.mk₂_apply]
      rw [hφb, hφb, lie_finBasis, lie_finBasis]
      have hc : ∀ k : Fin (finrank ℝ 𝔤'), structureConstant 𝔤' (e i) (e j) k =
          structureConstant 𝔤 i j k := by
        intro k
        rw [← hcst, he, he]
      simp only [hc]
      exact hsum (fun k => structureConstant 𝔤 i j k)
    intro x y
    have h := LinearMap.congr_fun₂ hB x y
    simpa only [B₁, B₂, LinearMap.mk₂_apply] using h
  have hhb : ∀ i, φ (σ.horizontalBasis i) = σ'.horizontalBasis (eh i) := by
    intro i
    rw [horizontalBasis_eq_sum, horizontalBasis_eq_sum]
    have hc : ∀ k : Fin (finrank ℝ 𝔤'), horizontalCoordinate σ' (eh i) k =
        horizontalCoordinate σ i k := by
      intro k
      rw [← hhor, heh]
    simp only [hc]
    exact hsum (fun k => horizontalCoordinate σ i k)
  have h2' : 2 ≤ σ'.step := hs ▸ h2
  refine ⟨φ, fun x y => le_antisymm (dist_map_le σ σ' h2 φ.toLinearMap hlie hs eh hhb x y) ?_⟩
  have hlie' : ∀ x y, φ.symm ⁅x, y⁆ = ⁅φ.symm x, φ.symm y⁆ := by
    intro x y
    apply φ.injective
    rw [hlie, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
  have hhb' : ∀ j, φ.symm (σ'.horizontalBasis j) = σ.horizontalBasis (eh.symm j) := by
    intro j
    apply φ.injective
    rw [LinearEquiv.apply_symm_apply, hhb, Equiv.apply_symm_apply]
  have h := dist_map_le σ' σ h2' φ.symm.toLinearMap hlie' hs.symm eh.symm hhb' (φ x) (φ y)
  simpa using h

end Transfer

def IsModelCode (c : Code) : Prop := ∃ D : CarnotData, 2 ≤ D.strat.step ∧ code D.strat = c

def ModelIndex : Type := {c : Code // IsModelCode c}

def ModelIndex.data (μ : ModelIndex) : CarnotData := Classical.choose μ.2

theorem ModelIndex.two_le_step (μ : ModelIndex) : 2 ≤ μ.data.strat.step :=
  (Classical.choose_spec μ.2).1

theorem ModelIndex.code_data (μ : ModelIndex) : code μ.data.strat = μ.1 :=
  (Classical.choose_spec μ.2).2

theorem exists_isometry_model {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
    (σ : Stratification 𝔤) (h2 : 2 ≤ σ.step) :
    ∃ (μ : ModelIndex) (ψ : 𝔤 → μ.data.carrier), ∀ x y,
      carnotCaratheodoryDist μ.data.strat (ψ x) (ψ y) = carnotCaratheodoryDist σ x y := by
  let μ : ModelIndex := ⟨code σ, ⟨{ carrier := 𝔤, strat := σ }, h2, rfl⟩⟩
  obtain ⟨φ, hφ⟩ := exists_dist_eq_of_code_eq σ μ.data.strat h2 μ.code_data.symm
  exact ⟨μ, φ, hφ⟩

end

end B0206.Embedding
