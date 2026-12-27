module

public import B0066.Pairing
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section

namespace B0066

open Finset Function

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

theorem exists_projection_onto (U : Submodule K V) :
    ∃ π : V →ₗ[K] V, (∀ v, π v ∈ U) ∧ ∀ u ∈ U, π u = u := by
  obtain ⟨g, hg⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  refine ⟨U.subtype ∘ₗ g, fun v => (g v).2, fun u hu => ?_⟩
  have h1 : g u = ⟨u, hu⟩ := by simpa using LinearMap.congr_fun hg ⟨u, hu⟩
  simp [h1]

theorem exists_symmetric_flattening (U : Submodule K V) {ι : Type} [Fintype ι]
    (F G : ι → LinearMap.BilinForm K V)
    (hS1 : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, ∀ w ∈ U,
      ∑ i, F i y x * G i z w = ∑ i, F i x y * G i z w)
    (hS2 : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, ∀ w ∈ U,
      ∑ i, F i z w * G i x y = ∑ i, F i x y * G i z w) :
    ∃ (t : ℕ) (B : Fin t → LinearMap.BilinForm K V) (c : Matrix (Fin t) (Fin t) K),
      (∀ i x y, B i x y = B i y x) ∧ c.IsSymm ∧ IsUnit c.det ∧
      (∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, ∀ w ∈ U,
        ∑ i, F i x y * G i z w = ∑ i, ∑ j, c i j * (B i x y * B j z w)) ∧
      ∀ (ι' : Type) [Fintype ι'] (F' G' : ι' → LinearMap.BilinForm K V),
        (∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, ∀ w ∈ U,
          ∑ i, F i x y * G i z w = ∑ i, F' i x y * G' i z w) → t ≤ Fintype.card ι' := by
  classical
  obtain ⟨π, hπU, hπid⟩ := exists_projection_onto U
  let D : V → V → V → V → K := fun x y z w => ∑ i, F i x y * G i z w
  have hS2' : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, ∀ w ∈ U, D z w x y = D x y z w := hS2
  have hS3 : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, ∀ w ∈ U, D x y w z = D x y z w := by
    intro x hx y hy z hz w hw
    calc D x y w z = D w z x y := (hS2 x hx y hy w hw z hz).symm
      _ = D z w x y := hS1 z hz w hw x hx y hy
      _ = D x y z w := hS2 x hx y hy z hz w hw
  let ev : V → V → V × V → K := fun x y q => D x y (π q.1) (π q.2)
  let gπ : ι → V × V → K := fun i q => G i (π q.1) (π q.2)
  have hev : ∀ x y, ev x y = ∑ i, F i x y • gπ i := by
    intro x y
    funext q
    simp [ev, gπ, D, Finset.sum_apply]
  let S : Set (V × V → K) := {f | ∃ x ∈ U, ∃ y ∈ U, ev x y = f}
  obtain ⟨b, hbS, hspan, hli⟩ := exists_linearIndependent K S
  have hSspan : ∀ f ∈ S, f ∈ Submodule.span K (Set.range gπ) := by
    rintro f ⟨x, -, y, -, rfl⟩
    rw [hev]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hfin : Finite b := LinearIndependent.finite_of_le_span_finite _ hli (Set.range gπ) (by
    rintro _ ⟨f, rfl⟩
    exact hSspan f (hbS f.2))
  obtain ⟨bs, rfl⟩ := (Set.toFinite b).exists_finset_coe
  let eb : Fin bs.card ≃ bs := bs.equivFin.symm
  let R : Fin bs.card → V × V → K := fun j => (eb j : V × V → K)
  have hR : LinearIndependent K R := hli.comp eb eb.injective
  have huv : ∀ j, ∃ u ∈ U, ∃ v ∈ U, ev u v = R j := fun j => hbS (eb j).2
  choose u hu v hv huv using huv
  let B : Fin bs.card → LinearMap.BilinForm K V := fun j =>
    ∑ i, F i (u j) (v j) • (G i).compl₁₂ π π
  have hBr : ∀ j z w, B j z w = D (u j) (v j) (π z) (π w) := by
    intro j z w
    simp [B, D, LinearMap.sum_apply]
  have hBR : ∀ j z w, B j z w = R j (z, w) := fun j z w => by
    rw [hBr, ← huv j]
  have hrange : Set.range R = ↑bs := by
    ext f
    constructor
    · rintro ⟨j, rfl⟩
      exact (eb j).2
    · intro hf
      exact ⟨eb.symm ⟨f, hf⟩, by simp [R]⟩
  have hlam : ∀ x (_ : x ∈ U) y (_ : y ∈ U), ∃ a : Fin bs.card → K,
      ∑ j, a j • R j = ev x y := by
    intro x hx y hy
    have hmem : ev x y ∈ Submodule.span K (Set.range R) := by
      rw [hrange, hspan]
      exact Submodule.subset_span ⟨x, hx, y, hy, rfl⟩
    exact (Submodule.mem_span_range_iff_exists_fun K).1 hmem
  choose a ha using hlam
  have hD : ∀ x (hx : x ∈ U) y (hy : y ∈ U) z w,
      D x y (π z) (π w) = ∑ j, a x hx y hy j * B j z w := by
    intro x hx y hy z w
    have := congrFun (ha x hx y hy) (z, w)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [show D x y (π z) (π w) = ev x y (z, w) from rfl, ← this]
    exact sum_congr rfl fun j _ => by rw [hBR]
  have hDU : ∀ x (hx : x ∈ U) y (hy : y ∈ U) z (_ : z ∈ U) w (_ : w ∈ U),
      D x y z w = ∑ j, a x hx y hy j * B j z w := by
    intro x hx y hy z hz w hw
    rw [← hD, hπid z hz, hπid w hw]
  let N : Matrix (Fin (bs.card)) (Fin (bs.card)) K := fun j l => B j (u l) (v l)
  have hN : ∀ j l, N j l = D (u j) (v j) (u l) (v l) := by
    intro j l
    simp only [N, hBr, hπid _ (hu l), hπid _ (hv l)]
  have hNsymm : N.transpose = N := by
    ext j l
    rw [Matrix.transpose_apply, hN, hN]
    exact hS2 _ (hu j) _ (hv j) _ (hu l) _ (hv l)
  have hdet : IsUnit N.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨e, he, hNe⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    apply he
    have hcol : ∀ l, ∑ j, e j * N l j = 0 := by
      intro l
      have := congrFun hNe l
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at this
      refine (sum_congr rfl fun j _ => ?_).trans this
      exact congrArg (e j * ·) (congrFun (congrFun hNsymm j) l)
    have hsum : ∑ j, e j • R j = 0 := by
      funext q
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      calc ∑ j, e j * R j q
          = ∑ j, e j * ∑ l, a (π q.1) (hπU q.1) (π q.2) (hπU q.2) l * N l j := by
            refine sum_congr rfl fun j _ => ?_
            rw [show R j q = B j q.1 q.2 from (hBR j q.1 q.2).symm, hBr,
              hS2' _ (hπU q.1) _ (hπU q.2) _ (hu j) _ (hv j)]
            congr 1
            exact hDU _ _ _ _ _ (hu j) _ (hv j)
        _ = ∑ l, a (π q.1) (hπU q.1) (π q.2) (hπU q.2) l * ∑ j, e j * N l j := by
            simp only [mul_sum]
            rw [sum_comm]
            exact sum_congr rfl fun l _ => sum_congr rfl fun j _ => by ring
        _ = 0 := sum_eq_zero fun l _ => by rw [hcol l, mul_zero]
    funext j
    exact Fintype.linearIndependent_iff.1 hR e hsum j
  refine ⟨bs.card, B, N⁻¹, fun j z w => ?_, ?_,
    Matrix.isUnit_nonsing_inv_det (A := N) hdet, fun x hx y hy z hz w hw => ?_,
    fun ι' _ F' G' hFG => ?_⟩
  · rw [hBr, hBr]
    exact (hS3 _ (hu j) _ (hv j) _ (hπU z) _ (hπU w)).symm
  · rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hNsymm]
  · let bv : Fin (bs.card) → K := fun i => B i x y
    have hbv : bv = Matrix.vecMul (a x hx y hy) N := by
      funext i
      simp only [bv, Matrix.vecMul, dotProduct]
      rw [hBr, hπid x hx, hπid y hy, hS2' _ hx _ hy _ (hu i) _ (hv i)]
      exact hDU _ _ _ _ _ (hu i) _ (hv i)
    have ha' : a x hx y hy = Matrix.vecMul bv N⁻¹ := by
      rw [hbv, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv (A := N) hdet, Matrix.vecMul_one]
    show D x y z w = _
    rw [hDU x hx y hy z hz w hw, ha']
    simp only [Matrix.vecMul, dotProduct, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [bv]; ring
  · let gπ' : ι' → V × V → K := fun i q => G' i (π q.1) (π q.2)
    have hle : Set.range R ≤ Submodule.span K (Set.range gπ') := by
      rintro _ ⟨j, rfl⟩
      have hRj : R j = ∑ i, F' i (u j) (v j) • gπ' i := by
        funext q
        rw [← huv j]
        simp only [ev, D, gπ', Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact hFG _ (hu j) _ (hv j) _ (hπU q.1) _ (hπU q.2)
      rw [hRj]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have h1 := linearIndependent_le_span_aux' R hR (Set.range gπ') hle
    have h2 := Fintype.card_range_le gπ'
    simp only [Fintype.card_fin] at h1
    omega

end B0066
