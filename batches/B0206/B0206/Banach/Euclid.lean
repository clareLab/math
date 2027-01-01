module

public import B0206.Banach.Permanence
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.QuadraticForm.Real

@[expose] public section

namespace B0206.Banach

open Finset Matrix

noncomputable section

theorem sum_eq_sum_of_injective {ι κ M : Type*} [Fintype ι] [Fintype κ] [AddCommMonoid M]
    [DecidableEq κ] {g : ι → κ} (hg : Function.Injective g) (h : κ → M)
    (h0 : ∀ k, (∀ i, g i ≠ k) → h k = 0) : ∑ k, h k = ∑ i, h (g i) := by
  rw [← Finset.sum_image (fun a _ b _ hab => hg hab)]
  refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => h0 k fun i hi => hk ?_).symm
  rw [← hi]
  exact Finset.mem_image_of_mem g (Finset.mem_univ i)

theorem extend_eq_of_not_mem {ι κ M : Type*} {g : ι → κ} (f : ι → M) (e : κ → M) {k : κ}
    (hk : ∀ i, g i ≠ k) : Function.extend g f e k = e k :=
  Function.extend_apply' f e k fun ⟨i, hi⟩ => hk i hi

theorem isCompact_convexHull_of_isCompact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  classical
  let m := Module.finrank ℝ E + 1
  let Φ : (Fin m → ℝ) × (Fin m → E) → E := fun p => ∑ i, p.1 i • p.2 i
  have hΦ : Continuous Φ := continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)
  let Δ : Set (Fin m → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
  have hΔc : IsClosed Δ := by
    have e : Δ = (⋂ i, {w : Fin m → ℝ | 0 ≤ w i}) ∩ {w | ∑ i, w i = 1} := by
      ext w
      simp [Δ]
    rw [e]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  have hΔb : Bornology.IsBounded Δ := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun w hw => ?_⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_of_nonneg (hw.1 i), ← hw.2]
    exact Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
  have hD : IsCompact (Δ ×ˢ Set.univ.pi fun _ : Fin m => s) :=
    (Metric.isCompact_of_isClosed_isBounded hΔc hΔb).prod (isCompact_univ_pi fun _ => hs)
  suffices h : convexHull ℝ s = Φ '' (Δ ×ˢ Set.univ.pi fun _ => s) by
    rw [h]
    exact hD.image hΦ
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨ι, _, z, w, hz, hai, hw, hw1, hx⟩ := eq_pos_convex_span_of_mem_convexHull hx
    have hcard : Fintype.card ι ≤ m :=
      hai.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    let g : ι ↪ Fin m := (Fintype.equivFin ι).toEmbedding.trans (Fin.castLEEmb hcard)
    have hne : Nonempty ι := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      simp at hw1
    obtain ⟨j₀⟩ := hne
    refine ⟨(Function.extend g w 0, Function.extend g z fun _ => z j₀), ⟨⟨fun k => ?_, ?_⟩,
      fun k _ => ?_⟩, ?_⟩
    · show 0 ≤ Function.extend g w 0 k
      by_cases hk : ∃ j, g j = k
      · obtain ⟨j, rfl⟩ := hk
        rw [g.injective.extend_apply]
        exact (hw j).le
      · rw [extend_eq_of_not_mem w 0 fun i hi => hk ⟨i, hi⟩]
        exact le_rfl
    · rw [sum_eq_sum_of_injective g.injective _ fun k hk => extend_eq_of_not_mem w 0 hk]
      simp only [g.injective.extend_apply]
      exact hw1
    · show Function.extend g z (fun _ => z j₀) k ∈ s
      by_cases hk : ∃ j, g j = k
      · obtain ⟨j, rfl⟩ := hk
        rw [g.injective.extend_apply]
        exact hz (Set.mem_range_self j)
      · rw [extend_eq_of_not_mem z _ fun i hi => hk ⟨i, hi⟩]
        exact hz (Set.mem_range_self j₀)
    · show ∑ k, Function.extend g w 0 k • Function.extend g z (fun _ => z j₀) k = x
      rw [sum_eq_sum_of_injective g.injective _ fun k hk => by
        rw [extend_eq_of_not_mem w 0 hk, Pi.zero_apply, zero_smul]]
      simp only [g.injective.extend_apply]
      exact hx
  · rintro _ ⟨⟨w, z⟩, ⟨⟨hw0, hw1⟩, hz⟩, rfl⟩
    exact (convex_convexHull ℝ s).sum_mem (fun i _ => hw0 i) hw1
      fun i _ => subset_convexHull ℝ s (hz i (Set.mem_univ i))

section Model

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

def tensorProd (x y : F) : Fin (Module.finrank ℝ F) × Fin (Module.finrank ℝ F) → ℝ :=
  fun p => (Module.finBasis ℝ F).repr x p.1 * (Module.finBasis ℝ F).repr y p.2

def tensorSquare (x : F) : Fin (Module.finrank ℝ F) × Fin (Module.finrank ℝ F) → ℝ :=
  tensorProd x x

theorem tensorProd_add_left (x x' y : F) :
    tensorProd (x + x') y = tensorProd x y + tensorProd x' y := by
  funext p
  simp only [tensorProd, map_add, Finsupp.add_apply, Pi.add_apply]
  ring

theorem tensorProd_add_right (x y y' : F) :
    tensorProd x (y + y') = tensorProd x y + tensorProd x y' := by
  funext p
  simp only [tensorProd, map_add, Finsupp.add_apply, Pi.add_apply]
  ring

theorem tensorProd_smul_left (c : ℝ) (x y : F) : tensorProd (c • x) y = c • tensorProd x y := by
  funext p
  simp only [tensorProd, map_smul, Finsupp.smul_apply, smul_eq_mul, Pi.smul_apply]
  ring

theorem tensorProd_smul_right (c : ℝ) (x y : F) : tensorProd x (c • y) = c • tensorProd x y := by
  funext p
  simp only [tensorProd, map_smul, Finsupp.smul_apply, smul_eq_mul, Pi.smul_apply]
  ring

theorem tensorSquare_smul (c : ℝ) (x : F) : tensorSquare (c • x) = c ^ 2 • tensorSquare x := by
  rw [tensorSquare, tensorSquare, tensorProd_smul_left, tensorProd_smul_right, smul_smul, sq]

theorem tensorSquare_zero : tensorSquare (0 : F) = 0 := by
  simpa using tensorSquare_smul (0 : ℝ) (0 : F)

theorem continuous_tensorSquare : Continuous (tensorSquare : F → _) := by
  have hc : ∀ a, Continuous fun x : F => (Module.finBasis ℝ F).repr x a := fun a =>
    ((Module.finBasis ℝ F).coord a).continuous_of_finiteDimensional
  exact continuous_pi fun p => (hc p.1).mul (hc p.2)

theorem dual_sq_eq (φ : Module.Dual ℝ F) (x : F) :
    φ x ^ 2 = ∑ p, tensorSquare x p *
      (φ (Module.finBasis ℝ F p.1) * φ (Module.finBasis ℝ F p.2)) := by
  have hx : φ x = ∑ a, (Module.finBasis ℝ F).repr x a * φ (Module.finBasis ℝ F a) := by
    conv_lhs => rw [← (Module.finBasis ℝ F).sum_repr x]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
  rw [hx, sq, Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  simp only [tensorSquare, tensorProd]
  ring

theorem sum_dual_sq_eq {ι κ : Type*} {s : Finset ι} {t : Finset κ} {x : ι → F} {y : κ → F}
    (h : ∑ i ∈ s, tensorSquare (x i) = ∑ k ∈ t, tensorSquare (y k)) (φ : Module.Dual ℝ F) :
    ∑ i ∈ s, φ (x i) ^ 2 = ∑ k ∈ t, φ (y k) ^ 2 := by
  simp only [dual_sq_eq φ]
  rw [Finset.sum_comm, Finset.sum_comm (s := t)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  congr 1
  have := congrFun h p
  simpa only [Finset.sum_apply] using this

def evalFamily {N : ℕ} (x : Fin N → F) : Module.Dual ℝ F →ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
  (EuclideanSpace.equiv (Fin N) ℝ).symm.toLinearEquiv.toLinearMap ∘ₗ
    LinearMap.pi fun i => LinearMap.applyₗ (x i)

omit [FiniteDimensional ℝ F] in
theorem evalFamily_apply {N : ℕ} (x : Fin N → F) (φ : Module.Dual ℝ F) (i : Fin N) :
    evalFamily x φ i = φ (x i) := rfl

omit [FiniteDimensional ℝ F] in
theorem norm_evalFamily_sq {N : ℕ} (x : Fin N → F) (φ : Module.Dual ℝ F) :
    ‖evalFamily x φ‖ ^ 2 = ∑ i, φ (x i) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

omit [FiniteDimensional ℝ F] in
theorem exists_orthogonal_of_sum_sq_eq {N : ℕ} (x y : Fin N → F)
    (h : ∀ φ : Module.Dual ℝ F, ∑ i, φ (x i) ^ 2 = ∑ i, φ (y i) ^ 2) :
    ∃ U ∈ Matrix.orthogonalGroup (Fin N) ℝ, ∀ i, y i = ∑ j, U i j • x j := by
  classical
  let A := evalFamily x
  let B := evalFamily y
  have hnorm : ∀ φ, ‖B φ‖ = ‖A φ‖ := fun φ => by
    have h1 : ‖B φ‖ ^ 2 = ‖A φ‖ ^ 2 := by
      rw [norm_evalFamily_sq, norm_evalFamily_sq]
      exact (h φ).symm
    rw [← Real.sqrt_sq (norm_nonneg (B φ)), h1, Real.sqrt_sq (norm_nonneg _)]
  have hker : LinearMap.ker A ≤ LinearMap.ker B := fun φ hφ => by
    rw [LinearMap.mem_ker] at hφ ⊢
    rw [← norm_eq_zero, hnorm, hφ, norm_zero]
  let C : LinearMap.range A →ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
    ((LinearMap.ker A).liftQ B hker).comp A.quotKerEquivRange.symm.toLinearMap
  have hC : ∀ φ, C ⟨A φ, LinearMap.mem_range_self A φ⟩ = B φ := fun φ => by
    simp only [C, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply]
  let Ci : LinearMap.range A →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) :=
    ⟨C, by
      rintro ⟨_, φ, rfl⟩
      rw [hC, hnorm]
      rfl⟩
  let L := Ci.extend
  have hL : ∀ φ, L (A φ) = B φ := fun φ => by
    calc L (A φ) = L ((⟨A φ, LinearMap.mem_range_self A φ⟩ : LinearMap.range A) : _) := rfl
      _ = Ci ⟨A φ, LinearMap.mem_range_self A φ⟩ := LinearIsometry.extend_apply _ _
      _ = B φ := hC φ
  let U : Matrix (Fin N) (Fin N) ℝ := fun i j => L (EuclideanSpace.single j 1) i
  have hv : ∀ v : EuclideanSpace ℝ (Fin N), v = ∑ j, v j • EuclideanSpace.single j (1 : ℝ) := by
    intro v
    ext i
    simp [Pi.single_apply]
  have hLv : ∀ (v : EuclideanSpace ℝ (Fin N)) i, L v i = ∑ j, U i j * v j := by
    intro v i
    conv_lhs => rw [hv v]
    rw [map_sum]
    simp only [map_smul]
    simp [U, mul_comm]
  refine ⟨U, (Matrix.mem_orthogonalGroup_iff' _ _).2 ?_, fun i => ?_⟩
  · ext j k
    have hinner := L.inner_map_map (EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single k (1 : ℝ))
    rw [EuclideanSpace.inner_single_left] at hinner
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, map_one, one_mul,
      PiLp.single_apply] at hinner
    rw [Matrix.mul_apply, Matrix.one_apply, ← hinner]
    refine Finset.sum_congr rfl fun i _ => ?_
    show L (EuclideanSpace.single j 1) i * L (EuclideanSpace.single k 1) i = _
    ring
  · refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℝ _).1 fun φ => ?_)
    rw [map_sub, sub_eq_zero]
    have h1 : B φ i = L (A φ) i := by rw [hL]
    rw [evalFamily_apply] at h1
    rw [h1, hLv, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, evalFamily_apply]

theorem sum_norm_sq_le_of_eq {N : ℕ} {D : ℝ} (h : OrthoBound F N D)
    (x y : Fin N → F) (hxy : ∑ i, tensorSquare (x i) = ∑ i, tensorSquare (y i)) :
    ∑ i, ‖y i‖ ^ 2 ≤ D ^ 2 * ∑ i, ‖x i‖ ^ 2 := by
  obtain ⟨U, hU, hy⟩ := exists_orthogonal_of_sum_sq_eq x y (sum_dual_sq_eq hxy)
  have h1 : (∑ i, ‖∑ j, U i j • x j‖ ^ 2) ^ (1 / 2 : ℝ) ≤ D * (∑ j, ‖x j‖ ^ 2) ^ (1 / 2 : ℝ) :=
    h U hU x
  simp only [← hy] at h1
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h1
  have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  rwa [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)] at h2

omit [FiniteDimensional ℝ F] in
theorem finrank_fun_prod :
    Module.finrank ℝ (Fin (Module.finrank ℝ F) × Fin (Module.finrank ℝ F) → ℝ) =
      Module.finrank ℝ F * Module.finrank ℝ F := by
  simp

theorem exists_family_of_finset (hd : 1 ≤ Module.finrank ℝ F) {ι : Type*} (s : Finset ι)
    (x : ι → F) :
    ∃ x' : Fin (Module.finrank ℝ F * Module.finrank ℝ F + 1) → F,
      ∑ k, tensorSquare (x' k) = ∑ i ∈ s, tensorSquare (x i) ∧
        ∑ k, ‖x' k‖ ^ 2 = ∑ i ∈ s, ‖x i‖ ^ 2 := by
  classical
  have ht0 : 0 ≤ ∑ i ∈ s, ‖x i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rcases ht0.eq_or_lt with ht | ht
  · have hx0 : ∀ i ∈ s, x i = 0 := fun i hi => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg ‖x i‖).1 ht.symm i hi
      simpa using this
    refine ⟨0, ?_, ?_⟩
    · have hs0 : ∑ i ∈ s, tensorSquare (x i) = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hx0 i hi, tensorSquare_zero]
      rw [hs0]
      simp [tensorSquare_zero]
    · rw [← ht]
      simp
  set t := ∑ i ∈ s, ‖x i‖ ^ 2 with htdef
  have : Nontrivial F := Module.finrank_pos_iff.1 hd
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  let e₀ : F := ‖v‖⁻¹ • v
  have he₀ : ‖e₀‖ = 1 := by
    simp only [e₀, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)
  let S : Set (Fin (Module.finrank ℝ F) × Fin (Module.finrank ℝ F) → ℝ) :=
    {T | ∃ e : F, ‖e‖ = 1 ∧ tensorSquare e = T}
  let u : ι → F := fun i => if x i = 0 then e₀ else ‖x i‖⁻¹ • x i
  have hu : ∀ i, ‖u i‖ = 1 := fun i => by
    by_cases hx : x i = 0
    · simp only [u, hx, ite_true]
      exact he₀
    · simp only [u, hx, ite_false, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)
  have hkey : t⁻¹ • ∑ i ∈ s, tensorSquare (x i) =
      ∑ i ∈ s, (‖x i‖ ^ 2 / t) • tensorSquare (u i) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hx : x i = 0
    · simp [hx, tensorSquare_zero]
    · simp only [u, hx, ite_false, tensorSquare_smul, smul_smul]
      congr 1
      have hxn : ‖x i‖ ≠ 0 := norm_ne_zero_iff.2 hx
      field_simp
  have hmem : t⁻¹ • ∑ i ∈ s, tensorSquare (x i) ∈ convexHull ℝ S := by
    rw [hkey]
    refine (convex_convexHull ℝ S).sum_mem (fun i _ => by positivity) ?_
      fun i _ => subset_convexHull ℝ S ⟨u i, hu i, rfl⟩
    rw [← Finset.sum_div, div_self ht.ne']
  obtain ⟨ι', _, z, w, hz, hai, hw, hw1, hzw⟩ := eq_pos_convex_span_of_mem_convexHull hmem
  choose e he1 hez using fun j => hz (Set.mem_range_self j)
  have hcard : Fintype.card ι' ≤ Module.finrank ℝ F * Module.finrank ℝ F + 1 := by
    have := hai.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    rwa [finrank_fun_prod] at this
  let g : ι' ↪ Fin (Module.finrank ℝ F * Module.finrank ℝ F + 1) :=
    (Fintype.equivFin ι').toEmbedding.trans (Fin.castLEEmb hcard)
  let x'' : ι' → F := fun j => Real.sqrt (t * w j) • e j
  have htw : ∀ j, 0 ≤ t * w j := fun j => mul_nonneg ht.le (hw j).le
  refine ⟨Function.extend g x'' 0, ?_, ?_⟩
  · rw [sum_eq_sum_of_injective g.injective _ fun k hk => by
      rw [extend_eq_of_not_mem x'' 0 hk, Pi.zero_apply, tensorSquare_zero]]
    simp only [g.injective.extend_apply]
    calc ∑ j, tensorSquare (x'' j) = ∑ j, t • (w j • z j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [x'', tensorSquare_smul, Real.sq_sqrt (htw j), hez, smul_smul]
      _ = t • (t⁻¹ • ∑ i ∈ s, tensorSquare (x i)) := by rw [← Finset.smul_sum, hzw]
      _ = ∑ i ∈ s, tensorSquare (x i) := by rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  · rw [sum_eq_sum_of_injective g.injective _ fun k hk => by
      rw [extend_eq_of_not_mem x'' 0 hk, Pi.zero_apply, norm_zero,
        zero_pow two_ne_zero]]
    simp only [g.injective.extend_apply]
    calc ∑ j, ‖x'' j‖ ^ 2 = ∑ j, t * w j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [x'', norm_smul, he1, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            Real.sq_sqrt (htw j)]
      _ = t := by rw [← Finset.mul_sum, hw1, mul_one]

theorem sum_norm_sq_le_of_tensor_eq (hd : 1 ≤ Module.finrank ℝ F) {D : ℝ}
    (h : OrthoBound F (Module.finrank ℝ F * Module.finrank ℝ F + 1) D) {ι κ : Type*}
    (s : Finset ι) (t : Finset κ) (x : ι → F) (y : κ → F)
    (hxy : ∑ i ∈ s, tensorSquare (x i) = ∑ k ∈ t, tensorSquare (y k)) :
    ∑ i ∈ s, ‖x i‖ ^ 2 ≤ D ^ 2 * ∑ k ∈ t, ‖y k‖ ^ 2 := by
  obtain ⟨x', hx1, hx2⟩ := exists_family_of_finset hd s x
  obtain ⟨y', hy1, hy2⟩ := exists_family_of_finset hd t y
  rw [← hx2, ← hy2]
  exact sum_norm_sq_le_of_eq h y' x' (by rw [hx1, hy1, hxy])

omit [FiniteDimensional ℝ F] in
theorem one_le_of_orthoBound [Nontrivial F] {N : ℕ} (hN : 1 ≤ N) {D : ℝ}
    (h : OrthoBound F N D) : 1 ≤ D := by
  classical
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  let x : Fin N → F := fun i => if i = ⟨0, hN⟩ then v else 0
  have h1 : (∑ i, ‖∑ j, (1 : Matrix (Fin N) (Fin N) ℝ) i j • x j‖ ^ 2) ^ (1 / 2 : ℝ) ≤
      D * (∑ j, ‖x j‖ ^ 2) ^ (1 / 2 : ℝ) := h 1 (one_mem _) x
  simp only [sum_one_smul] at h1
  have hX : 0 < (∑ i, ‖x i‖ ^ 2) ^ (1 / 2 : ℝ) := by
    apply Real.rpow_pos_of_pos
    refine Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨⟨0, hN⟩, Finset.mem_univ _, ?_⟩
    simp [x, hv]
  nlinarith

end Model

end

end B0206.Banach
