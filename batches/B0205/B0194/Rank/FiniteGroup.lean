module

public import B0194.Lemmas
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public noncomputable section

namespace B0194

open scoped InnerProductSpace ComplexConjugate

universe u

section FiniteIndex

variable {α : Type*}

theorem memℓp_of_finite [Finite α] (f : α → ℂ) : Memℓp f 2 :=
  (memℓp_zero (Set.toFinite _)).of_exponent_ge zero_le

def l2Equiv [Finite α] : L2 α ≃ₗ[ℂ] (α → ℂ) where
  toFun v := ⇑v
  invFun f := ⟨f, memℓp_of_finite f⟩
  map_add' v w := lp.coeFn_add v w
  map_smul' c v := lp.coeFn_smul c v
  left_inv _ := rfl
  right_inv _ := rfl

instance [Finite α] : FiniteDimensional ℂ (L2 α) :=
  LinearEquiv.finiteDimensional l2Equiv.symm

theorem norm_sq_eq_sum [Fintype α] (v : L2 α) : ‖v‖ ^ 2 = ∑ p, ‖(v : α → ℂ) p‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), lp.inner_eq_tsum, tsum_fintype, map_sum]
  exact Finset.sum_congr rfl fun p _ => inner_self_eq_norm_sq (𝕜 := ℂ) _

theorem sum_norm_sq_starProjection [Fintype α] {inst : DecidableEq α} (K : Submodule ℂ (L2 α))
    [K.HasOrthogonalProjection] :
    ∑ p, ‖K.starProjection (lp.single 2 p (1 : ℂ))‖ ^ 2 = Module.finrank ℂ K := by
  set b := stdOrthonormalBasis ℂ K
  have h1 : ∀ p, ‖K.starProjection (lp.single 2 p (1 : ℂ))‖ ^ 2 =
      ∑ j, ‖((b j : K) : L2 α) p‖ ^ 2 := by
    intro p
    have hmem := K.starProjection_apply_mem (lp.single 2 p (1 : ℂ))
    have h := b.sum_sq_norm_inner_right (⟨_, hmem⟩ : K)
    have hn : ‖(⟨_, hmem⟩ : K)‖ = ‖K.starProjection (lp.single 2 p (1 : ℂ))‖ := rfl
    rw [hn] at h
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : K.starProjection ((b j : K) : L2 α) = ((b j : K) : L2 α) :=
      Submodule.starProjection_eq_self_iff.mpr (b j).2
    have e1 : ⟪b j, (⟨_, hmem⟩ : K)⟫_ℂ =
        ⟪((b j : K) : L2 α), K.starProjection (lp.single 2 p (1 : ℂ))⟫_ℂ := rfl
    rw [e1, ← K.inner_starProjection_left_eq_right, hj, lp.inner_single_right,
      RCLike.inner_apply, one_mul, RCLike.norm_conj]
  rw [Finset.sum_congr rfl fun p _ => h1 p, Finset.sum_comm]
  have h2 : ∀ j, ∑ p, ‖((b j : K) : L2 α) p‖ ^ 2 = 1 := by
    intro j
    rw [← norm_sq_eq_sum, Submodule.norm_coe, b.orthonormal.1 j, one_pow]
  simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

end FiniteIndex

section Translation

variable {ι G : Type*} [Group G] [Fintype ι] [Fintype G]

def translate (h : G) : L2 (ι × G) →ₗ[ℂ] L2 (ι × G) :=
  l2Equiv.symm.toLinearMap ∘ₗ LinearMap.funLeft ℂ ℂ (fun p : ι × G => (p.1, p.2 * h)) ∘ₗ
    l2Equiv.toLinearMap

theorem translate_apply (h : G) (v : L2 (ι × G)) (p : ι × G) :
    (translate h v : ι × G → ℂ) p = (v : ι × G → ℂ) (p.1, p.2 * h) :=
  rfl

theorem translate_translate_inv (h : G) (v : L2 (ι × G)) :
    translate h (translate h⁻¹ v) = v :=
  lp.ext (funext fun p => by simp [translate_apply])

theorem inner_translate (h : G) (v w : L2 (ι × G)) :
    ⟪translate h v, translate h w⟫_ℂ = ⟪v, w⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, tsum_fintype, tsum_fintype]
  exact Fintype.sum_equiv ((Equiv.refl ι).prodCongr (Equiv.mulRight h)) _ _ fun p => rfl

theorem norm_translate (h : G) (v : L2 (ι × G)) : ‖translate h v‖ = ‖v‖ := by
  have h1 := inner_self_eq_norm_sq (𝕜 := ℂ) (translate h v)
  rw [inner_translate, inner_self_eq_norm_sq (𝕜 := ℂ)] at h1
  have h2 := norm_nonneg (translate h v)
  have h3 := norm_nonneg v
  nlinarith [sq_nonneg (‖translate h v‖ - ‖v‖), sq_nonneg (‖translate h v‖ + ‖v‖)]

theorem translate_single {inst : DecidableEq (ι × G)} (i : ι) (h : G) :
    translate h (lp.single 2 (i, (1 : G)) (1 : ℂ)) = lp.single 2 (i, h⁻¹) (1 : ℂ) := by
  refine lp.ext (funext fun p => ?_)
  obtain ⟨j, g⟩ := p
  simp only [translate_apply, lp.single_apply, Pi.single_apply]
  have hc : (j, g * h) = (i, (1 : G)) ↔ (j, g) = (i, h⁻¹) := by
    simp only [Prod.mk.injEq, mul_eq_one_iff_eq_inv]
  by_cases hji : (j, g) = (i, h⁻¹)
  · rw [ite_eq_left (hc.2 hji), ite_eq_left hji]
  · rw [ite_eq_right (mt hc.1 hji), ite_eq_right hji]

theorem starProjection_translate (K : Submodule ℂ (L2 (ι × G))) [K.HasOrthogonalProjection]
    (hK : ∀ (h : G) (v : L2 (ι × G)), v ∈ K → translate h v ∈ K) (h : G) (x : L2 (ι × G)) :
    K.starProjection (translate h x) = translate h (K.starProjection x) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact hK h _ (K.starProjection_apply_mem x)
  · intro w hw
    rw [← map_sub, ← translate_translate_inv h w, inner_translate]
    exact Submodule.starProjection_inner_eq_zero x _ (hK h⁻¹ w hw)

theorem norm_starProjection_single {inst : DecidableEq (ι × G)} (K : Submodule ℂ (L2 (ι × G)))
    [K.HasOrthogonalProjection]
    (hK : ∀ (h : G) (v : L2 (ι × G)), v ∈ K → translate h v ∈ K) (i : ι) (g : G) :
    ‖K.starProjection (lp.single 2 (i, g) (1 : ℂ))‖ =
      ‖K.starProjection (lp.single 2 (i, (1 : G)) (1 : ℂ))‖ := by
  have := translate_single (inst := inst) i g⁻¹
  rw [inv_inv] at this
  rw [← this, starProjection_translate K hK, norm_translate]

end Translation

section Regular

variable {ι κ G : Type*} [Group G] [Fintype ι] [Fintype κ] [Fintype G]

def regularMatrix (A : Matrix ι κ (MonoidAlgebra ℂ G)) : Matrix (ι × G) (κ × G) ℂ :=
  fun p q => (A p.1 q.1).coeff (p.2 * q.2⁻¹)

omit [Fintype ι] in
theorem convolve_eq_mulVec (A : Matrix ι κ (MonoidAlgebra ℂ G)) (x : κ × G → ℂ) :
    convolve A x = (regularMatrix A).mulVec x := by
  funext p
  simp only [convolve, Matrix.mulVec, dotProduct, regularMatrix, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
  exact Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulRight p.2)) _ _ fun s => by simp

theorem translate_mem_opRange (A : Matrix ι κ (MonoidAlgebra ℂ G)) (h : G)
    {v : L2 (ι × G)} (hv : v ∈ opRange A) : translate h v ∈ opRange A := by
  obtain ⟨x, hx⟩ := hv
  refine ⟨translate h x, funext fun p => ?_⟩
  rw [translate_apply, hx]
  simp only [convolve, translate_apply, mul_assoc]

theorem opRange_map_l2Equiv (A : Matrix ι κ (MonoidAlgebra ℂ G)) :
    (opRange A).map (l2Equiv : L2 (ι × G) ≃ₗ[ℂ] (ι × G → ℂ)).toLinearMap =
      LinearMap.range (regularMatrix A).mulVecLin := by
  ext f
  simp only [Submodule.mem_map, LinearMap.mem_range, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨v, ⟨x, hx⟩, rfl⟩
    refine ⟨l2Equiv x, ?_⟩
    rw [← convolve_eq_mulVec]
    exact hx.symm
  · rintro ⟨y, rfl⟩
    refine ⟨l2Equiv.symm ((regularMatrix A).mulVec y), ⟨l2Equiv.symm y, ?_⟩, rfl⟩
    exact (convolve_eq_mulVec A y).symm

theorem finrank_opRange (A : Matrix ι κ (MonoidAlgebra ℂ G)) :
    Module.finrank ℂ (opRange A) = (regularMatrix A).rank := by
  rw [← LinearEquiv.finrank_map_eq l2Equiv, Matrix.rank]
  exact congrArg (fun p : Submodule ℂ (ι × G → ℂ) => Module.finrank ℂ p) (opRange_map_l2Equiv A)

theorem card_mul_sum_norm_sq {inst : DecidableEq (ι × G)} (A : Matrix ι κ (MonoidAlgebra ℂ G)) :
    (Fintype.card G : ℝ) * ∑ i : ι,
      ‖(opRange A).topologicalClosure.starProjection (lp.single 2 (i, (1 : G)) (1 : ℂ))‖ ^ 2 =
        (regularMatrix A).rank := by
  have hcl : (opRange A).topologicalClosure = opRange A :=
    IsClosed.submodule_topologicalClosure_eq (Submodule.isClosed_of_finiteDimensional _)
  have hK : ∀ (h : G) (v : L2 (ι × G)), v ∈ (opRange A).topologicalClosure →
      translate h v ∈ (opRange A).topologicalClosure := by
    intro h v hv
    rw [hcl] at hv ⊢
    exact translate_mem_opRange A h hv
  have htr := sum_norm_sq_starProjection (inst := inst) (opRange A).topologicalClosure
  have hfin : Module.finrank ℂ (opRange A).topologicalClosure =
      Module.finrank ℂ (opRange A) := by rw [hcl]
  rw [hfin, finrank_opRange] at htr
  rw [← htr, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl fun g _ =>
    congrArg (· ^ 2) (norm_starProjection_single (inst := inst) _ hK i g)]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Regular

theorem rowRank_eq_rank {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℂ) :
    rowRank M = M.rank :=
  (Matrix.rank_eq_finrank_span_row M).symm

theorem vnRank_eq_regularRank {G : Type*} [Group G] [Fintype G] {m n : ℕ}
    (A : Mat (MonoidAlgebra ℂ G) m n) : vnRank A = regularRank A := by
  have hcard : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [vnRank, regularRank]
  change _ = (rowRank (regularMatrix A) : ℝ) / _
  rw [rowRank_eq_rank, eq_div_iff hcard, mul_comm]
  exact card_mul_sum_norm_sq A

theorem finite_group_ranks : Statements.FiniteGroupRanks.{u} :=
  fun _ _ _ _ _ A => vnRank_eq_regularRank A

end B0194
