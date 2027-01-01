module

public import B0194.Lemmas

@[expose] public noncomputable section

namespace B0194

open scoped InnerProductSpace ComplexConjugate

variable {G : Type*} [Group G]

omit [Group G] in
theorem finsupp_sum_mul (a : G →₀ ℂ) (φ : G → ℂ) :
    (a.sum fun h c => c * φ h) =
      Finsupp.liftAddHom (fun h => AddMonoidHom.mulRight (φ h)) a := by
  rw [Finsupp.liftAddHom_apply]
  rfl

variable (F : Subgroup G) [Fintype F]

def average (R : Type*) [DivisionRing R] : MonoidAlgebra R G :=
  ∑ f : F, MonoidAlgebra.single (f : G) (Fintype.card F : R)⁻¹

theorem average_coeff (R : Type*) [DivisionRing R] (g : G) [Decidable (g ∈ F)] :
    (average F R).coeff g = if g ∈ F then (Fintype.card F : R)⁻¹ else 0 := by
  classical
  rw [average, MonoidAlgebra.coeff_sum]
  simp only [MonoidAlgebra.coeff_single, Finsupp.finsetSum_apply, Finsupp.single_apply]
  split_ifs with hg
  · rw [Fintype.sum_eq_single ⟨g, hg⟩ fun x hx => by
      simp only [ite_eq_right_iff]
      exact fun h => absurd (Subtype.ext h) hx]
    simp
  · refine Finset.sum_eq_zero fun x _ => ?_
    simp only [ite_eq_right_iff]
    intro h
    exact absurd (h ▸ x.2) hg

theorem average_sum_mul (φ : G → ℂ) :
    ((average F ℂ).coeff.sum fun h c => c * φ h) =
      ∑ f : F, (Fintype.card F : ℂ)⁻¹ * φ f := by
  rw [finsupp_sum_mul, average, MonoidAlgebra.coeff_sum, map_sum]
  simp [MonoidAlgebra.coeff_single]

theorem toComplex_average (k : Subfield ℂ) : toComplex k (average F k) = average F ℂ := by
  classical
  ext g
  simp only [toComplex, MonoidAlgebra.coeff_map, Finsupp.mapRange_apply, average_coeff]
  split_ifs <;> simp

theorem sum_inv_mul (y : F) (ψ : G → ℂ) :
    ∑ f : F, ψ ((f : G)⁻¹ * y) = ∑ f : F, ψ f :=
  Fintype.sum_equiv ((Equiv.inv F).trans (Equiv.mulRight y)) _ _ fun f => by simp

theorem memℓp_averageVector :
    Memℓp (fun p : Fin 1 × G => (average F ℂ).coeff p.2) 2 := by
  refine (memℓp_zero ?_).of_exponent_ge zero_le
  refine (Set.finite_univ.prod (average F ℂ).coeff.support.finite_toSet).subset ?_
  intro p hp
  exact ⟨trivial, by simpa using hp⟩

def averageVector : L2 (Fin 1 × G) :=
  ⟨fun p => (average F ℂ).coeff p.2, memℓp_averageVector F⟩

theorem averageVector_apply (p : Fin 1 × G) :
    (averageVector F : Fin 1 × G → ℂ) p = (average F ℂ).coeff p.2 :=
  rfl

variable {F}

theorem convolve_single_one {inst : DecidableEq (Fin 1 × G)}
    (M : Matrix (Fin 1) (Fin 1) (MonoidAlgebra ℂ G)) (p : Fin 1 × G) :
    convolve M ⇑(lp.single 2 ((0 : Fin 1), (1 : G)) (1 : ℂ)) p = (M 0 0).coeff p.2 := by
  obtain ⟨i, y⟩ := p
  obtain rfl : i = 0 := Subsingleton.elim i 0
  simp only [convolve, Fin.sum_univ_one]
  rw [Finsupp.sum_eq_single y]
  · simp [lp.single_apply]
  · intro b _ hb
    have : b⁻¹ * y ≠ 1 := fun h => hb (inv_mul_eq_one.mp h)
    simp [lp.single_apply, this]
  · intro _
    simp

theorem averageVector_mem_opRange (M : Matrix (Fin 1) (Fin 1) (MonoidAlgebra ℂ G))
    (hM : M 0 0 = average F ℂ) : averageVector F ∈ opRange M := by
  classical
  exact ⟨lp.single 2 ((0 : Fin 1), (1 : G)) (1 : ℂ), funext fun p => by
    rw [convolve_single_one, hM]
    rfl⟩

theorem opRange_apply_average (M : Matrix (Fin 1) (Fin 1) (MonoidAlgebra ℂ G))
    (hM : M 0 0 = average F ℂ) {w : L2 (Fin 1 × G)} (hw : w ∈ opRange M) (y : G) :
    (w : Fin 1 × G → ℂ) (0, y) =
      ∑ f : F, (Fintype.card F : ℂ)⁻¹ * ⇑(Classical.choose hw) (0, (f : G)⁻¹ * y) := by
  rw [congrFun (Classical.choose_spec hw) (0, y)]
  simp only [convolve, Fin.sum_univ_one]
  rw [hM, average_sum_mul]

theorem inner_sub_averageVector {inst : DecidableEq (Fin 1 × G)}
    (M : Matrix (Fin 1) (Fin 1) (MonoidAlgebra ℂ G)) (hM : M 0 0 = average F ℂ)
    {w : L2 (Fin 1 × G)} (hw : w ∈ opRange M) :
    ⟪lp.single 2 ((0 : Fin 1), (1 : G)) (1 : ℂ) - averageVector F, w⟫_ℂ = 0 := by
  classical
  set x : Fin 1 × G → ℂ := ⇑(Classical.choose hw)
  set c : ℂ := (Fintype.card F : ℂ)⁻¹ with hc_def
  set S : ℂ := ∑ f : F, x (0, (f : G))
  have hcard : (Fintype.card F : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hc : c * (Fintype.card F : ℂ) = 1 := by
    rw [hc_def]
    exact inv_mul_cancel₀ hcard
  have hy : ∀ y : F, (w : Fin 1 × G → ℂ) (0, (y : G)) = c * S := by
    intro y
    rw [opRange_apply_average M hM hw, ← Finset.mul_sum]
    exact congrArg (c * ·) (sum_inv_mul F y fun g => x (0, g))
  have h1 : (w : Fin 1 × G → ℂ) (0, 1) = c * S := by
    simpa using hy 1
  have hsupp : Function.support (fun p : Fin 1 × G =>
      ⟪(averageVector F : Fin 1 × G → ℂ) p, (w : Fin 1 × G → ℂ) p⟫_ℂ) ⊆
        Set.range (fun y : F => ((0 : Fin 1), (y : G))) := by
    intro p hp
    obtain ⟨i, g⟩ := p
    obtain rfl : i = 0 := Subsingleton.elim i 0
    by_cases hg : g ∈ F
    · exact ⟨⟨g, hg⟩, rfl⟩
    · exfalso
      apply hp
      simp [averageVector_apply, average_coeff, hg]
  have hinj : Function.Injective (fun y : F => ((0 : Fin 1), (y : G))) :=
    fun a b h => Subtype.ext (Prod.ext_iff.1 h).2
  have hterm : ∀ y : F, ⟪(averageVector F : Fin 1 × G → ℂ) ((0 : Fin 1), (y : G)),
      (w : Fin 1 × G → ℂ) ((0 : Fin 1), (y : G))⟫_ℂ = c * S * c := by
    intro y
    rw [hy y, averageVector_apply, average_coeff, ite_eq_left y.2, RCLike.inner_apply, hc_def]
    simp
  have hvw : ⟪averageVector F, w⟫_ℂ = c * S * c * Fintype.card F := by
    rw [lp.inner_eq_tsum, ← hinj.tsum_eq hsupp, tsum_fintype]
    simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [inner_sub_left, lp.inner_single_left, hvw, h1, RCLike.inner_apply, map_one, mul_one]
  linear_combination (-(c * S)) * hc

theorem starProjection_averageVector {inst : DecidableEq (Fin 1 × G)}
    (M : Matrix (Fin 1) (Fin 1) (MonoidAlgebra ℂ G)) (hM : M 0 0 = average F ℂ) :
    (opRange M).topologicalClosure.starProjection
      (lp.single 2 ((0 : Fin 1), (1 : G)) (1 : ℂ)) = averageVector F := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact (opRange M).le_topologicalClosure (averageVector_mem_opRange M hM)
  · intro w hw
    have hle : (opRange M).topologicalClosure ≤ LinearMap.ker
        (innerSL ℂ (lp.single 2 ((0 : Fin 1), (1 : G)) (1 : ℂ) - averageVector F)).toLinearMap := by
      refine (opRange M).topologicalClosure_minimal ?_ (ContinuousLinearMap.isClosed_ker _)
      intro v hv
      simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply]
      exact inner_sub_averageVector M hM hv
    have := hle hw
    simpa only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply] using this

theorem norm_sq_averageVector (M : Matrix (Fin 1) (Fin 1) (MonoidAlgebra ℂ G))
    (hM : M 0 0 = average F ℂ) : ‖averageVector F‖ ^ 2 = 1 / Fintype.card F := by
  classical
  have h0 := inner_sub_averageVector (inst := inferInstance) M hM
    (averageVector_mem_opRange M hM)
  rw [inner_sub_left, sub_eq_zero, lp.inner_single_left, averageVector_apply,
    average_coeff, ite_eq_left (Subgroup.one_mem F), RCLike.inner_apply, map_one, mul_one] at h0
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← h0, one_div]
  have h1 : ((Fintype.card F : ℂ))⁻¹ = (((Fintype.card F : ℝ))⁻¹ : ℝ) := by
    push_cast
    rfl
  rw [h1, RCLike.re_to_complex, Complex.ofReal_re]

theorem vnRank_average (M : Matrix (Fin 1) (Fin 1) (MonoidAlgebra ℂ G))
    (hM : M 0 0 = average F ℂ) : vnRank M = 1 / Fintype.card F := by
  rw [vnRank, Fin.sum_univ_one, starProjection_averageVector M hM, norm_sq_averageVector M hM]

variable (F)

theorem tau_average (k : Subfield ℂ) :
    tau k (Matrix.of fun _ _ => average F k : Mat (MonoidAlgebra k G) 1 1) =
      1 / Fintype.card F := by
  rw [tau]
  exact vnRank_average _ (by simp [toComplex_average])

end B0194
