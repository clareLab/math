module

public import B0194.Analysis.Trace

@[expose] public noncomputable section

namespace B0194

open scoped InnerProductSpace InnerProduct

section Restriction

variable {α β : Type*}

theorem summable_norm_sq (v : L2 α) : Summable fun a => ‖(v : α → ℂ) a‖ ^ 2 := by
  have h := (lp.memℓp v).summable (p := 2) (by norm_num)
  simpa using h

theorem norm_sq_eq_tsum (v : L2 α) : ‖v‖ ^ 2 = ∑' a, ‖(v : α → ℂ) a‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) v
  simpa using h

theorem memℓp_comp_injective (f : β → α) (hf : Function.Injective f) (v : L2 α) :
    Memℓp (fun b => (v : α → ℂ) (f b)) 2 := by
  have h := lp.memℓp v
  rw [memℓp_gen_iff (by norm_num)] at h ⊢
  exact h.comp_injective hf

def l2RestrictLinear (f : β → α) (hf : Function.Injective f) : L2 α →ₗ[ℂ] L2 β where
  toFun v := ⟨fun b => (v : α → ℂ) (f b), memℓp_comp_injective f hf v⟩
  map_add' _ _ := lp.ext (funext fun _ => rfl)
  map_smul' _ _ := lp.ext (funext fun _ => rfl)

theorem norm_l2RestrictLinear_le (f : β → α) (hf : Function.Injective f) (v : L2 α) :
    ‖l2RestrictLinear f hf v‖ ≤ 1 * ‖v‖ := by
  rw [one_mul]
  have h1 := norm_sq_eq_tsum (l2RestrictLinear f hf v)
  have h2 := norm_sq_eq_tsum v
  have hs := summable_norm_sq v
  have h3 : ∑' b, ‖(v : α → ℂ) (f b)‖ ^ 2 ≤ ∑' a, ‖(v : α → ℂ) a‖ ^ 2 :=
    (hs.comp_injective hf).tsum_le_tsum_of_inj f hf (fun _ _ => sq_nonneg _)
      (fun _ => le_rfl) hs
  have hsq : ‖l2RestrictLinear f hf v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [h1, h2]
    exact h3
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq

def l2Restrict (f : β → α) (hf : Function.Injective f) : L2 α →L[ℂ] L2 β :=
  (l2RestrictLinear f hf).mkContinuous 1 (norm_l2RestrictLinear_le f hf)

theorem l2Restrict_apply (f : β → α) (hf : Function.Injective f) (v : L2 α) (b : β) :
    (l2Restrict f hf v : β → ℂ) b = (v : α → ℂ) (f b) :=
  rfl

def l2Extend (f : β → α) (hf : Function.Injective f) : L2 β →L[ℂ] L2 α :=
  (l2Restrict f hf)†

theorem l2Restrict_single {inst : DecidableEq α} {inst' : DecidableEq β} (f : β → α)
    (hf : Function.Injective f) (b : β) :
    l2Restrict f hf (lp.single 2 (f b) (1 : ℂ)) = lp.single 2 b 1 := by
  refine lp.ext (funext fun b' => ?_)
  rw [l2Restrict_apply, lp.single_apply, lp.single_apply, Pi.single_apply, Pi.single_apply]
  simp only [hf.eq_iff]

theorem l2Restrict_single_of_not_mem {inst : DecidableEq α} (f : β → α)
    (hf : Function.Injective f) (a : α) (ha : ∀ b, f b ≠ a) :
    l2Restrict f hf (lp.single 2 a (1 : ℂ)) = 0 := by
  refine lp.ext (funext fun b' => ?_)
  simp [l2Restrict_apply, lp.single_apply, ha b']

theorem l2Extend_apply_self (f : β → α) (hf : Function.Injective f) (w : L2 β) (b : β) :
    (l2Extend f hf w : α → ℂ) (f b) = (w : β → ℂ) b := by
  classical
  rw [← inner_single_one_left (inst := inferInstance), l2Extend,
    ContinuousLinearMap.adjoint_inner_right, l2Restrict_single (inst' := inferInstance),
    inner_single_one_left]

theorem l2Extend_apply_of_not_mem (f : β → α) (hf : Function.Injective f) (w : L2 β) (a : α)
    (ha : ∀ b, f b ≠ a) : (l2Extend f hf w : α → ℂ) a = 0 := by
  classical
  rw [← inner_single_one_left (inst := inferInstance), l2Extend,
    ContinuousLinearMap.adjoint_inner_right, l2Restrict_single_of_not_mem f hf a ha,
    inner_zero_left]

end Restriction

section LeftMultiplication

variable {G : Type*} [Group G]

def lmul (a : MonoidAlgebra ℂ G) (f : G → ℂ) : G → ℂ :=
  fun g => a.coeff.sum fun h c => c * f (h⁻¹ * g)

theorem lmul_add_left (a b : MonoidAlgebra ℂ G) (f : G → ℂ) :
    lmul (a + b) f = lmul a f + lmul b f := by
  funext g
  simp only [lmul, Pi.add_apply, MonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

theorem lmul_zero_left (f : G → ℂ) : lmul (0 : MonoidAlgebra ℂ G) f = 0 := by
  funext g
  simp [lmul]

theorem lmul_add_right (a : MonoidAlgebra ℂ G) (f f' : G → ℂ) :
    lmul a (f + f') = lmul a f + lmul a f' := by
  funext g
  simp only [lmul, Pi.add_apply, mul_add, Finsupp.sum_add]

theorem lmul_zero_right (a : MonoidAlgebra ℂ G) : lmul a (0 : G → ℂ) = 0 := by
  funext g
  simp [lmul]

theorem lmul_single (h : G) (c : ℂ) (f : G → ℂ) :
    lmul (MonoidAlgebra.single h c) f = fun g => c * f (h⁻¹ * g) := by
  funext g
  simp only [lmul, MonoidAlgebra.coeff_single]
  exact Finsupp.sum_single_index (zero_mul _)

theorem lmul_mul (a b : MonoidAlgebra ℂ G) (f : G → ℂ) : lmul (a * b) f = lmul a (lmul b f) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => rw [zero_mul, lmul_zero_left, lmul_zero_left]
  | add a a' ha ha' => rw [add_mul, lmul_add_left, lmul_add_left, ha, ha']
  | single h c =>
    induction b using MonoidAlgebra.induction_linear with
    | zero => rw [mul_zero, lmul_zero_left, lmul_zero_right]
    | add b b' hb hb' => rw [mul_add, lmul_add_left, hb, hb', lmul_add_left, lmul_add_right]
    | single k d =>
      rw [MonoidAlgebra.single_mul_single, lmul_single, lmul_single, lmul_single]
      funext g
      simp only [mul_inv_rev, mul_assoc]

def lmulLeftHom (f : G → ℂ) : MonoidAlgebra ℂ G →+ (G → ℂ) where
  toFun a := lmul a f
  map_zero' := lmul_zero_left f
  map_add' a b := lmul_add_left a b f

def lmulRightHom (a : MonoidAlgebra ℂ G) : (G → ℂ) →+ (G → ℂ) where
  toFun f := lmul a f
  map_zero' := lmul_zero_right a
  map_add' f f' := lmul_add_right a f f'

theorem lmul_sum_left {ι : Type*} (s : Finset ι) (a : ι → MonoidAlgebra ℂ G) (f : G → ℂ) :
    lmul (∑ i ∈ s, a i) f = ∑ i ∈ s, lmul (a i) f :=
  map_sum (lmulLeftHom f) a s

theorem lmul_sum_right {ι : Type*} (s : Finset ι) (a : MonoidAlgebra ℂ G) (f : ι → G → ℂ) :
    lmul a (∑ i ∈ s, f i) = ∑ i ∈ s, lmul a (f i) :=
  map_sum (lmulRightHom a) f s

variable {ι κ ν : Type*}

theorem convolve_eq_sum_lmul [Fintype κ] (A : Matrix ι κ (MonoidAlgebra ℂ G)) (x : κ × G → ℂ)
    (p : ι × G) : convolve A x p = ∑ j, lmul (A p.1 j) (fun g => x (j, g)) p.2 :=
  rfl

theorem convolve_mul [Fintype κ] [Fintype ν] (A : Matrix ι κ (MonoidAlgebra ℂ G))
    (B : Matrix κ ν (MonoidAlgebra ℂ G)) (x : ν × G → ℂ) :
    convolve (A * B) x = convolve A (convolve B x) := by
  funext p
  rw [convolve_eq_sum_lmul, convolve_eq_sum_lmul]
  have h1 : ∀ l : ν, lmul ((A * B) p.1 l) (fun g => x (l, g)) =
      ∑ j, lmul (A p.1 j) (lmul (B j l) (fun g => x (l, g))) := by
    intro l
    rw [Matrix.mul_apply, lmul_sum_left]
    exact Finset.sum_congr rfl fun j _ => lmul_mul _ _ _
  have h2 : ∀ j : κ, (fun g => convolve B x (j, g)) =
      ∑ l, lmul (B j l) (fun g => x (l, g)) := by
    intro j
    funext g
    rw [convolve_eq_sum_lmul, Finset.sum_apply]
  simp only [h1, h2, lmul_sum_right, Finset.sum_apply]
  exact Finset.sum_comm

theorem convolve_one [DecidableEq ι] [Fintype ι] (x : ι × G → ℂ) :
    convolve (1 : Matrix ι ι (MonoidAlgebra ℂ G)) x = x := by
  funext p
  rw [convolve_eq_sum_lmul, Finset.sum_eq_single p.1]
  · rw [Matrix.one_apply_eq, MonoidAlgebra.one_def, lmul_single]
    simp
  · intro j _ hj
    rw [Matrix.one_apply_ne (Ne.symm hj), lmul_zero_left]
    rfl
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem convolve_zero_matrix [Fintype κ] (x : κ × G → ℂ) :
    convolve (0 : Matrix ι κ (MonoidAlgebra ℂ G)) x = 0 := by
  funext p
  simp [convolve_eq_sum_lmul, lmul_zero_left]

def leftTranslate (h : G) : L2 G ≃ₗᵢ[ℂ] L2 G :=
  l2Comp (Equiv.mulLeft h⁻¹)

theorem leftTranslate_apply (h : G) (v : L2 G) (g : G) :
    (leftTranslate h v : G → ℂ) g = (v : G → ℂ) (h⁻¹ * g) :=
  rfl

def leftMulCLM (a : MonoidAlgebra ℂ G) : L2 G →L[ℂ] L2 G :=
  a.coeff.sum fun h c => c • ((leftTranslate h : L2 G ≃ₗᵢ[ℂ] L2 G) : L2 G →L[ℂ] L2 G)

theorem leftMulCLM_apply (a : MonoidAlgebra ℂ G) (v : L2 G) :
    (leftMulCLM a v : G → ℂ) = lmul a v := by
  funext g
  rw [leftMulCLM, Finsupp.sum, sum_apply, lp.coeFn_sum, Finset.sum_apply]
  rfl

def convolveCLM [Fintype ι] [Fintype κ] (A : Matrix ι κ (MonoidAlgebra ℂ G)) :
    L2 (κ × G) →L[ℂ] L2 (ι × G) :=
  ∑ i, ∑ j, (l2Extend (fun g : G => (i, g)) fun _ _ h => (Prod.ext_iff.1 h).2).comp
    ((leftMulCLM (A i j)).comp (l2Restrict (fun g : G => (j, g)) fun _ _ h => (Prod.ext_iff.1 h).2))

theorem convolveCLM_apply [Fintype ι] [Fintype κ] (A : Matrix ι κ (MonoidAlgebra ℂ G))
    (x : L2 (κ × G)) : (convolveCLM A x : ι × G → ℂ) = convolve A x := by
  funext p
  obtain ⟨i', g⟩ := p
  rw [convolveCLM, sum_apply, lp.coeFn_sum, Finset.sum_apply,
    Finset.sum_eq_single i']
  · rw [sum_apply, lp.coeFn_sum, Finset.sum_apply, convolve_eq_sum_lmul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    have h := l2Extend_apply_self (fun g : G => (i', g)) (fun _ _ h => (Prod.ext_iff.1 h).2)
      (leftMulCLM (A i' j)
        (l2Restrict (fun g : G => (j, g)) (fun _ _ h => (Prod.ext_iff.1 h).2) x)) g
    refine h.trans ?_
    rw [leftMulCLM_apply]
    rfl
  · intro i _ hi
    rw [sum_apply, lp.coeFn_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [ContinuousLinearMap.comp_apply]
    exact l2Extend_apply_of_not_mem _ _ _ _ fun b h => hi (Prod.ext_iff.1 h).1
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem convolveCLM_commutes [Fintype ι] [Fintype κ] (A : Matrix ι κ (MonoidAlgebra ℂ G)) :
    CommutesWithRightTranslations (convolveCLM A) := by
  intro h x
  refine lp.ext (funext fun p => ?_)
  rw [convolveCLM_apply, rightTranslate_apply, convolveCLM_apply]
  simp only [convolve, rightTranslate_apply, mul_assoc]

theorem opRange_eq_range [Fintype ι] [Fintype κ] (A : Matrix ι κ (MonoidAlgebra ℂ G)) :
    opRange A = (convolveCLM A).range := by
  ext v
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, lp.ext ((convolveCLM_apply A x).trans hx.symm)⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, convolveCLM_apply A x⟩

theorem convolveCLM_mul [Fintype ι] [Fintype κ] [Fintype ν] (A : Matrix ι κ (MonoidAlgebra ℂ G))
    (B : Matrix κ ν (MonoidAlgebra ℂ G)) :
    convolveCLM (A * B) = (convolveCLM A).comp (convolveCLM B) := by
  ext x : 1
  refine lp.ext ?_
  rw [ContinuousLinearMap.comp_apply, convolveCLM_apply, convolveCLM_apply, convolveCLM_apply,
    convolve_mul]

end LeftMultiplication

end B0194
