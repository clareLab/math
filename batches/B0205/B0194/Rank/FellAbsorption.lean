module

public import B0194.Rank.Twisting

@[expose] public noncomputable section

namespace B0194

open scoped Classical
open Matrix

universe u

section Unitary

variable {d : ℕ}

theorem sum_norm_sq_mulVec (U : Matrix (Fin d) (Fin d) ℂ) (hU : U ∈ unitaryGroup (Fin d) ℂ)
    (y : Fin d → ℂ) : ∑ a, ‖(U *ᵥ y) a‖ ^ 2 = ∑ c, ‖y c‖ ^ 2 := by
  have h1 : ∀ v : Fin d → ℂ, ((∑ a, ‖v a‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ v := by
    intro v
    simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.star_def, Complex.conj_mul']
  have hU' : Uᴴ * U = 1 := by
    rw [← star_eq_conjTranspose]
    exact Unitary.star_mul_self_of_mem hU
  apply Complex.ofReal_injective
  rw [h1, h1, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hU', one_mulVec]

end Unitary

section Blocks

variable {ι G : Type*} {d : ℕ}

def blockEquiv (ι G : Type*) (d : ℕ) : (ι × G) × Fin d ≃ (ι × Fin d) × G where
  toFun r := ((r.1.1, r.2), r.1.2)
  invFun p := ((p.1.1, p.2), p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem hasSum_blocks {f : (ι × Fin d) × G → ℝ} {s : ℝ} (h : HasSum f s) :
    HasSum (fun q : ι × G => ∑ a, f ((q.1, a), q.2)) s :=
  ((blockEquiv ι G d).hasSum_iff.2 h).prod_fiberwise fun _ => hasSum_fintype _

theorem summable_of_blocks {f : (ι × Fin d) × G → ℝ} (hf : 0 ≤ f)
    (h : Summable fun q : ι × G => ∑ a, f ((q.1, a), q.2)) : Summable f := by
  refine (blockEquiv ι G d).summable_iff.1
    ((summable_prod_of_nonneg (f := f ∘ blockEquiv ι G d) fun r => hf _).2
    ⟨fun _ => Summable.of_finite, ?_⟩)
  simp only [tsum_fintype]
  exact h

theorem block_injective (a : Fin d) : Function.Injective fun q : ι × G => ((q.1, a), q.2) :=
  fun _ _ h => Prod.ext (Prod.ext_iff.1 (Prod.ext_iff.1 h).1).1 (Prod.ext_iff.1 h).2

def blockMulFun (u : G → Matrix (Fin d) (Fin d) ℂ) (x : (ι × Fin d) × G → ℂ) :
    (ι × Fin d) × G → ℂ :=
  fun p => ∑ c, u p.2 p.1.2 c * x ((p.1.1, c), p.2)

theorem blockMulFun_eq_mulVec (u : G → Matrix (Fin d) (Fin d) ℂ) (x : (ι × Fin d) × G → ℂ)
    (i : ι) (g : G) :
    (fun a => blockMulFun u x ((i, a), g)) = u g *ᵥ fun c => x ((i, c), g) :=
  rfl

theorem blockMulFun_comp (u v : G → Matrix (Fin d) (Fin d) ℂ) (x : (ι × Fin d) × G → ℂ) :
    blockMulFun u (blockMulFun v x) = blockMulFun (fun g => u g * v g) x := by
  funext p
  exact congrFun (mulVec_mulVec (fun c => x ((p.1.1, c), p.2)) (u p.2) (v p.2)) p.1.2

theorem blockMulFun_one (x : (ι × Fin d) × G → ℂ) :
    blockMulFun (fun _ => (1 : Matrix (Fin d) (Fin d) ℂ)) x = x := by
  funext p
  exact congrFun (one_mulVec (fun c => x ((p.1.1, c), p.2))) p.1.2

variable (u : G → Matrix (Fin d) (Fin d) ℂ) (hu : ∀ g, u g ∈ unitaryGroup (Fin d) ℂ)
include hu

theorem sum_norm_sq_blockMulFun (x : (ι × Fin d) × G → ℂ) (q : ι × G) :
    ∑ a, ‖blockMulFun u x ((q.1, a), q.2)‖ ^ 2 = ∑ a, ‖x ((q.1, a), q.2)‖ ^ 2 := by
  have h := sum_norm_sq_mulVec (u q.2) (hu q.2) (fun c => x ((q.1, c), q.2))
  rw [← blockMulFun_eq_mulVec u x q.1 q.2] at h
  exact h

theorem memℓp_blockMulFun (x : L2 ((ι × Fin d) × G)) : Memℓp (blockMulFun u ⇑x) 2 := by
  have hs : Summable fun p => ‖blockMulFun u x p‖ ^ 2 := by
    refine summable_of_blocks (fun _ => sq_nonneg _) ?_
    simp only [sum_norm_sq_blockMulFun u hu]
    exact summable_sum fun a _ => (summable_norm_sq x).comp_injective (block_injective a)
  rw [memℓp_gen_iff (by norm_num)]
  simpa using hs

def blockMulLinear : L2 ((ι × Fin d) × G) →ₗ[ℂ] L2 ((ι × Fin d) × G) where
  toFun x := ⟨blockMulFun u x, memℓp_blockMulFun u hu x⟩
  map_add' x y := lp.ext (funext fun p => by
    show blockMulFun u ⇑(x + y) p = blockMulFun u ⇑x p + blockMulFun u ⇑y p
    simp only [blockMulFun, lp.coeFn_add, Pi.add_apply, mul_add, Finset.sum_add_distrib])
  map_smul' c x := lp.ext (funext fun p => by
    show blockMulFun u ⇑(c • x) p = c * blockMulFun u ⇑x p
    simp only [blockMulFun, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring)

theorem norm_blockMulLinear (x : L2 ((ι × Fin d) × G)) : ‖blockMulLinear u hu x‖ = ‖x‖ := by
  have h1 := hasSum_blocks (summable_norm_sq (blockMulLinear u hu x)).hasSum
  have h2 := hasSum_blocks (summable_norm_sq x).hasSum
  have hF : (fun q : ι × G => ∑ a,
      ‖(blockMulLinear u hu x : (ι × Fin d) × G → ℂ) ((q.1, a), q.2)‖ ^ 2) =
      fun q => ∑ a, ‖(x : (ι × Fin d) × G → ℂ) ((q.1, a), q.2)‖ ^ 2 :=
    funext fun q => sum_norm_sq_blockMulFun u hu x q
  rw [hF] at h1
  have h3 : ‖blockMulLinear u hu x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sq_eq_tsum, norm_sq_eq_tsum]
    exact h1.unique h2
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h3

def blockMul : L2 ((ι × Fin d) × G) →ₗᵢ[ℂ] L2 ((ι × Fin d) × G) :=
  { blockMulLinear u hu with norm_map' := norm_blockMulLinear u hu }

theorem blockMul_apply (x : L2 ((ι × Fin d) × G)) :
    (blockMul u hu x : (ι × Fin d) × G → ℂ) = blockMulFun u x :=
  rfl

theorem star_mem_unitaryGroup (g : G) : star (u g) ∈ unitaryGroup (Fin d) ℂ :=
  Unitary.star_mem (hu g)

theorem blockMul_surjective : Function.Surjective (blockMul (ι := ι) u hu) := by
  intro y
  refine ⟨blockMul (fun g => star (u g)) (star_mem_unitaryGroup u hu) y, lp.ext ?_⟩
  rw [blockMul_apply, blockMul_apply, blockMulFun_comp]
  have h : (fun g => u g * star (u g)) = fun _ => (1 : Matrix (Fin d) (Fin d) ℂ) :=
    funext fun g => Unitary.mul_star_self_of_mem (hu g)
  rw [h, blockMulFun_one]

def fellEquiv : L2 ((ι × Fin d) × G) ≃ₗᵢ[ℂ] L2 ((ι × Fin d) × G) :=
  LinearIsometryEquiv.ofSurjective (blockMul u hu) (blockMul_surjective u hu)

theorem fellEquiv_apply (x : L2 ((ι × Fin d) × G)) :
    (fellEquiv (ι := ι) u hu x : (ι × Fin d) × G → ℂ) = blockMulFun u x :=
  rfl

end Blocks

section Single

variable {ι G : Type*} [Group G] {d : ℕ}

theorem blockMulFun_single {inst : DecidableEq ((ι × Fin d) × G)}
    (u : G → Matrix (Fin d) (Fin d) ℂ) (hu1 : u 1 = 1) (i : ι) (a : Fin d) :
    blockMulFun u ⇑(lp.single 2 ((i, a), (1 : G)) (1 : ℂ)) =
      ⇑(lp.single 2 ((i, a), (1 : G)) (1 : ℂ)) := by
  funext p
  obtain ⟨⟨j, b⟩, g⟩ := p
  by_cases h : j = i ∧ g = 1
  · obtain ⟨rfl, rfl⟩ := h
    rw [blockMulFun, hu1, Finset.sum_eq_single b]
    · rw [one_apply_eq, one_mul]
    · intro c _ hc
      rw [one_apply_ne (Ne.symm hc), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ b) h
  · have hne : ∀ c, ((j, c), g) ≠ ((i, a), (1 : G)) := fun c hc =>
      h ⟨(Prod.ext_iff.1 (Prod.ext_iff.1 hc).1).1, (Prod.ext_iff.1 hc).2⟩
    rw [blockMulFun, Finset.sum_eq_zero fun c _ => by rw [lp.single_apply_ne _ _ _ (hne c),
      mul_zero], lp.single_apply_ne _ _ _ (hne b)]

end Single

section Dimension

variable {ι G : Type*} [Group G]

theorem vnDim_map_linearIsometryEquiv [Fintype ι] (U : L2 (ι × G) ≃ₗᵢ[ℂ] L2 (ι × G))
    (hU : ∀ i : ι, U (lp.single 2 (i, (1 : G)) (1 : ℂ)) = lp.single 2 (i, (1 : G)) 1)
    (V : Submodule ℂ (L2 (ι × G))) :
    vnDim (V.map (U.toLinearEquiv : L2 (ι × G) →ₗ[ℂ] L2 (ι × G))) = vnDim V := by
  have hcl : (V.map (U.toLinearEquiv : L2 (ι × G) →ₗ[ℂ] L2 (ι × G))).topologicalClosure =
      V.topologicalClosure.map (U.toLinearEquiv : L2 (ι × G) →ₗ[ℂ] L2 (ι × G)) := by
    apply SetLike.coe_injective
    rw [Submodule.topologicalClosure_coe, Submodule.map_coe, Submodule.map_coe,
      Submodule.topologicalClosure_coe]
    exact (U.toHomeomorph.image_closure _).symm
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : U.symm (lp.single 2 (i, (1 : G)) (1 : ℂ)) = lp.single 2 (i, (1 : G)) 1 := by
    rw [LinearIsometryEquiv.symm_apply_eq, hU]
  rw [starProjection_eq_of_eq hcl, Submodule.starProjection_map_apply, LinearIsometryEquiv.norm_map,
    hs]

end Dimension

section Twist

variable {G : Type*} [Group G] {d : ℕ} (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ)
  {ι κ : Type*}

theorem lmul_apply (a : MonoidAlgebra ℂ G) (f : G → ℂ) (g : G) :
    lmul a f g = ∑ h ∈ a.coeff.support, a.coeff h * f (h⁻¹ * g) :=
  rfl

theorem lmul_twistEntry (a : MonoidAlgebra ℂ G) (α β : Fin d) (f : G → ℂ) (g : G) :
    lmul (twistEntry π a α β) f g =
      ∑ h ∈ a.coeff.support, a.coeff h * ((π h).val α β * f (h⁻¹ * g)) := by
  unfold twistEntry
  rw [Finsupp.sum, lmul_sum_left, Finset.sum_apply]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp only [lmul_single, mul_assoc]

theorem convolve_blockDiagonal [Fintype κ] (M : Matrix ι κ (MonoidAlgebra ℂ G))
    (x : (κ × Fin d) × G → ℂ) (i : ι) (γ : Fin d) (g : G) :
    convolve (blockDiagonal fun _ : Fin d => M) x ((i, γ), g) =
      ∑ j, lmul (M i j) (fun h => x ((j, γ), h)) g := by
  rw [convolve_eq_sum_lmul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single γ]
  · rw [blockDiagonal_apply_eq]
  · intro β _ hβ
    rw [blockDiagonal_apply_ne _ _ _ (Ne.symm hβ), lmul_zero_left]
    rfl
  · intro h
    exact absurd (Finset.mem_univ γ) h

theorem convolve_twistOf_blockMulFun [Fintype κ] (M : Matrix ι κ (MonoidAlgebra ℂ G))
    (x : (κ × Fin d) × G → ℂ) :
    convolve (twistOf π M) (blockMulFun (fun g => (π g).val) x) =
      blockMulFun (fun g => (π g).val) (convolve (blockDiagonal fun _ : Fin d => M) x) := by
  funext p
  obtain ⟨⟨i, α⟩, g⟩ := p
  have hπ : ∀ h : G, (π h).val * (π (h⁻¹ * g)).val = (π g).val := fun h => by
    rw [← Units.val_mul, ← map_mul, mul_inv_cancel_left]
  have key : ∀ (j : κ) (h : G), ∑ β, (π h).val α β *
      blockMulFun (fun g => (π g).val) x ((j, β), h⁻¹ * g) =
        ∑ γ, (π g).val α γ * x ((j, γ), h⁻¹ * g) := by
    intro j h
    have := congrFun (mulVec_mulVec (fun γ => x ((j, γ), h⁻¹ * g)) (π h).val
      (π (h⁻¹ * g)).val) α
    rw [hπ] at this
    exact this
  calc convolve (twistOf π M) (blockMulFun (fun g => (π g).val) x) ((i, α), g)
      = ∑ j, ∑ β, lmul (twistEntry π (M i j) α β)
          (fun h => blockMulFun (fun g => (π g).val) x ((j, β), h)) g := by
        rw [convolve_eq_sum_lmul, Fintype.sum_prod_type]
        rfl
    _ = ∑ j, ∑ h ∈ (M i j).coeff.support,
          (M i j).coeff h * ∑ γ, (π g).val α γ * x ((j, γ), h⁻¹ * g) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [lmul_twistEntry]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [← key j h, Finset.mul_sum]
    _ = ∑ j, ∑ γ, (π g).val α γ *
          ∑ h ∈ (M i j).coeff.support, (M i j).coeff h * x ((j, γ), h⁻¹ * g) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun h _ => by ring
    _ = ∑ γ, (π g).val α γ * ∑ j,
          ∑ h ∈ (M i j).coeff.support, (M i j).coeff h * x ((j, γ), h⁻¹ * g) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun γ _ => by rw [Finset.mul_sum]
    _ = blockMulFun (fun g => (π g).val)
          (convolve (blockDiagonal fun _ : Fin d => M) x) ((i, α), g) := by
        unfold blockMulFun
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [convolve_blockDiagonal]
        rfl

variable (hπ : ∀ g, (π g).val ∈ unitaryGroup (Fin d) ℂ)
include hπ

theorem vnRank_twistOf_of_unitary [Fintype ι] [Fintype κ]
    (M : Matrix ι κ (MonoidAlgebra ℂ G)) : vnRank (twistOf π M) = d * vnRank M := by
  rw [← vnRank_blockDiagonal M d, vnRank_eq_vnDim, vnRank_eq_vnDim, opRange_eq_range,
    opRange_eq_range]
  have hop : ∀ y : L2 ((κ × Fin d) × G),
      convolveCLM (twistOf π M) (fellEquiv (ι := κ) (fun g => (π g).val) hπ y) =
        fellEquiv (ι := ι) (fun g => (π g).val) hπ
          (convolveCLM (blockDiagonal fun _ : Fin d => M) y) := by
    intro y
    refine lp.ext ?_
    rw [convolveCLM_apply, fellEquiv_apply, fellEquiv_apply, convolveCLM_apply]
    exact convolve_twistOf_blockMulFun π M y
  have hr : (convolveCLM (twistOf π M)).range =
      (convolveCLM (blockDiagonal fun _ : Fin d => M)).range.map
        ((fellEquiv (ι := ι) (fun g => (π g).val) hπ).toLinearEquiv :
          L2 ((ι × Fin d) × G) →ₗ[ℂ] L2 ((ι × Fin d) × G)) := by
    ext v
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨convolveCLM (blockDiagonal fun _ : Fin d => M)
        ((fellEquiv (ι := κ) (fun g => (π g).val) hπ).symm y), ⟨_, rfl⟩, ?_⟩
      show fellEquiv (ι := ι) (fun g => (π g).val) hπ _ = _
      rw [← hop, LinearIsometryEquiv.apply_symm_apply]
      rfl
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨fellEquiv (ι := κ) (fun g => (π g).val) hπ y, hop y⟩
  rw [hr, vnDim_map_linearIsometryEquiv]
  intro p
  refine lp.ext ?_
  rw [fellEquiv_apply]
  exact blockMulFun_single _ (by rw [map_one, Units.val_one]) p.1 p.2

theorem twists_of_unitary : Twists π := by
  intro m n A
  rw [twist_eq_twistOf]
  exact vnRank_twistOf_of_unitary π hπ A

end Twist

section Conjugation

variable {G : Type*} [Group G] {d : ℕ}

theorem single_one_mul_eq_smul (a : ℂ) (x : MonoidAlgebra ℂ G) :
    MonoidAlgebra.single 1 a * x = a • x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [mul_add, hx, hy, smul_add]
  | single g b => rw [MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.smul_single']

theorem mul_single_one_eq_smul (a : ℂ) (x : MonoidAlgebra ℂ G) :
    x * MonoidAlgebra.single 1 a = a • x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [add_mul, hx, hy, smul_add]
  | single g b =>
    rw [MonoidAlgebra.single_mul_single, mul_one, MonoidAlgebra.smul_single', mul_comm]

omit [Group G] in
theorem sum_single_eq_single_sum (g : G) {X : Type*} (s : Finset X) (f : X → ℂ) :
    ∑ i ∈ s, MonoidAlgebra.single g (f i) = MonoidAlgebra.single g (∑ i ∈ s, f i) :=
  (map_sum (MonoidAlgebra.singleAddHom g) f s).symm

def constBlocks (G ι : Type*) [Group G] (B : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (ι × Fin d) (ι × Fin d) (MonoidAlgebra ℂ G) :=
  fun p q => if p.1 = q.1 then MonoidAlgebra.single 1 (B p.2 q.2) else 0

theorem constBlocks_mul_apply {ι κ : Type*} [Fintype ι] (B : Matrix (Fin d) (Fin d) ℂ)
    (M : Matrix (ι × Fin d) κ (MonoidAlgebra ℂ G)) (p : ι × Fin d) (q : κ) :
    (constBlocks G ι B * M) p q = ∑ γ, B p.2 γ • M (p.1, γ) q := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [constBlocks, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    single_one_mul_eq_smul]

theorem mul_constBlocks_apply {ι κ : Type*} [Fintype κ] (B : Matrix (Fin d) (Fin d) ℂ)
    (M : Matrix ι (κ × Fin d) (MonoidAlgebra ℂ G)) (p : ι) (q : κ × Fin d) :
    (M * constBlocks G κ B) p q = ∑ δ, B δ q.2 • M p (q.1, δ) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [constBlocks, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    mul_single_one_eq_smul]

theorem constBlocks_mul_constBlocks {ι : Type*} [Fintype ι] (B B' : Matrix (Fin d) (Fin d) ℂ)
    (h : B * B' = 1) :
    (constBlocks G ι B * constBlocks G ι B' : Matrix (ι × Fin d) (ι × Fin d) (MonoidAlgebra ℂ G)) =
      1 := by
  refine Matrix.ext fun p q => ?_
  rw [constBlocks_mul_apply]
  obtain ⟨x, α⟩ := p
  obtain ⟨x', β⟩ := q
  simp only [constBlocks]
  by_cases hx : x = x'
  · subst hx
    have h2 : ∑ γ, B α γ * B' γ β = (1 : Matrix (Fin d) (Fin d) ℂ) α β := by
      rw [← Matrix.mul_apply, h]
    simp only [ite_true, MonoidAlgebra.smul_single', sum_single_eq_single_sum, h2,
      Matrix.one_apply, Prod.mk.injEq, true_and]
    split_ifs <;> simp [MonoidAlgebra.one_def]
  · simp [hx]

def conjHom (B : Matrix.GeneralLinearGroup (Fin d) ℂ)
    (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ) : G →* Matrix.GeneralLinearGroup (Fin d) ℂ :=
  (MulAut.conj B).toMonoidHom.comp π

theorem conjHom_apply_val (B : Matrix.GeneralLinearGroup (Fin d) ℂ)
    (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ) (g : G) :
    (conjHom B π g).val = B.val * (π g).val * B⁻¹.val := by
  rw [conjHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, Units.val_mul,
    Units.val_mul]

theorem twistEntry_conjHom (B : Matrix.GeneralLinearGroup (Fin d) ℂ)
    (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ) (a : MonoidAlgebra ℂ G) (α β : Fin d) :
    twistEntry (conjHom B π) a α β =
      ∑ γ, ∑ δ, (B.val α γ * B⁻¹.val δ β) • twistEntry π a γ δ := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp [twistEntry_zero]
  | add a b ha hb =>
    simp only [twistEntry_add, smul_add, Finset.sum_add_distrib, ha, hb]
  | single s r =>
    simp only [twistEntry_single, MonoidAlgebra.smul_single', sum_single_eq_single_sum]
    congr 1
    rw [conjHom_apply_val, Matrix.mul_apply]
    simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => ?_
    ring

theorem twistOf_conjHom {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : Matrix.GeneralLinearGroup (Fin d) ℂ) (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ)
    (M : Matrix ι κ (MonoidAlgebra ℂ G)) :
    twistOf (conjHom B π) M = constBlocks G ι B.val * twistOf π M * constBlocks G κ B⁻¹.val := by
  refine Matrix.ext fun p q => ?_
  rw [mul_constBlocks_apply]
  simp only [constBlocks_mul_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [twistOf]
  rw [twistEntry_conjHom]
  refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => ?_
  rw [mul_comm]

theorem vnRank_twistOf_conjHom {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : Matrix.GeneralLinearGroup (Fin d) ℂ) (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ)
    (M : Matrix ι κ (MonoidAlgebra ℂ G)) :
    vnRank (twistOf (conjHom B π) M) = vnRank (twistOf π M) := by
  rw [twistOf_conjHom]
  exact vnRank_mul_mul_eq _ (constBlocks G ι B⁻¹.val) _ _ (constBlocks G κ B.val)
    (constBlocks_mul_constBlocks _ _ (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]))
    (constBlocks_mul_constBlocks _ _ (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]))

theorem twists_of_isUnitarizableOn_top (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ)
    (h : IsUnitarizableOn π ⊤) : Twists π := by
  obtain ⟨B, hB⟩ := h
  have hu : ∀ g, (conjHom B π g).val ∈ unitaryGroup (Fin d) ℂ := fun g => by
    rw [conjHom_apply_val]
    exact hB g (Subgroup.mem_top g)
  intro m n A
  rw [twist_eq_twistOf, ← vnRank_twistOf_conjHom B π A]
  exact vnRank_twistOf_of_unitary (conjHom B π) hu A

end Conjugation

section Coamenable

variable {G : Type*} [Group G] {d : ℕ}

theorem isUnitarizableOn_comp_subtype (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ)
    (H : Subgroup G) (h : IsUnitarizableOn π H) : IsUnitarizableOn (π.comp H.subtype) ⊤ := by
  obtain ⟨B, hB⟩ := h
  exact ⟨B, fun x _ => hB x x.2⟩

theorem twists_of_isUnitarizableOn (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ)
    (H : Subgroup G) (hH : IsCoamenable H) (h : IsUnitarizableOn π H) :
    Twists π ∧ BettiTwists π := by
  have htw := twists_of_isCoamenable π H hH
    (twists_of_isUnitarizableOn_top _ (isUnitarizableOn_comp_subtype π H h))
  exact ⟨htw, bettiTwists_of_twists π htw⟩

theorem isCoamenable_of_finiteIndex (H : Subgroup G) [H.FiniteIndex] : IsCoamenable H := by
  have := H.fintypeQuotientOfFiniteIndex
  intro S η hη
  refine ⟨Finset.univ, ⟨((1 : G) : G ⧸ H), Finset.mem_univ _⟩, fun s _ => ?_⟩
  have himg : Finset.univ.image (s • · : G ⧸ H → G ⧸ H) = Finset.univ :=
    Finset.image_univ_of_surjective (MulAction.surjective s)
  rw [himg, symmDiff_self, Finset.bot_eq_empty, Finset.card_empty, Nat.cast_zero]
  positivity

theorem vertexTwist_of_isCoamenable (T : TreeAction G)
    (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ) (x : T.V) (hx : IsCoamenable (T.stab x))
    (h : IsUnitarizableOn π (T.stab x)) : Twists π ∧ BettiTwists π :=
  twists_of_isUnitarizableOn π (T.stab x) hx h

theorem vertexTwist_of_finiteIndex (T : TreeAction G)
    (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ) (x : T.V) [(T.stab x).FiniteIndex]
    (h : IsUnitarizableOn π (T.stab x)) : Twists π ∧ BettiTwists π :=
  vertexTwist_of_isCoamenable T π x (isCoamenable_of_finiteIndex _) h

theorem unitarizable_twist : Statements.UnitarizableTwist.{u} :=
  fun _ _ _ π H hH h => twists_of_isUnitarizableOn π H hH h

end Coamenable

end B0194
