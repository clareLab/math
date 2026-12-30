module

public import B0194.Lattice.OrbitSelection

@[expose] public noncomputable section

namespace B0194

open Matrix

variable {G ι ρ : Type*} [Group G] {d : ℕ} (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ)

theorem convolve_blockDiagonal_const [Fintype ι] (M : Matrix ρ ι (MonoidAlgebra ℂ G))
    (B : Matrix (Fin d) (Fin d) ℂ) (x : (ι × Fin d) × G → ℂ) :
    convolve (blockDiagonal fun _ : Fin d => M) (blockMulFun (fun _ => B) x) =
      blockMulFun (fun _ => B) (convolve (blockDiagonal fun _ : Fin d => M) x) := by
  funext p
  obtain ⟨⟨i, a⟩, g⟩ := p
  rw [convolve_blockDiagonal, blockMulFun]
  simp only [convolve_blockDiagonal, lmul_apply, blockMulFun, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun b j => ∑ h ∈ (M i j).coeff.support,
    B a b * ((M i j).coeff h * x ((j, b), h⁻¹ * g)))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun h _ => by ring

theorem vectorAt_twistOf [Fintype ι] [Fintype ρ] (M : Matrix ρ ι (MonoidAlgebra ℂ G))
    (B : Matrix.GeneralLinearGroup (Fin d) ℂ) (x : Fin d → L2 (ι × G))
    (z : L2 ((ι × Fin d) × G)) (hz : ∀ i g, vectorAt z i g =
      (π g * B).val *ᵥ fun a => (x a : ι × G → ℂ) (i, g)) (j : ρ) (g : G) :
    vectorAt (convolveCLM (twistOf π M) z) j g =
      (π g * B).val *ᵥ fun a => (convolveCLM M (x a) : ρ × G → ℂ) (j, g) := by
  let y := fun p : (ι × Fin d) × G => (x p.1.2 : ι × G → ℂ) (p.1.1, p.2)
  have he : (z : (ι × Fin d) × G → ℂ) =
      blockMulFun (fun h => (π h).val) (blockMulFun (fun _ => B.val) y) := by
    rw [blockMulFun_comp]
    funext p
    have e := hz p.1.1 p.2
    rw [Units.val_mul] at e
    exact congrFun e p.1.2
  funext a
  change (convolveCLM (twistOf π M) z : _ → ℂ) ((j, a), g) = _
  rw [convolveCLM_apply, he, convolve_twistOf_blockMulFun, convolve_blockDiagonal_const,
    blockMulFun_comp, Units.val_mul]
  have h (b : Fin d) : convolve (blockDiagonal fun _ : Fin d => M) y ((j, b), g) =
      (convolveCLM M (x b) : ρ × G → ℂ) (j, g) := by
    rw [convolve_blockDiagonal, convolveCLM_apply, convolve_eq_sum_lmul]
  unfold blockMulFun
  simp only [h]
  rfl

namespace OrbitCoordinates

variable {V : Type*} [MulAction G V] {label : ι → V}
  (C : OrbitCoordinates G label) (a : C.A) (u : G) (K : Subgroup G)
  (hK : IsUnitarizableOn π K)

def blockTwistData : UnitaryTwistData (C.J a) K d where
  D := fun i => π (C.t a i * u) * hK.choose⁻¹
  U := conjHom hK.choose (π.comp K.subtype)
  unitary := fun k => by rw [conjHom_apply_val]; exact hK.choose_spec _ k.2

theorem blockTwistData_matrix (i : C.J a) (k : K) :
    (C.blockTwistData π a u K hK).matrix i k = π (C.t a i * u * (k : G)) * hK.choose⁻¹ := by
  change π (C.t a i * u) * hK.choose⁻¹ *
    (hK.choose * π (k : G) * hK.choose⁻¹) = _
  simp only [map_mul]
  group

theorem blockExtension_action (x : L2 ((C.J a × Fin d) × K)) (i : ι) (g : G) :
    vectorAt ((C.prod d).blockExtension a u K ((C.blockTwistData π a u K hK).action x)) i g =
      (π g * hK.choose⁻¹).val *ᵥ fun b =>
        (C.blockExtension a u K (ampliationComponent b x) : ι × G → ℂ) (i, g) := by
  by_cases hp : (i, g) ∈ Set.range (C.blockEmbedding a u K)
  · obtain ⟨⟨j, k⟩, he⟩ := hp
    have hi : C.e ⟨a, j⟩ = i := congrArg Prod.fst he
    have hg : C.t a j * u * (k : G) = g := congrArg Prod.snd he
    subst i g
    have e (b : Fin d) :
        (C.blockExtension a u K (ampliationComponent b x) : ι × G → ℂ)
          (C.e ⟨a, j⟩, C.t a j * u * (k : G)) = vectorAt x j k b :=
      l2Extend_apply_self _ (C.blockEmbedding_injective a u K) _ (j, k)
    simp only [e]
    rw [← blockTwistData_matrix π C a u K hK, ← UnitaryTwistData.action_apply]
    funext b
    exact l2Extend_apply_self _ ((C.prod d).blockEmbedding_injective a u K) _
      ((j, b), k)
  · have e : (fun b => (C.blockExtension a u K (ampliationComponent b x) : ι × G → ℂ)
        (i, g)) = 0 := by
      funext b
      exact l2Extend_apply_of_not_mem _ (C.blockEmbedding_injective a u K) _ _ fun q he =>
        hp ⟨q, he⟩
    rw [e, mulVec_zero]
    funext b
    refine l2Extend_apply_of_not_mem _ ((C.prod d).blockEmbedding_injective a u K)
      _ ((i, b), g) ?_
    rintro ⟨⟨j, c⟩, k⟩ he
    exact hp ⟨(j, k), congrArg (fun p : (ι × Fin d) × G => (p.1.1, p.2)) he⟩

def twistFamilies (h : ∀ a, IsUnitarizableOn π (C.H a)) : C.TwistFamilies d :=
  fun a => C.blockTwistData π a 1 (C.H a) (h a)

theorem restrict_blockTwistData {K : Subgroup G} (hK : IsUnitarizableOn π K)
    (hu : ∀ h : C.H a, u⁻¹ * (h : G) * u ∈ K) (h : ∀ a, IsUnitarizableOn π (C.H a)) :
    ((C.blockTwistData π a u K hK).restrict (C.inclusion a u hu)).transform =
      (C.twistFamilies π h a).transform := by
  apply UnitaryTwistData.transform_eq _ _ ((h a).choose * π u * hK.choose⁻¹)
  intro i k
  change (C.blockTwistData π a u K hK).matrix i (C.inclusion a u hu k) =
    (C.blockTwistData π a 1 (C.H a) (h a)).matrix i k * _
  rw [blockTwistData_matrix, blockTwistData_matrix]
  change π (C.t a i * u * (u⁻¹ * (k : G) * u)) * hK.choose⁻¹ = _
  simp only [map_mul, map_inv, map_one]
  group

variable {V' : Type*} [MulAction G V'] {row : ρ → V'} (R : OrbitCoordinates G row)
  [Fintype ι] [Fintype ρ] (M : Matrix ρ ι (MonoidAlgebra ℂ G))

theorem compatible_twistOf (hc : ∀ a, IsUnitarizableOn π (C.H a))
    (hr : ∀ b, IsUnitarizableOn π (R.H b)) :
    C.Compatible R (convolveCLM M) (convolveCLM (twistOf π M)) (C.twistFamilies π hc)
      (R.twistFamilies π hr) := by
  intro a b u hu
  refine ⟨C.blockTwistData π a u (R.H b) (hr b), C.restrict_blockTwistData π a u (hr b) hu hc, ?_⟩
  intro x y he c
  refine lp.ext (funext fun p => ?_)
  obtain ⟨j, k⟩ := p
  let z := (C.prod d).blockExtension a u (R.H b)
    ((C.blockTwistData π a u (R.H b) (hr b)).action x)
  let v := fun l => C.blockExtension a u (R.H b) (ampliationComponent l x)
  have e := vectorAt_twistOf π M (hr b).choose⁻¹ v z
    (C.blockExtension_action π a u (R.H b) (hr b) x) (R.e ⟨b, j⟩) (R.t b j * (k : G))
  have ey : vectorAt (convolveCLM (twistOf π M) z) (R.e ⟨b, j⟩) (R.t b j * (k : G)) =
      vectorAt ((R.blockTwistData π b 1 (R.H b) (hr b)).action y) j k :=
    congrArg (fun w : L2 ((R.J b × Fin d) × R.H b) => vectorAt w j k) he
  rw [ey, UnitaryTwistData.action_apply, blockTwistData_matrix, mul_one] at e
  let B := π (R.t b j * (k : G)) * (hr b).choose⁻¹
  have ee := congrArg (fun w => B⁻¹.val *ᵥ w) e
  change B⁻¹.val *ᵥ (B.val *ᵥ vectorAt y j k) =
    B⁻¹.val *ᵥ (B.val *ᵥ fun l => (convolveCLM M (v l) : ρ × G → ℂ)
      (R.e ⟨b, j⟩, R.t b j * (k : G))) at ee
  rw [mulVec_mulVec, mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    one_mulVec, one_mulVec] at ee
  exact congrFun ee.symm c

end OrbitCoordinates

end B0194
