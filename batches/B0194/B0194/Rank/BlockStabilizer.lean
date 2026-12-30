module

public import B0194.Rank.OrbitMatrix

@[expose] public noncomputable section

namespace B0194.OrbitCoordinates

variable {G V V' ι ρ : Type*} [Group G] [MulAction G V] [MulAction G V']
  {label : ι → V} {row : ρ → V'} (C : OrbitCoordinates G label) (R : OrbitCoordinates G row)
  (M : L2 (ι × G) →L[ℂ] L2 (ρ × G))

theorem inclusion_of_block_ne_zero (hm : RespectsStabilizers label row M)
    (a : C.A) (b : R.A) (u : G) (hn : C.block R M a b u ≠ 0) :
    ∀ t : C.H a, u⁻¹ * (t : G) * u ∈ R.H b := by
  intro t
  by_contra ht
  apply hn
  refine ContinuousLinearMap.ext fun x => lp.ext (funext fun ⟨i, g⟩ => ?_)
  let p := orbitEmbedding R.r R.e R.t b (i, g)
  change (M (C.blockExtension a u (R.H b) x) : ρ × G → ℂ) p = 0
  refine hm p _ fun q hq => l2Extend_apply_of_not_mem _
    (C.blockEmbedding_injective a u (R.H b)) x q ?_
  rintro ⟨j, k⟩ rfl
  have hp : p.2⁻¹ • row p.1 = R.r b := by
    change (R.t b i * (g : G))⁻¹ • row (R.e ⟨b, i⟩) = _
    rw [← R.transport, mul_inv_rev, mul_smul, inv_smul_smul]
    exact (g⁻¹ : R.H b).2
  have he : (C.blockEmbedding a u (R.H b) (j, k)).2⁻¹ •
      label (C.blockEmbedding a u (R.H b) (j, k)).1 = (k : G)⁻¹ • (u⁻¹ • C.r a) := by
    change (C.t a j * u * (k : G))⁻¹ • label (C.e ⟨a, j⟩) = _
    rw [← C.transport, mul_inv_rev, mul_inv_rev, mul_smul, mul_smul, inv_smul_smul]
  rw [hp, he] at hq
  let v := u⁻¹ * (t : G) * u
  have hv : v • (u⁻¹ • C.r a) = u⁻¹ • C.r a := by
    unfold v
    rw [mul_smul, smul_inv_smul, mul_smul]
    exact congrArg (u⁻¹ • ·) (show (t : G) • C.r a = C.r a from t.2)
  have hk : (k : G)⁻¹ * v * k ∈ R.H b := by
    apply hq
    change ((k : G)⁻¹ * v * k) • ((k : G)⁻¹ • (u⁻¹ • C.r a)) = _
    rw [mul_smul, smul_inv_smul, mul_smul, hv]
  apply ht
  have hl := (R.H b).mul_mem k.property hk
  rw [← mul_assoc, mul_inv_cancel_left] at hl
  exact ((R.H b).mul_mem_cancel_right k.property).mp hl

end B0194.OrbitCoordinates
