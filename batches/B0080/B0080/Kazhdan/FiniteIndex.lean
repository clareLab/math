module

public import GroupApproximation.Kazhdan.Kazhdan
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.GroupAction.Quotient

@[expose] public section

namespace B0080

open GroupApproximation

noncomputable section

variable {G : Type} [Group G] (H : Subgroup G)

theorem cocycle_mem (g : G) (c : G ⧸ H) :
    (Quotient.out c)⁻¹ * g * Quotient.out (g⁻¹ • c) ∈ H := by
  have h : ((Quotient.out c : G) : G ⧸ H) = ((g * Quotient.out (g⁻¹ • c) : G) : G ⧸ H) := by
    rw [QuotientGroup.out_eq']
    show c = g • ((Quotient.out (g⁻¹ • c) : G) : G ⧸ H)
    rw [QuotientGroup.out_eq', smul_inv_smul]
  rw [mul_assoc]
  exact QuotientGroup.eq.mp h

def cocycle (g : G) (c : G ⧸ H) : H :=
  ⟨(Quotient.out c)⁻¹ * g * Quotient.out (g⁻¹ • c), cocycle_mem H g c⟩

theorem cocycle_mul (g₁ g₂ : G) (c : G ⧸ H) :
    cocycle H (g₁ * g₂) c = cocycle H g₁ c * cocycle H g₂ (g₁⁻¹ • c) := by
  apply Subtype.ext
  simp only [cocycle, Subgroup.coe_mul]
  rw [mul_inv_rev, mul_smul]
  group

theorem cocycle_one (c : G ⧸ H) : cocycle H 1 c = 1 := by
  apply Subtype.ext
  simp [cocycle]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (π : H →* (E ≃ₗᵢ[ℝ] E))

def inducedAction (g : G) (F : PiLp 2 (fun _ : G ⧸ H => E)) : PiLp 2 (fun _ : G ⧸ H => E) :=
  WithLp.toLp 2 (fun c => π (cocycle H g c) (F (g⁻¹ • c)))

theorem inducedAction_apply (g : G) (F : PiLp 2 (fun _ : G ⧸ H => E)) (c : G ⧸ H) :
    inducedAction H π g F c = π (cocycle H g c) (F (g⁻¹ • c)) :=
  rfl

theorem inducedAction_mul (g₁ g₂ : G) (F : PiLp 2 (fun _ : G ⧸ H => E)) :
    inducedAction H π (g₁ * g₂) F = inducedAction H π g₁ (inducedAction H π g₂ F) := by
  refine PiLp.ext fun c => ?_
  rw [inducedAction_apply, inducedAction_apply, inducedAction_apply, cocycle_mul, map_mul,
    mul_inv_rev, mul_smul]
  rfl

theorem inducedAction_one (F : PiLp 2 (fun _ : G ⧸ H => E)) : inducedAction H π 1 F = F := by
  refine PiLp.ext fun c => ?_
  rw [inducedAction_apply, cocycle_one, map_one, inv_one, one_smul]
  rfl

theorem inducedAction_add (g : G) (F F' : PiLp 2 (fun _ : G ⧸ H => E)) :
    inducedAction H π g (F + F') = inducedAction H π g F + inducedAction H π g F' := by
  refine PiLp.ext fun c => ?_
  rw [PiLp.add_apply, inducedAction_apply, inducedAction_apply, inducedAction_apply,
    PiLp.add_apply, map_add]

theorem inducedAction_smul (g : G) (r : ℝ) (F : PiLp 2 (fun _ : G ⧸ H => E)) :
    inducedAction H π g (r • F) = r • inducedAction H π g F := by
  refine PiLp.ext fun c => ?_
  rw [PiLp.smul_apply, inducedAction_apply, inducedAction_apply, PiLp.smul_apply, map_smul]

theorem norm_inducedAction [Fintype (G ⧸ H)] (g : G) (F : PiLp 2 (fun _ : G ⧸ H => E)) :
    ‖inducedAction H π g F‖ = ‖F‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp only [inducedAction_apply, LinearIsometryEquiv.norm_map]
  exact Fintype.sum_equiv (MulAction.toPerm g⁻¹) _ _ (fun c => rfl)

def inducedRepresentation [Fintype (G ⧸ H)] :
    G →* (PiLp 2 (fun _ : G ⧸ H => E) ≃ₗᵢ[ℝ] PiLp 2 (fun _ : G ⧸ H => E)) where
  toFun g :=
    { toFun := inducedAction H π g
      invFun := inducedAction H π g⁻¹
      left_inv := fun F => by rw [← inducedAction_mul, inv_mul_cancel, inducedAction_one]
      right_inv := fun F => by rw [← inducedAction_mul, mul_inv_cancel, inducedAction_one]
      map_add' := inducedAction_add H π g
      map_smul' := inducedAction_smul H π g
      norm_map' := norm_inducedAction H π g }
  map_one' := LinearIsometryEquiv.ext fun F => inducedAction_one H π F
  map_mul' g₁ g₂ := LinearIsometryEquiv.ext fun F => inducedAction_mul H π g₁ g₂ F

theorem inducedRepresentation_apply [Fintype (G ⧸ H)] (g : G) (F : PiLp 2 (fun _ : G ⧸ H => E))
    (c : G ⧸ H) : inducedRepresentation H π g F c = π (cocycle H g c) (F (g⁻¹ • c)) :=
  rfl

theorem hasKazhdanPropertyT_of_finiteIndex (hG : HasKazhdanPropertyT.{0, 0} G)
    [H.FiniteIndex] : HasKazhdanPropertyT.{0, 0} H := by
  classical
  have : Fintype (G ⧸ H) := Fintype.ofFinite _
  obtain ⟨Q, ε, hε, hQ⟩ := hG
  refine ⟨(Q ×ˢ Finset.univ).image (fun x : G × (G ⧸ H) => cocycle H x.1 x.2), ε, hε, ?_⟩
  intro E _ _ _ π ξ hξ hnear
  have hn : (0 : ℝ) < Fintype.card (G ⧸ H) := Nat.cast_pos.mpr Fintype.card_pos
  set a : ℝ := (Real.sqrt (Fintype.card (G ⧸ H)))⁻¹ with ha_def
  have ha : (Fintype.card (G ⧸ H) : ℝ) * a ^ 2 = 1 := by
    rw [ha_def, inv_pow, Real.sq_sqrt hn.le]
    field_simp
  have ha0 : a ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hn).ne'
  let F₀ : PiLp 2 (fun _ : G ⧸ H => E) := WithLp.toLp 2 (fun _ => a • ξ)
  have hF₀ : ‖F₀‖ = 1 := by
    refine (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp ?_
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [F₀, norm_smul, hξ, mul_one, Real.norm_eq_abs, sq_abs,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_pow]
    exact ha
  have hnear' : ∀ q ∈ Q, ‖inducedRepresentation H π q F₀ - F₀‖ < ε := by
    intro q hq
    have hsq : ‖inducedRepresentation H π q F₀ - F₀‖ ^ 2 < ε ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hterm : ∀ c : G ⧸ H, ‖(inducedRepresentation H π q F₀ - F₀) c‖ ^ 2 < a ^ 2 * ε ^ 2 := by
        intro c
        have hmem : cocycle H q c ∈
            (Q ×ˢ Finset.univ).image (fun x : G × (G ⧸ H) => cocycle H x.1 x.2) :=
          Finset.mem_image.mpr ⟨(q, c), Finset.mem_product.mpr ⟨hq, Finset.mem_univ _⟩, rfl⟩
        have hlt := hnear _ hmem
        have heq : (inducedRepresentation H π q F₀ - F₀) c =
            a • (π (cocycle H q c) ξ - ξ) := by
          rw [PiLp.sub_apply, inducedRepresentation_apply]
          simp only [F₀, map_smul, smul_sub]
        rw [heq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        have h0 := norm_nonneg (π (cocycle H q c) ξ - ξ)
        have ha2 : 0 < a ^ 2 := by positivity
        have hsq' : ‖π (cocycle H q c) ξ - ξ‖ ^ 2 < ε ^ 2 := by nlinarith
        exact mul_lt_mul_of_pos_left hsq' ha2
      calc ∑ c, ‖(inducedRepresentation H π q F₀ - F₀) c‖ ^ 2
          < ∑ _c : G ⧸ H, a ^ 2 * ε ^ 2 :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun c _ => hterm c)
        _ = ε ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, ha, one_mul]
    have h0 := norm_nonneg (inducedRepresentation H π q F₀ - F₀)
    nlinarith
  obtain ⟨y, hy, hinv⟩ := hQ _ (inducedRepresentation H π) F₀ hF₀ hnear'
  set c₀ : G ⧸ H := ((1 : G) : G ⧸ H) with hc₀
  obtain ⟨s, hs⟩ : ∃ s : G, Quotient.out c₀ = s := ⟨_, rfl⟩
  have hsH : s ∈ H := by
    have h1 : ((s : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := by
      rw [← hs]
      exact QuotientGroup.out_eq' _
    have h2 := QuotientGroup.eq.mp h1
    rw [mul_one] at h2
    exact inv_mem_iff.mp h2
  have hy0 : y c₀ ≠ 0 := by
    intro h0
    apply hy
    refine PiLp.ext fun c => ?_
    have h1 := congrArg (fun F => F c) (hinv (Quotient.out c))
    simp only [inducedRepresentation_apply] at h1
    have h2 : (Quotient.out c)⁻¹ • c = c₀ := by
      have h3 : ((Quotient.out c : G) : G ⧸ H) = c := QuotientGroup.out_eq' c
      calc (Quotient.out c)⁻¹ • c = (Quotient.out c)⁻¹ • ((Quotient.out c : G) : G ⧸ H) := by
            rw [h3]
        _ = c₀ := by
          show (((Quotient.out c)⁻¹ * Quotient.out c : G) : G ⧸ H) = c₀
          rw [inv_mul_cancel]
    rw [h2, h0, map_zero] at h1
    rw [← h1]
    rfl
  refine ⟨y c₀, hy0, fun h' => ?_⟩
  obtain ⟨h, hh⟩ : ∃ h : G, h = s * h' * s⁻¹ := ⟨_, rfl⟩
  have hhH : h ∈ H := by
    rw [hh]
    exact H.mul_mem (H.mul_mem hsH h'.2) (H.inv_mem hsH)
  have hfix : h⁻¹ • c₀ = c₀ := by
    show ((h⁻¹ * 1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H)
    apply QuotientGroup.eq.mpr
    simpa using hhH
  have hcoc : cocycle H h c₀ = h' := by
    apply Subtype.ext
    simp only [cocycle, hfix, hs]
    rw [hh]
    group
  have h1 := congrArg (fun F => F c₀) (hinv h)
  simp only [inducedRepresentation_apply] at h1
  rw [hfix, hcoc] at h1
  exact h1

end

end B0080
