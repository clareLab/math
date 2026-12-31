module

public import B0198.Corollaries
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.FieldTheory.Galois.Profinite

@[expose] public section

noncomputable section

namespace B0198.Criteria

open B0198.Arithmetic B0198.Twists NumberField Topology Filter

variable {m : ℕ}

theorem mem_integralPoints_iff (x : Space m) : x ∈ integralPoints m ↔ ‖x‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).symm

theorem norm_two_pow (k : ℕ) : ‖(2 : ℚ_[2]) ^ k‖ = (2 : ℝ)⁻¹ ^ k := by
  have h := Padic.norm_p (p := 2)
  simp only [Nat.cast_ofNat] at h
  rw [norm_pow, h]

section Lattice

variable {T : Set (Space m)}

theorem bounded_of_lattice (h : ∃ M : Space m ≃ₗ[ℚ_[2]] Space m, T = M '' integralPoints m) :
    ∃ c : ℝ, ∀ t ∈ T, ‖t‖ ≤ c := by
  obtain ⟨M, rfl⟩ := h
  refine ⟨‖LinearMap.toContinuousLinearMap M.toLinearMap‖, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  calc ‖M x‖ = ‖LinearMap.toContinuousLinearMap M.toLinearMap x‖ := rfl
    _ ≤ ‖LinearMap.toContinuousLinearMap M.toLinearMap‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _) ((mem_integralPoints_iff x).1 hx)

theorem smul_mem_of_lattice (h : ∃ M : Space m ≃ₗ[ℚ_[2]] Space m, T = M '' integralPoints m)
    {q : ℚ_[2]} (hq : ‖q‖ ≤ 1) {t : Space m} (ht : t ∈ T) : q • t ∈ T := by
  obtain ⟨M, rfl⟩ := h
  obtain ⟨x, hx, rfl⟩ := ht
  refine ⟨q • x, fun i => ?_, by simp⟩
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
  calc ‖q‖ * ‖x i‖ ≤ 1 * 1 := mul_le_mul hq (hx i) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem absorbing_of_lattice (h : ∃ M : Space m ≃ₗ[ℚ_[2]] Space m, T = M '' integralPoints m) :
    ∃ k : ℕ, ∀ x : Space m, ‖x‖ ≤ 1 → (2 : ℚ_[2]) ^ k • x ∈ T := by
  obtain ⟨M, rfl⟩ := h
  set N := LinearMap.toContinuousLinearMap M.symm.toLinearMap
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ‖N‖ (by norm_num : (1 : ℝ) < 2)
  refine ⟨k, fun x hx => ⟨(2 : ℚ_[2]) ^ k • M.symm x, ?_, by simp⟩⟩
  rw [mem_integralPoints_iff, norm_smul, norm_two_pow]
  have h1 : ‖M.symm x‖ ≤ ‖N‖ := by
    calc ‖M.symm x‖ = ‖N x‖ := rfl
      _ ≤ ‖N‖ * ‖x‖ := N.le_opNorm x
      _ ≤ ‖N‖ := mul_le_of_le_one_right (norm_nonneg _) hx
  calc (2 : ℝ)⁻¹ ^ k * ‖M.symm x‖ ≤ (2 : ℝ)⁻¹ ^ k * 2 ^ k := by gcongr; linarith
    _ = 1 := by rw [← mul_pow]; norm_num

theorem mem_nhds_of_lattice {T : AddSubgroup (Space m)}
    (h : ∃ M : Space m ≃ₗ[ℚ_[2]] Space m, (T : Set (Space m)) = M '' integralPoints m) :
    (T : Set (Space m)) ∈ 𝓝 0 := by
  obtain ⟨k, hk⟩ := absorbing_of_lattice h
  refine Filter.mem_of_superset
    (Metric.closedBall_mem_nhds 0 (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k)) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  have e : (2 : ℚ_[2]) ^ k • (((2 : ℚ_[2]) ^ k)⁻¹ • x) = x := by
    rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero), one_smul]
  rw [← e]
  apply hk
  rw [norm_smul, norm_inv, norm_two_pow]
  calc ((2 : ℝ)⁻¹ ^ k)⁻¹ * ‖x‖ ≤ ((2 : ℝ)⁻¹ ^ k)⁻¹ * (2 : ℝ)⁻¹ ^ k := by gcongr
    _ = 1 := inv_mul_cancel₀ (by positivity)

theorem isOpen_of_lattice {T : AddSubgroup (Space m)}
    (h : ∃ M : Space m ≃ₗ[ℚ_[2]] Space m, (T : Set (Space m)) = M '' integralPoints m) :
    IsOpen (T : Set (Space m)) :=
  T.isOpen_of_mem_nhds (mem_nhds_of_lattice h)

theorem isClosed_of_lattice {T : AddSubgroup (Space m)}
    (h : ∃ M : Space m ≃ₗ[ℚ_[2]] Space m, (T : Set (Space m)) = M '' integralPoints m) :
    IsClosed (T : Set (Space m)) :=
  T.isClosed_of_isOpen (isOpen_of_lattice h)

end Lattice

theorem isLocallyConstant_mk {V : Type} [AddCommGroup V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] {T : AddSubgroup V} (hT : IsOpen (T : Set V)) {X : Type}
    [TopologicalSpace X] {u : X → V} (hu : Continuous u) :
    IsLocallyConstant fun x => (u x : V ⧸ T) := by
  have hmk : IsLocallyConstant (QuotientAddGroup.mk : V → V ⧸ T) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have hev : ∀ᶠ y in 𝓝 x, y - x ∈ T :=
      (continuous_sub_right x).continuousAt.preimage_mem_nhds
        (by simpa using hT.mem_nhds T.zero_mem)
    filter_upwards [hev] with y hy
    rw [QuotientAddGroup.eq]
    have := T.neg_mem hy
    convert this using 1
    abel
  exact hmk.comp_continuous hu

section Twist

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
  {n : ℕ}

open scoped Classical in
theorem twist_quadraticCharacter (ρ : Representation ℚ_[2] Gal(L/F) (Space n))
    (a : SquareClass F) (g : Gal(L/F)) :
    twist ρ (quadraticCharacter L a) g =
      (if g (squareRoot L a) = squareRoot L a then (1 : ℚ_[2]) else -1) • ρ g := by
  unfold twist
  change (((if g (squareRoot L a) = squareRoot L a then 1 else -1 : ℤˣ) : ℤ) : ℚ_[2]) • ρ g = _
  split_ifs <;> simp

open scoped Classical in
omit [NumberField F] in
theorem continuous_sign (a : SquareClass F) :
    Continuous fun g : Gal(L/F) =>
      if g (squareRoot L a) = squareRoot L a then (1 : ℚ_[2]) else -1 := by
  set z := squareRoot L a
  have hopen :
      IsOpen ((MulAction.stabilizer Gal(L/F) z : Subgroup Gal(L/F)) : Set Gal(L/F)) := by
    apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
    apply (krullTopology_mem_nhds_one_iff F L _).mpr
    refine ⟨IntermediateField.adjoin F {z},
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := F) z),
      fun g hg => ?_⟩
    have := (IntermediateField.mem_fixingSubgroup_iff _ g).mp hg z
      (IntermediateField.mem_adjoin_simple_self F z)
    exact MulAction.mem_stabilizer_iff.mpr this
  apply IsLocallyConstant.continuous
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have ev : ∀ᶠ g' in 𝓝 g, g⁻¹ * g' ∈ MulAction.stabilizer Gal(L/F) z :=
    Filter.Tendsto.eventually ((continuous_const.mul continuous_id).tendsto g)
      (hopen.mem_nhds (by simp))
  filter_upwards [ev] with g' hg'
  have e : g' z = g z := by
    have h := MulAction.mem_stabilizer_iff.mp hg'
    rw [mul_smul, inv_smul_eq_iff] at h
    simpa [AlgEquiv.smul_def] using h
  simp [e]

theorem continuous_twist (ρ : Representation ℚ_[2] Gal(L/F) (Space n))
    (cont : Continuous fun p : Gal(L/F) × Space n => ρ p.1 p.2) (a : SquareClass F)
    (x : Space n) : Continuous fun g => twist ρ (quadraticCharacter L a) g x := by
  have h := (continuous_sign (L := L) a).smul
    (cont.comp (continuous_id.prodMk (continuous_const : Continuous fun _ : Gal(L/F) => x)))
  convert h using 1
  funext g
  rw [twist_quadraticCharacter]
  rfl

omit [NumberField F] [IsAlgClosure F L] in
theorem twist_mul (ρ : Representation ℚ_[2] Gal(L/F) (Space n)) (χ : Gal(L/F) →* ℤˣ)
    (g h : Gal(L/F)) (x : Space n) : twist ρ χ (g * h) x = twist ρ χ g (twist ρ χ h x) := by
  simp only [twist, LinearMap.smul_apply, map_mul, Units.val_mul, Int.cast_mul, mul_smul,
    map_smul, Module.End.mul_eq_comp, LinearMap.comp_apply]
  exact smul_comm _ _ _

omit [NumberField F] [IsAlgClosure F L] in
theorem twist_mem {ρ : Representation ℚ_[2] Gal(L/F) (Space n)} {T : Set (Space n)}
    (hT : IsStableLattice ρ T) (χ : Gal(L/F) →* ℤˣ) (g : Gal(L/F)) {t : Space n}
    (ht : t ∈ T) : twist ρ χ g t ∈ T :=
  smul_mem_of_lattice hT.1 (Padic.norm_int_le_one _) (hT.2 g t ht)

end Twist

end B0198.Criteria
