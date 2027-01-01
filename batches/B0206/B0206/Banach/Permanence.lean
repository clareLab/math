module

public import B0206.Banach.LpNorm
public import B0206.Defs.Banach
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

namespace B0206.Banach

open Finset Matrix

theorem sum_one_smul {B : Type*} [AddCommGroup B] [Module ℝ B] {n : ℕ} (w : Fin n → B)
    (i : Fin n) : ∑ j, (1 : Matrix (Fin n) (Fin n) ℝ) i j • w j = w i := by
  simp [Matrix.one_apply]

theorem transpose_mem_orthogonalGroup {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) : Uᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
  (Matrix.mem_orthogonalGroup_iff' _ _).2 (by
    rw [Matrix.transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff _ _).1 hU)

section Pairing

variable {A B : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]

theorem transpose_pairing_bound (P : A →ₗ[ℝ] B →ₗ[ℝ] ℝ) (nA : A → ℝ) (nB : B → ℝ)
    (hnA : ∀ a, 0 ≤ nA a) (hnB : ∀ b, 0 ≤ nB b) (hsmul : ∀ (c : ℝ) b, nB (c • b) = |c| * nB b)
    (hP : ∀ a b, P a b ≤ nA a * nB b) (hnorm : ∀ a, ∃ b, nB b ≤ 1 ∧ P a b = nA a)
    {r s : ℝ} (hr : 1 < r) (hs : 1 < s) {m n : ℕ} (T : Matrix (Fin n) (Fin m) ℝ) {C : ℝ}
    (hC : 0 ≤ C)
    (hT : ∀ w : Fin n → B, (∑ j, nB (∑ i, T i j • w i) ^ conj r) ^ (1 / conj r) ≤
      C * (∑ i, nB (w i) ^ conj s) ^ (1 / conj s))
    (ξ : Fin m → A) :
    (∑ i, nA (∑ j, T i j • ξ j) ^ s) ^ (1 / s) ≤ C * (∑ j, nA (ξ j) ^ r) ^ (1 / r) := by
  have hq0 : 0 < conj s := by linarith [one_lt_conj hs]
  obtain ⟨β, hβ, hβeq⟩ := exists_dual_lpNormFin hs (fun i => nA (∑ j, T i j • ξ j))
  choose b hb1 hb2 using fun i => hnorm (∑ j, T i j • ξ j)
  have hsum : ∑ i, nA (∑ j, T i j • ξ j) * β i =
      ∑ j, P (ξ j) (∑ i, T i j • (β i • b i)) := by
    calc ∑ i, nA (∑ j, T i j • ξ j) * β i = ∑ i, P (∑ j, T i j • ξ j) (β i • b i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, hb2 i, smul_eq_mul, mul_comm]
      _ = ∑ i, ∑ j, T i j * P (ξ j) (β i • b i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_sum, LinearMap.sum_apply]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul P (T i j) (ξ j), LinearMap.smul_apply, smul_eq_mul]
      _ = ∑ j, ∑ i, T i j * P (ξ j) (β i • b i) := Finset.sum_comm
      _ = ∑ j, P (ξ j) (∑ i, T i j • (β i • b i)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul (P (ξ j)) (T i j) (β i • b i), smul_eq_mul]
  have hw : ∀ i, nB (β i • b i) ≤ |β i| := fun i => by
    rw [hsmul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hb1 i)
  calc (∑ i, nA (∑ j, T i j • ξ j) ^ s) ^ (1 / s)
      = lpNormFin s (fun i => nA (∑ j, T i j • ξ j)) :=
        (lpNormFin_of_nonneg fun i => hnA _).symm
    _ = ∑ j, P (ξ j) (∑ i, T i j • (β i • b i)) := by rw [← hβeq, hsum]
    _ ≤ ∑ j, nA (ξ j) * nB (∑ i, T i j • (β i • b i)) :=
        Finset.sum_le_sum fun j _ => hP _ _
    _ ≤ lpNormFin r (fun j => nA (ξ j)) *
          lpNormFin (conj r) (fun j => nB (∑ i, T i j • (β i • b i))) := sum_mul_le hr _ _
    _ ≤ lpNormFin r (fun j => nA (ξ j)) * (C * lpNormFin (conj s) β) := by
        apply mul_le_mul_of_nonneg_left _ (lpNormFin_nonneg _ _)
        rw [lpNormFin_of_nonneg fun j => hnB _]
        refine (hT fun i => β i • b i).trans ?_
        apply mul_le_mul_of_nonneg_left _ hC
        rw [← lpNormFin_of_nonneg fun i => hnB _]
        exact lpNormFin_le_of_abs_le hq0.le fun i => by
          rw [abs_of_nonneg (hnB _)]
          exact hw i
    _ ≤ lpNormFin r (fun j => nA (ξ j)) * (C * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hβ hC) (lpNormFin_nonneg _ _)
    _ = C * (∑ j, nA (ξ j) ^ r) ^ (1 / r) := by
        rw [lpNormFin_of_nonneg fun j => hnA _]
        ring

theorem matrixBoundFun_of_pairing (P : A →ₗ[ℝ] B →ₗ[ℝ] ℝ) (nA : A → ℝ) (nB : B → ℝ)
    (hnA : ∀ a, 0 ≤ nA a) (hnB : ∀ b, 0 ≤ nB b) (hsmul : ∀ (c : ℝ) b, nB (c • b) = |c| * nB b)
    (hP : ∀ a b, P a b ≤ nA a * nB b) (hnorm : ∀ a, ∃ b, nB b ≤ 1 ∧ P a b = nA a)
    {r s K : ℝ} (hr : 1 < r) (hs : 1 < s) (hB : MatrixBoundFun nB (conj s) (conj r) K) :
    MatrixBoundFun nA r s K := by
  intro m n T c hT ξ
  have hs0 : 0 < s := by linarith
  have hr0 : 0 < r := by linarith
  have hnA0 : nA 0 = 0 := by
    obtain ⟨b, -, hb⟩ := hnorm 0
    rw [← hb, map_zero, LinearMap.zero_apply]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have h0 : (∑ j : Fin 0, nA (ξ j) ^ r) ^ (1 / r) = 0 := by
      rw [Finset.univ_eq_empty, Finset.sum_empty, Real.zero_rpow (one_div_pos.2 hr0).ne']
    rw [h0, mul_zero]
    exact (rpow_sum_rpow_eq_zero hs0 fun i => by simp [hnA0]).le
  have hc : 0 ≤ c := MatrixNormLE.nonneg hr0 hT hm
  rcases le_or_gt 0 K with hK | hK
  · exact transpose_pairing_bound P nA nB hnA hnB hsmul hP hnorm hr hs T (mul_nonneg hK hc)
      (fun w => by
        simpa only [Matrix.transpose_apply] using
          hB n m Tᵀ c (MatrixNormLE.transpose hr hs hT hc) w) ξ
  have hq0 : 0 < conj s := by linarith [one_lt_conj hs]
  have hq'0 : 0 < conj r := by linarith [one_lt_conj hr]
  have hnB0 : nB 0 = 0 := by simpa using hsmul 0 0
  have hB0 : ∀ b, nB b = 0 := by
    intro b
    have hZ : MatrixNormLE (conj s) (conj r) (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 := by
      intro α
      rw [Matrix.zero_mulVec, lpNormFin_zero hq'0, one_mul]
      exact lpNormFin_nonneg _ _
    have h1 := hB 1 1 0 1 hZ (fun _ => b)
    simp only [Matrix.zero_apply, zero_smul, Finset.sum_const_zero, Fin.sum_univ_one,
      mul_one] at h1
    rw [hnB0, Real.zero_rpow hq'0.ne', Real.zero_rpow (one_div_pos.2 hq'0).ne',
      ← Real.rpow_mul (hnB b), mul_one_div_cancel hq0.ne', Real.rpow_one] at h1
    have := hnB b
    exact le_antisymm (by nlinarith) this
  have hA0 : ∀ a, nA a = 0 := fun a => by
    obtain ⟨b, -, hb⟩ := hnorm a
    have h := hP a b
    rw [hb, hB0, mul_zero] at h
    exact le_antisymm h (hnA a)
  rw [rpow_sum_rpow_eq_zero hs0 fun i => hA0 _, rpow_sum_rpow_eq_zero hr0 fun j => hA0 _,
    mul_zero]

theorem orthoBoundFun_of_pairing (P : A →ₗ[ℝ] B →ₗ[ℝ] ℝ) (nA : A → ℝ) (nB : B → ℝ)
    (hnA : ∀ a, 0 ≤ nA a) (hnB : ∀ b, 0 ≤ nB b) (hsmul : ∀ (c : ℝ) b, nB (c • b) = |c| * nB b)
    (hP : ∀ a b, P a b ≤ nA a * nB b) (hnorm : ∀ a, ∃ b, nB b ≤ 1 ∧ P a b = nA a)
    {n : ℕ} {K : ℝ} (hB : OrthoBoundFun nB n K) : OrthoBoundFun nA n K := by
  intro U hU ξ
  have h2 : conj 2 = 2 := by norm_num [conj]
  rcases le_or_gt 0 K with hK | hK
  · have h := transpose_pairing_bound P nA nB hnA hnB hsmul hP hnorm one_lt_two one_lt_two U hK
      (fun w => by
        rw [h2]
        simpa only [Matrix.transpose_apply, Real.rpow_two] using
          hB Uᵀ (transpose_mem_orthogonalGroup hU) w) ξ
    simpa only [Real.rpow_two] using h
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp
  have hB0 : ∀ b, nB b = 0 := by
    intro b
    have h1 := hB 1 (one_mem _) (fun _ => b)
    simp only [sum_one_smul] at h1
    have hX : 0 ≤ (∑ _i : Fin n, nB b ^ 2) ^ (1 / 2 : ℝ) :=
      Real.rpow_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) _
    have hX0 : (∑ _i : Fin n, nB b ^ 2) ^ (1 / 2 : ℝ) = 0 := le_antisymm (by nlinarith) hX
    rw [Real.rpow_eq_zero (Finset.sum_nonneg fun i _ => sq_nonneg _) (by norm_num),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hX0
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have := (mul_eq_zero.1 hX0).resolve_left hn'
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  have hA0 : ∀ a, nA a = 0 := fun a => by
    obtain ⟨b, -, hb⟩ := hnorm a
    have h := hP a b
    rw [hb, hB0, mul_zero] at h
    exact le_antisymm h (hnA a)
  rw [sqrt_sum_sq_eq_zero fun i => hA0 _, sqrt_sum_sq_eq_zero fun j => hA0 _, mul_zero]

end Pairing

theorem matrixBoundFun_comp {W Z : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup Z]
    [Module ℝ Z] (f : W →ₗ[ℝ] Z) (nW : W → ℝ) (nZ : Z → ℝ) (hf : ∀ w, nZ (f w) = nW w)
    {r s K : ℝ} (h : MatrixBoundFun nZ r s K) : MatrixBoundFun nW r s K := by
  intro m n T c hT x
  have := h m n T c hT (fun j => f (x j))
  have e : ∀ i, ∑ j, T i j • f (x j) = f (∑ j, T i j • x j) := fun i => by
    simp [map_sum, map_smul]
  simp only [e, hf] at this
  exact this

theorem orthoBoundFun_comp {W Z : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup Z]
    [Module ℝ Z] (f : W →ₗ[ℝ] Z) (nW : W → ℝ) (nZ : Z → ℝ) (hf : ∀ w, nZ (f w) = nW w)
    {n : ℕ} {K : ℝ} (h : OrthoBoundFun nZ n K) : OrthoBoundFun nW n K := by
  intro U hU x
  have := h U hU (fun j => f (x j))
  have e : ∀ i, ∑ j, U i j • f (x j) = f (∑ j, U i j • x j) := fun i => by
    simp [map_sum, map_smul]
  simp only [e, hf] at this
  exact this

section StrongDual

variable (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z]

noncomputable def dualPairing : StrongDual ℝ Z →ₗ[ℝ] Z →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun ξ z => ξ z) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun ξ _ _ => map_add ξ _ _) (fun _ ξ _ => map_smul ξ _ _)

theorem dualPairing_apply (ξ : StrongDual ℝ Z) (z : Z) : dualPairing Z ξ z = ξ z := rfl

variable {Z}

theorem exists_norm_eq_apply [FiniteDimensional ℝ Z] (ξ : StrongDual ℝ Z) :
    ∃ z : Z, ‖z‖ ≤ 1 ∧ ξ z = ‖ξ‖ := by
  obtain ⟨z, hz, hmax⟩ := (ProperSpace.isCompact_closedBall (0 : Z) 1).exists_isMaxOn
    (Metric.nonempty_closedBall.2 zero_le_one) ξ.continuous.continuousOn
  have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
  have hle : ∀ y : Z, ‖y‖ ≤ 1 → ξ y ≤ ξ z := fun y hy => hmax (mem_closedBall_zero_iff.2 hy)
  have h0 : 0 ≤ ξ z := by simpa using hle 0 (by simp)
  have hnorm : ‖ξ‖ ≤ ξ z := by
    refine ξ.opNorm_le_bound h0 fun y => ?_
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
    have hu : ‖‖y‖⁻¹ • y‖ ≤ 1 := le_of_eq (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy0.ne'])
    have h1 := hle _ hu
    have h2 := hle _ (by rwa [norm_neg] : ‖-(‖y‖⁻¹ • y)‖ ≤ 1)
    rw [map_neg, map_smul, smul_eq_mul] at h2
    rw [map_smul, smul_eq_mul] at h1
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · have : -(ξ z) ≤ ‖y‖⁻¹ * ξ y := by linarith
      have := mul_le_mul_of_nonneg_left this hy0.le
      rw [← mul_assoc, mul_inv_cancel₀ hy0.ne', one_mul] at this
      linarith
    · have := mul_le_mul_of_nonneg_left h1 hy0.le
      rw [← mul_assoc, mul_inv_cancel₀ hy0.ne', one_mul] at this
      linarith
  refine ⟨z, hz1, le_antisymm ?_ hnorm⟩
  calc ξ z ≤ ‖ξ z‖ := le_abs_self _
    _ ≤ ‖ξ‖ * ‖z‖ := ξ.le_opNorm z
    _ ≤ ‖ξ‖ * 1 := mul_le_mul_of_nonneg_left hz1 (norm_nonneg _)
    _ = ‖ξ‖ := mul_one _

theorem norm_smul_eq_abs_mul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (c : ℝ)
    (x : X) : ‖c • x‖ = |c| * ‖x‖ := by
  rw [norm_smul, Real.norm_eq_abs]

theorem dualPairing_le (ξ : StrongDual ℝ Z) (z : Z) : dualPairing Z ξ z ≤ ‖ξ‖ * ‖z‖ :=
  (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact ξ.le_opNorm z)

theorem matrixBound_strongDual [FiniteDimensional ℝ Z] {r s K : ℝ} (hr : 1 < r) (hs : 1 < s)
    (h : MatrixBound Z (conj s) (conj r) K) : MatrixBound (StrongDual ℝ Z) r s K :=
  matrixBoundFun_of_pairing (dualPairing Z) (fun ξ => ‖ξ‖) (fun z => ‖z‖) (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _) norm_smul_eq_abs_mul dualPairing_le exists_norm_eq_apply hr hs h

theorem orthoBound_strongDual_iff [FiniteDimensional ℝ Z] {n : ℕ} {K : ℝ} :
    OrthoBound Z n K ↔ OrthoBound (StrongDual ℝ Z) n K := by
  constructor
  · intro h
    exact orthoBoundFun_of_pairing (dualPairing Z) (fun ξ => ‖ξ‖) (fun z => ‖z‖)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) norm_smul_eq_abs_mul dualPairing_le
      exists_norm_eq_apply h
  · intro h
    refine orthoBoundFun_of_pairing (dualPairing Z).flip (fun z => ‖z‖) (fun ξ => ‖ξ‖)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) norm_smul_eq_abs_mul
      (fun z ξ => by rw [mul_comm]; exact dualPairing_le ξ z) (fun z => ?_) h
    obtain ⟨g, hg, hgz⟩ := exists_dual_vector'' ℝ z
    exact ⟨g, hg, by show g z = ‖z‖; simpa using hgz⟩

end StrongDual

section NormFun

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

noncomputable abbrev normedAddCommGroupOfNormFun {N : V → ℝ} (hN : IsNormFun N) :
    NormedAddCommGroup V :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := N
      map_zero' := by simpa using hN.smul 0 0
      add_le' := hN.add_le
      neg' := fun f => by simpa using hN.smul (-1) f
      eq_zero_of_map_eq_zero' := hN.eq_zero }

noncomputable abbrev normedSpaceOfNormFun {N : V → ℝ} (hN : IsNormFun N) :
    @NormedSpace ℝ V _ (normedAddCommGroupOfNormFun hN).toSeminormedAddCommGroup :=
  @NormedSpace.mk ℝ V _ (normedAddCommGroupOfNormFun hN).toSeminormedAddCommGroup inferInstance
    (fun a f => (hN.smul a f).le)

theorem normFun_zero {N : V → ℝ} (hN : IsNormFun N) : N 0 = 0 := by
  simpa using hN.smul 0 0

variable [FiniteDimensional ℝ V]

theorem dualOf_attained {N : V → ℝ} (hN : IsNormFun N) (μ : Module.Dual ℝ V) :
    ∃ f, N f ≤ 1 ∧ μ f = dualOf N μ ∧ ∀ g, N g ≤ 1 → μ g ≤ μ f := by
  let := normedAddCommGroupOfNormFun hN
  let := normedSpaceOfNormFun hN
  obtain ⟨f, hf, hmax⟩ := (ProperSpace.isCompact_closedBall (0 : V) 1).exists_isMaxOn
    (Metric.nonempty_closedBall.2 zero_le_one)
    (LinearMap.continuous_of_finiteDimensional μ).continuousOn
  have hf' : N f ≤ 1 := mem_closedBall_zero_iff.1 hf
  have hball : ∀ g, N g ≤ 1 → μ g ≤ μ f := fun g hg => hmax (mem_closedBall_zero_iff.2 hg)
  refine ⟨f, hf', ?_, hball⟩
  unfold dualOf
  refine (IsGreatest.csSup_eq (s := (fun f => μ f) '' {f | N f ≤ 1}) ⟨⟨f, hf', rfl⟩, ?_⟩).symm
  rintro y ⟨g, hg, rfl⟩
  exact hball g hg

theorem le_dualOf {N : V → ℝ} (hN : IsNormFun N) (μ : Module.Dual ℝ V) {g : V}
    (hg : N g ≤ 1) : μ g ≤ dualOf N μ := by
  obtain ⟨f, -, hf, hmax⟩ := dualOf_attained hN μ
  exact (hmax g hg).trans hf.le

theorem dualOf_nonneg {N : V → ℝ} (hN : IsNormFun N) (μ : Module.Dual ℝ V) :
    0 ≤ dualOf N μ := by
  have := le_dualOf hN μ (g := 0) (by rw [normFun_zero hN]; exact zero_le_one)
  rwa [map_zero] at this

theorem apply_le_dualOf_mul {N : V → ℝ} (hN : IsNormFun N) (μ : Module.Dual ℝ V) (f : V) :
    μ f ≤ dualOf N μ * N f := by
  rcases (hN.nonneg f).eq_or_lt with h | h
  · rw [hN.eq_zero f h.symm, map_zero, normFun_zero hN, mul_zero]
  have h1 : N ((N f)⁻¹ • f) ≤ 1 := le_of_eq (by
    rw [hN.smul, abs_of_pos (inv_pos.2 h), inv_mul_cancel₀ h.ne'])
  have h2 := le_dualOf hN μ h1
  rw [map_smul, smul_eq_mul] at h2
  have := mul_le_mul_of_nonneg_left h2 h.le
  rwa [← mul_assoc, mul_inv_cancel₀ h.ne', one_mul, mul_comm] at this

theorem dualOf_smul_le {N : V → ℝ} (hN : IsNormFun N) (c : ℝ) (μ : Module.Dual ℝ V) :
    dualOf N (c • μ) ≤ |c| * dualOf N μ := by
  obtain ⟨f, hf, hfeq, -⟩ := dualOf_attained hN (c • μ)
  rw [← hfeq, LinearMap.smul_apply, smul_eq_mul]
  have h1 : μ f ≤ dualOf N μ := le_dualOf hN μ hf
  have h2 : -μ f ≤ dualOf N μ := by
    have := le_dualOf hN μ (g := -f) (by
      rw [show -f = (-1 : ℝ) • f by simp, hN.smul]
      simpa using hf)
    rwa [map_neg] at this
  calc c * μ f ≤ |c| * |μ f| := by
        rw [← abs_mul]
        exact le_abs_self _
    _ ≤ |c| * dualOf N μ := mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, h1⟩) (abs_nonneg _)

theorem dualOf_smul {N : V → ℝ} (hN : IsNormFun N) (c : ℝ) (μ : Module.Dual ℝ V) :
    dualOf N (c • μ) = |c| * dualOf N μ := by
  refine le_antisymm (dualOf_smul_le hN c μ) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simp [dualOf_nonneg hN]
  have := dualOf_smul_le hN c⁻¹ (c • μ)
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul, abs_inv] at this
  have hc' : 0 < |c| := abs_pos.2 hc
  have := mul_le_mul_of_nonneg_left this hc'.le
  rwa [← mul_assoc, mul_inv_cancel₀ hc'.ne', one_mul] at this

omit [FiniteDimensional ℝ V] in
theorem exists_dualOf_le_one {N : V → ℝ} (hN : IsNormFun N) (f : V) :
    ∃ μ : Module.Dual ℝ V, dualOf N μ ≤ 1 ∧ μ f = N f := by
  let := normedAddCommGroupOfNormFun hN
  let := normedSpaceOfNormFun hN
  obtain ⟨g, hg, hgf⟩ := exists_dual_vector'' ℝ f
  refine ⟨g.toLinearMap, ?_, by show g f = ‖f‖; simpa using hgf⟩
  unfold dualOf
  refine csSup_le ⟨0, 0, by rw [Set.mem_ofPred_eq, normFun_zero hN]; exact zero_le_one,
    map_zero _⟩ ?_
  rintro y ⟨x, hx, rfl⟩
  calc g.toLinearMap x = g x := rfl
    _ ≤ ‖g x‖ := le_abs_self _
    _ ≤ ‖g‖ * ‖x‖ := g.le_opNorm x
    _ ≤ 1 * 1 := mul_le_mul hg hx (norm_nonneg _) zero_le_one
    _ = 1 := mul_one 1

theorem matrixBoundFun_dualOf {N : V → ℝ} (hN : IsNormFun N) {r s K : ℝ} (hr : 1 < r)
    (hs : 1 < s) (h : MatrixBoundFun N (conj s) (conj r) K) : MatrixBoundFun (dualOf N) r s K :=
  matrixBoundFun_of_pairing LinearMap.id (dualOf N) N (dualOf_nonneg hN) hN.nonneg hN.smul
    (fun μ f => apply_le_dualOf_mul hN μ f)
    (fun μ => by
      obtain ⟨f, hf, hfeq, -⟩ := dualOf_attained hN μ
      exact ⟨f, hf, hfeq⟩) hr hs h

theorem orthoBoundFun_dualOf_iff {N : V → ℝ} (hN : IsNormFun N) {n : ℕ} {K : ℝ} :
    OrthoBoundFun N n K ↔ OrthoBoundFun (dualOf N) n K := by
  constructor
  · intro h
    exact orthoBoundFun_of_pairing LinearMap.id (dualOf N) N (dualOf_nonneg hN) hN.nonneg
      hN.smul (fun μ f => apply_le_dualOf_mul hN μ f)
      (fun μ => by
        obtain ⟨f, hf, hfeq, -⟩ := dualOf_attained hN μ
        exact ⟨f, hf, hfeq⟩) h
  · intro h
    exact orthoBoundFun_of_pairing (LinearMap.id : Module.Dual ℝ V →ₗ[ℝ] _).flip N (dualOf N)
      hN.nonneg (dualOf_nonneg hN) (dualOf_smul hN)
      (fun f μ => by rw [mul_comm]; exact apply_le_dualOf_mul hN μ f)
      (fun f => exists_dualOf_le_one hN f) h

end NormFun

section Quotient

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem quotNormOn_nonneg {N : V → ℝ} (hN : IsNormFun N) (Y Z : Submodule ℝ V)
    (x : Y ⧸ Z.comap Y.subtype) : 0 ≤ quotNormOn N Y Z x :=
  Real.iInf_nonneg fun _ => hN.nonneg _

theorem quotNormOn_le {N : V → ℝ} (hN : IsNormFun N) (Y Z : Submodule ℝ V) (y : Y) :
    quotNormOn N Y Z (Submodule.Quotient.mk y) ≤ N y := by
  unfold quotNormOn
  exact ciInf_le ⟨0, by rintro _ ⟨z, rfl⟩; exact hN.nonneg _⟩
    (⟨y, rfl⟩ : {y' : Y // Submodule.Quotient.mk y' =
      Submodule.Quotient.mk (p := Z.comap Y.subtype) y})

theorem exists_quotNormOn_eq [FiniteDimensional ℝ V] {N : V → ℝ} (hN : IsNormFun N)
    (Y Z : Submodule ℝ V) (x : Y ⧸ Z.comap Y.subtype) :
    ∃ y : Y, Submodule.Quotient.mk y = x ∧ N y = quotNormOn N Y Z x := by
  let := normedAddCommGroupOfNormFun hN
  let := normedSpaceOfNormFun hN
  obtain ⟨y₀, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hclosed : IsClosed ((Z.comap Y.subtype : Submodule ℝ Y) : Set Y) :=
    Submodule.isClosed_of_finiteDimensional _
  obtain ⟨z, hz, hzd⟩ := hclosed.exists_infDist_eq_dist ⟨0, Submodule.zero_mem _⟩ y₀
  have hmk : Submodule.Quotient.mk (p := Z.comap Y.subtype) (y₀ - z) =
      Submodule.Quotient.mk y₀ := by
    rw [Submodule.Quotient.eq]
    simpa using hz
  refine ⟨y₀ - z, hmk, le_antisymm ?_ ?_⟩
  swap
  · have h2 := quotNormOn_le hN Y Z (y₀ - z)
    rwa [hmk] at h2
  have : Nonempty {y : Y // Submodule.Quotient.mk (p := Z.comap Y.subtype) y =
      Submodule.Quotient.mk y₀} := ⟨⟨y₀, rfl⟩⟩
  unfold quotNormOn
  refine le_ciInf fun y' => ?_
  have hy' : y₀ - y'.1 ∈ Z.comap Y.subtype := (Submodule.Quotient.eq _).1 y'.2.symm
  have h1 := Metric.infDist_le_dist_of_mem (x := y₀) hy'
  rw [hzd, dist_eq_norm, dist_eq_norm, sub_sub_cancel] at h1
  exact h1

theorem matrixBoundFun_quotNormOn [FiniteDimensional ℝ V] {N : V → ℝ} (hN : IsNormFun N)
    (Y Z : Submodule ℝ V) {r s K : ℝ} (hs : 0 < s) (h : MatrixBoundFun N r s K) :
    MatrixBoundFun (quotNormOn N Y Z) r s K := by
  intro m n T c hT x
  choose y hy hyN using fun j => exists_quotNormOn_eq hN Y Z (x j)
  have hmk : ∀ i, (∑ j, T i j • x j) = Submodule.Quotient.mk (∑ j, T i j • y j) := fun i => by
    rw [← Submodule.mkQ_apply, map_sum]
    simp only [map_smul, Submodule.mkQ_apply, hy]
  calc (∑ i, quotNormOn N Y Z (∑ j, T i j • x j) ^ s) ^ (1 / s)
      ≤ (∑ i, N (∑ j, T i j • ((y j : Y) : V)) ^ s) ^ (1 / s) := by
        refine rpow_sum_rpow_le hs (fun i => quotNormOn_nonneg hN Y Z _) fun i => ?_
        rw [hmk i]
        refine (quotNormOn_le hN Y Z _).trans_eq ?_
        simp
    _ ≤ K * c * (∑ j, N ((y j : Y) : V) ^ r) ^ (1 / r) := h m n T c hT _
    _ = K * c * (∑ j, quotNormOn N Y Z (x j) ^ r) ^ (1 / r) := by simp only [hyN]

theorem orthoBoundFun_quotNormOn [FiniteDimensional ℝ V] {N : V → ℝ} (hN : IsNormFun N)
    (Y Z : Submodule ℝ V) {n : ℕ} {K : ℝ} (h : OrthoBoundFun N n K) :
    OrthoBoundFun (quotNormOn N Y Z) n K := by
  intro U hU x
  choose y hy hyN using fun j => exists_quotNormOn_eq hN Y Z (x j)
  have hmk : ∀ i, (∑ j, U i j • x j) = Submodule.Quotient.mk (∑ j, U i j • y j) := fun i => by
    rw [← Submodule.mkQ_apply, map_sum]
    simp only [map_smul, Submodule.mkQ_apply, hy]
  calc (∑ i, quotNormOn N Y Z (∑ j, U i j • x j) ^ 2) ^ (1 / 2 : ℝ)
      ≤ (∑ i, N (∑ j, U i j • ((y j : Y) : V)) ^ 2) ^ (1 / 2 : ℝ) := by
        refine sqrt_sum_sq_le (fun i => quotNormOn_nonneg hN Y Z _) fun i => ?_
        rw [hmk i]
        refine (quotNormOn_le hN Y Z _).trans_eq ?_
        simp
    _ ≤ K * (∑ j, N ((y j : Y) : V) ^ 2) ^ (1 / 2 : ℝ) := h U hU _
    _ = K * (∑ j, quotNormOn N Y Z (x j) ^ 2) ^ (1 / 2 : ℝ) := by simp only [hyN]

end Quotient

theorem matrixPermanence :
    (∀ (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] (W : Submodule ℝ Z) (r s K : ℝ)
        (n : ℕ), (MatrixBound Z r s K → MatrixBound W r s K) ∧
        (OrthoBound Z n K → OrthoBound W n K)) ∧
    (∀ (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] (r s K : ℝ)
        (n : ℕ), 1 < r → 1 < s →
        (MatrixBound Z (conj s) (conj r) K → MatrixBound (StrongDual ℝ Z) r s K) ∧
        (OrthoBound Z n K ↔ OrthoBound (StrongDual ℝ Z) n K)) ∧
    (∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (N : V → ℝ),
        IsNormFun N → ∀ (Y Z : Submodule ℝ V) (r s K : ℝ) (n : ℕ), Z ≤ Y → 1 ≤ r → 1 ≤ s →
        (MatrixBoundFun N r s K → MatrixBoundFun (quotNormOn N Y Z) r s K) ∧
        (OrthoBoundFun N n K → OrthoBoundFun (quotNormOn N Y Z) n K)) ∧
    (∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (N : V → ℝ),
        IsNormFun N → ∀ (r s K : ℝ) (n : ℕ), 1 < r → 1 < s →
        (MatrixBoundFun N (conj s) (conj r) K → MatrixBoundFun (dualOf N) r s K) ∧
        (OrthoBoundFun N n K ↔ OrthoBoundFun (dualOf N) n K)) := by
  refine ⟨fun Z _ _ W r s K n => ⟨fun h => ?_, fun h => ?_⟩,
    fun Z _ _ _ r s K n hr hs => ⟨matrixBound_strongDual hr hs, orthoBound_strongDual_iff⟩,
    fun V _ _ _ N hN Y Z r s K n _ hr hs =>
      ⟨matrixBoundFun_quotNormOn hN Y Z (by linarith),
        orthoBoundFun_quotNormOn hN Y Z⟩,
    fun V _ _ _ N hN r s K n hr hs =>
      ⟨matrixBoundFun_dualOf hN hr hs, orthoBoundFun_dualOf_iff hN⟩⟩
  · exact matrixBoundFun_comp W.subtype _ _ (fun w => rfl) h
  · exact orthoBoundFun_comp W.subtype _ _ (fun w => rfl) h

end B0206.Banach
