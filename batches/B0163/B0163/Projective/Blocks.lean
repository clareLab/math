module

public import B0163.Projective.StandardForm
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

@[expose] public section

namespace B0163

open Matrix

variable {k : ℕ} {d : Fin k → ℕ}

def blockUnit (i : Fin k) : BlockAlgebra d := Pi.single i 1

theorem blockUnit_mul (i : Fin k) (x : BlockAlgebra d) : blockUnit i * x = Pi.single i (x i) := by
  funext j
  by_cases h : j = i
  · subst h
    simp [blockUnit]
  · simp [blockUnit, Pi.single_eq_of_ne h]

theorem mul_blockUnit (i : Fin k) (x : BlockAlgebra d) : x * blockUnit i = Pi.single i (x i) := by
  funext j
  by_cases h : j = i
  · subst h
    simp [blockUnit]
  · simp [blockUnit, Pi.single_eq_of_ne h]

theorem blockUnit_mul_blockUnit (i j : Fin k) :
    (blockUnit i : BlockAlgebra d) * blockUnit j = if i = j then blockUnit i else 0 := by
  rw [blockUnit_mul]
  by_cases h : i = j
  · subst h
    simp [blockUnit]
  · rw [ite_eq_right h, blockUnit, Pi.single_eq_of_ne h, Pi.single_zero]

theorem sum_blockUnit : ∑ i, (blockUnit i : BlockAlgebra d) = 1 := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp [blockUnit]
  · intro i _ hi
    simp [blockUnit, Pi.single_eq_of_ne (Ne.symm hi)]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem component_mem_range_scalar (z : BlockAlgebra d) (hz : ∀ y, z * y = y * z) (j : Fin k) :
    z j ∈ Set.range (Matrix.scalar (Fin (d j))) := by
  apply Matrix.mem_range_scalar_of_commute_single
  intro a b _
  have := congrFun (hz (Pi.single j (Matrix.single a b 1))) j
  simp only [Pi.mul_apply, Pi.single_eq_same] at this
  exact this.symm

theorem scalar_injective {n : ℕ} (hn : n ≠ 0) {a b : ℂ}
    (h : Matrix.scalar (Fin n) a = Matrix.scalar (Fin n) b) : a = b := by
  have := congrFun (congrFun h ⟨0, Nat.pos_of_ne_zero hn⟩) ⟨0, Nat.pos_of_ne_zero hn⟩
  simpa using this

theorem component_eq_zero_or_one (hd : ∀ i, d i ≠ 0) (z : BlockAlgebra d)
    (hz : ∀ y, z * y = y * z) (hzz : z * z = z) (j : Fin k) : z j = 0 ∨ z j = 1 := by
  obtain ⟨c, hc⟩ := component_mem_range_scalar z hz j
  have h2 := congrFun hzz j
  rw [Pi.mul_apply, ← hc, ← map_mul] at h2
  have h3 := scalar_injective (hd j) h2
  have h4 : c = 0 ∨ c = 1 := by
    have : c * (c - 1) = 0 := by rw [mul_sub, h3, mul_one, sub_self]
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.1 h)
  rcases h4 with h | h
  · left
    rw [← hc, h, map_zero]
  · right
    rw [← hc, h, map_one]

variable (ψ : BlockAlgebra d ≃ₐ[ℂ] BlockAlgebra d)

theorem image_blockUnit_central (i : Fin k) (y : BlockAlgebra d) :
    ψ (blockUnit i) * y = y * ψ (blockUnit i) := by
  obtain ⟨x, rfl⟩ := ψ.surjective y
  rw [← map_mul, ← map_mul, blockUnit_mul, mul_blockUnit]

theorem exists_blockUnit_eq (hd : ∀ i, d i ≠ 0) (i : Fin k) :
    ∃ j, ψ (blockUnit i) = blockUnit j := by
  have hne : ∀ j, (1 : Matrix (Fin (d j)) (Fin (d j)) ℂ) ≠ 0 := fun j => by
    have : Nonempty (Fin (d j)) := ⟨⟨0, Nat.pos_of_ne_zero (hd j)⟩⟩
    exact one_ne_zero
  have h01 : ∀ i j, ψ (blockUnit i) j = 0 ∨ ψ (blockUnit i) j = 1 := fun i j =>
    component_eq_zero_or_one hd _ (image_blockUnit_central ψ i)
      (by rw [← map_mul, blockUnit_mul_blockUnit, ite_eq_left rfl]) j
  have hex : ∀ j, ∃ i, ψ (blockUnit i) j = 1 := by
    intro j
    by_contra hcon
    push Not at hcon
    have hs := congrFun (congrArg ψ (sum_blockUnit (d := d))) j
    rw [map_sum, map_one, Finset.sum_apply] at hs
    have : ∀ i, ψ (blockUnit i) j = 0 := fun i => (h01 i j).resolve_right (hcon i)
    simp only [this, Finset.sum_const_zero] at hs
    exact hne j hs.symm
  have huniq : ∀ j i i', ψ (blockUnit i) j = 1 → ψ (blockUnit i') j = 1 → i = i' := by
    intro j i i' h h'
    by_contra hii
    have hm := congrFun (congrArg ψ (blockUnit_mul_blockUnit (d := d) i i')) j
    rw [map_mul, ite_eq_right hii, map_zero, Pi.mul_apply, h, h', mul_one] at hm
    exact hne j hm
  choose f hf using hex
  have hsurj : Function.Surjective f := by
    intro i
    have hz : ψ (blockUnit i) ≠ 0 := by
      intro h0
      have : (blockUnit i : BlockAlgebra d) = 0 := by
        rw [← map_zero ψ.symm, ← h0, AlgEquiv.symm_apply_apply]
      have := congrFun this i
      simp only [blockUnit, Pi.single_eq_same, Pi.zero_apply] at this
      exact hne i this
    obtain ⟨j, hj⟩ : ∃ j, ψ (blockUnit i) j ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hz (funext hcon)
    exact ⟨j, huniq j _ _ (hf j) ((h01 i j).resolve_left hj)⟩
  have hinj : Function.Injective f := Finite.injective_iff_surjective.2 hsurj
  obtain ⟨j, hj⟩ := hsurj i
  refine ⟨j, funext fun j' => ?_⟩
  by_cases hjj : j' = j
  · rw [hjj, ← hj, hf, blockUnit, Pi.single_eq_same]
  · rw [show (blockUnit j : BlockAlgebra d) j' = 0 from Pi.single_eq_of_ne hjj 1]
    refine (h01 i j').resolve_right fun h1 => hjj (hinj ?_)
    rw [hj]
    exact huniq j' _ _ (hf j') h1

theorem image_single_eq (i j : Fin k) (hij : ψ (blockUnit i) = blockUnit j)
    (M : Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    ψ (Pi.single i M) = Pi.single j (ψ (Pi.single i M) j) := by
  have h : (Pi.single i M : BlockAlgebra d) = blockUnit i * Pi.single i M := by
    rw [blockUnit_mul, Pi.single_eq_same]
  rw [← blockUnit_mul j (ψ (Pi.single i M)), ← hij, ← map_mul, ← h]

theorem exists_conj_of_algHom {n : ℕ} (hn : n ≠ 0)
    (φ : Matrix (Fin n) (Fin n) ℂ →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) :
    ∃ S : GL (Fin n) ℂ, ∀ M, φ M = (S : Matrix (Fin n) (Fin n) ℂ) * M * (S⁻¹ : GL (Fin n) ℂ) := by
  set i0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  set E : Fin n → Fin n → Matrix (Fin n) (Fin n) ℂ := fun a b => Matrix.single a b 1 with hE
  have hEE : ∀ a b c e, E a b * E c e = if b = c then E a e else 0 := by
    intro a b c e
    by_cases h : b = c
    · subst h
      rw [ite_eq_left rfl, hE, Matrix.single_mul_single_same, mul_one]
    · rw [ite_eq_right h, hE]
      ext x y
      rw [Matrix.mul_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      simp only [Matrix.single_apply]
      by_cases h1 : b = l
      · subst h1
        simp [Ne.symm h]
      · simp [h1]
  have hφ0 : φ (E i0 i0) ≠ 0 := by
    intro h0
    have h1 : (1 : Matrix (Fin n) (Fin n) ℂ) = ∑ c, E c i0 * E i0 i0 * E i0 c := by
      simp only [hEE, ite_true]
      exact sum_single_one.symm
    have h2 := congrArg φ h1
    rw [map_one, map_sum] at h2
    simp only [map_mul, h0, mul_zero, zero_mul, Finset.sum_const_zero] at h2
    have : Nonempty (Fin n) := ⟨i0⟩
    exact one_ne_zero h2
  obtain ⟨v, hv⟩ : ∃ v, φ (E i0 i0) *ᵥ v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hφ0 (Matrix.ext_iff_mulVec.2 fun v => by rw [hcon v, Matrix.zero_mulVec])
  set w := φ (E i0 i0) *ᵥ v with hw
  have hww : φ (E i0 i0) *ᵥ w = w := by
    rw [hw, Matrix.mulVec_mulVec, ← map_mul, hEE, ite_eq_left rfl]
  set P : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun r c => (φ (E c i0) *ᵥ w) r with hP
  have hcol : ∀ x : Fin n → ℂ, P *ᵥ x = ∑ c, x c • (φ (E c i0) *ᵥ w) := by
    intro x
    funext r
    simp only [Matrix.mulVec, dotProduct, hP, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, mul_comm]
  have hME : ∀ (M : Matrix (Fin n) (Fin n) ℂ) c, M * E c i0 = ∑ b, M b c • E b i0 := by
    intro M c
    ext r s
    simp only [hE, Matrix.mul_apply, Matrix.single_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
    by_cases hs : i0 = s <;> simp [hs]
  have hint : ∀ M, φ M * P = P * M := by
    intro M
    refine Matrix.ext_iff_mulVec.2 fun x => ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hcol, hcol, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← map_mul, hME, map_sum, map_smul,
      Matrix.sum_mulVec, Matrix.smul_mulVec]
    simp only [Matrix.mulVec, dotProduct, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    simp only [mul_comm]
  have hinjP : Function.Injective P.mulVec := by
    intro x y hxy
    have key : ∀ x : Fin n → ℂ, ∀ b, φ (E i0 b) *ᵥ (P *ᵥ x) = x b • w := by
      intro x b
      rw [hcol, Matrix.mulVec_sum]
      simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← map_mul, hEE]
      rw [Finset.sum_eq_single b]
      · rw [ite_eq_left rfl, hww]
      · intro c _ hc
        rw [ite_eq_right (Ne.symm hc), map_zero, Matrix.zero_mulVec, smul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
    funext b
    have h1 := key x b
    rw [hxy, key y b] at h1
    by_contra hb
    have : x b - y b ≠ 0 := sub_ne_zero.2 hb
    have h2 : (y b - x b) • w = 0 := by rw [sub_smul, h1, sub_self]
    rcases smul_eq_zero.1 h2 with h | h
    · exact hb (sub_eq_zero.1 h).symm
    · exact hv h
  obtain ⟨S, hS⟩ := (Matrix.mulVec_injective_iff_isUnit.1 hinjP)
  refine ⟨S, fun M => ?_⟩
  rw [hS]
  have h := hint M
  calc φ M = φ M * P * (S⁻¹ : GL (Fin n) ℂ) := by
        rw [← hS, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    _ = P * M * (S⁻¹ : GL (Fin n) ℂ) := by rw [h]

theorem exists_smul_of_conj_eq {n : ℕ} (S T : GL (Fin n) ℂ)
    (h : ∀ M : Matrix (Fin n) (Fin n) ℂ, (S : Matrix (Fin n) (Fin n) ℂ) * M * (S⁻¹ : GL (Fin n) ℂ) =
      (T : Matrix (Fin n) (Fin n) ℂ) * M * (T⁻¹ : GL (Fin n) ℂ)) :
    ∃ c : ℂˣ, (S : Matrix (Fin n) (Fin n) ℂ) = (c : ℂ) • (T : Matrix (Fin n) (Fin n) ℂ) := by
  set Z : Matrix (Fin n) (Fin n) ℂ := ((T⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * S
    with hZ
  have hcomm : ∀ M, Z * M = M * Z := by
    intro M
    have h1 := h M
    have h2 : (S : Matrix (Fin n) (Fin n) ℂ) * M =
        (T : Matrix (Fin n) (Fin n) ℂ) * M * (T⁻¹ : GL (Fin n) ℂ) * S := by
      rw [← h1, Matrix.mul_assoc _ _ (S : Matrix (Fin n) (Fin n) ℂ), Units.inv_mul,
        Matrix.mul_one]
    calc Z * M = ((T⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * (S * M) := by
          rw [hZ, Matrix.mul_assoc]
      _ = M * Z := by
          rw [h2, hZ]
          simp only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  obtain ⟨c, hc⟩ := Matrix.mem_range_scalar_of_commute_single (M := Z)
    fun a b _ => (hcomm _).symm
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    exact ⟨1, Matrix.ext fun a => Fin.elim0 a⟩
  have hc0 : c ≠ 0 := by
    intro h0
    have hZ0 : Z = 0 := by rw [← hc, h0, map_zero]
    have : (S : Matrix (Fin n) (Fin n) ℂ) = 0 := by
      rw [← Matrix.one_mul (S : Matrix (Fin n) (Fin n) ℂ), ← Units.mul_inv T, Matrix.mul_assoc,
        ← hZ, hZ0, Matrix.mul_zero]
    have h1 := congrArg (· * ((S⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) this
    simp only [Units.mul_inv, Matrix.zero_mul] at h1
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact one_ne_zero h1
  refine ⟨Units.mk0 c hc0, ?_⟩
  rw [Units.val_mk0, ← Matrix.one_mul (S : Matrix (Fin n) (Fin n) ℂ), ← Units.mul_inv T,
    Matrix.mul_assoc, ← hZ, ← hc, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal,
    Matrix.mul_smul, Matrix.mul_one]

end B0163
