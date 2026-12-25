module

public import B0120.Incoherent.Scaling

@[expose] public section

namespace B0120

open Module Matrix ComplexOrder

variable {n p J : Type*} [Fintype n] [Fintype p] [Fintype J] [DecidableEq n] [DecidableEq p]

omit [DecidableEq n] [DecidableEq p] in
theorem frobeniusSq_eq_re_trace {m q : Type*} [Fintype m] [Fintype q] (X : Matrix m q ℂ) :
    frobeniusSq X = (Xᴴ * X).trace.re := by
  rw [trace_conjTranspose_mul, Complex.ofReal_re]

omit [Fintype n] [DecidableEq n] [DecidableEq p] in
theorem isHermitian_sum_mul_conjTranspose (X : J → Matrix n p ℂ) :
    (∑ j, X j * (X j)ᴴ).IsHermitian := by
  show (∑ j, X j * (X j)ᴴ)ᴴ = ∑ j, X j * (X j)ᴴ
  rw [conjTranspose_sum]
  exact Finset.sum_congr rfl fun j _ => (isHermitian_mul_conjTranspose_self _).eq

omit [DecidableEq n] [DecidableEq p] in
theorem re_trace_mul_sum_mul_conjTranspose (L : Matrix n n ℂ) (X : J → Matrix n p ℂ) :
    (L * (∑ j, X j * (X j)ᴴ) * Lᴴ).trace.re = ∑ j, frobeniusSq (L * X j) := by
  rw [Matrix.mul_sum, Matrix.sum_mul, trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Complex.ofReal_re (frobeniusSq _), ← trace_mul_conjTranspose, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

omit [DecidableEq p] in
theorem re_trace_sum_mul_conjTranspose (X : J → Matrix n p ℂ) :
    (∑ j, X j * (X j)ᴴ).trace.re = ∑ j, frobeniusSq (X j) := by
  simpa using re_trace_mul_sum_mul_conjTranspose 1 X

omit [DecidableEq p] in
theorem re_trace_smul_one (c : ℝ) :
    ((c : ℂ) • (1 : Matrix n n ℂ)).trace.re = c * Fintype.card n := by
  rw [trace_smul, trace_one, smul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    Complex.ofReal_re]

theorem exists_balanced_mem_closure [Nonempty p] (hcard : Fintype.card p = Fintype.card n)
    (P : J → Matrix n p ℂ) (Q : J → Matrix p p ℂ)
    (hM : ∀ U : Submodule ℂ (p → ℂ),
      finrank ℂ U ≤ finrank ℂ ↥(⨆ j, U.map (P j * (Q j)ᴴ).mulVecLin)) :
    ∃ z ∈ closure (scalingOrbit P Q), ∃ c : ℝ, 0 < c ∧ ∑ j, z.1 j * (z.1 j)ᴴ = (c : ℂ) • 1 ∧
      ∑ j, z.2 j * (z.2 j)ᴴ = (c : ℂ) • 1 ∧ ∀ j, (z.1 j)ᴴ * z.1 j = (z.2 j)ᴴ * z.2 j := by
  classical
  have hne : (scalingOrbit P Q).Nonempty :=
    ⟨_, 1, 1, fun _ => 1, by simp, by simp, fun _ => by simp, rfl⟩
  obtain ⟨z, hz, hmin⟩ := exists_isMinOn_closure_pairFrobeniusSq hne
  obtain ⟨c₀, hc₀, hpos⟩ := exists_pos_le_pairFrobeniusSq hcard P Q hM
  have hz0 : c₀ ≤ pairFrobeniusSq z :=
    closure_minimal (t := {w | c₀ ≤ pairFrobeniusSq w}) (fun w hw => hpos w hw)
      (isClosed_le continuous_const continuous_pairFrobeniusSq) hz
  have hact : ∀ (L : Matrix n n ℂ) (R : Matrix p p ℂ) (T : J → Matrix p p ℂ), ‖L.det‖ = 1 →
      ‖R.det‖ = 1 → (∀ j, IsUnit (T j).det) →
      pairFrobeniusSq z ≤ pairFrobeniusSq (scalingAction L R T z) :=
    fun L R T hL hR hT => hmin _ (map_mem_closure (continuous_scalingAction L R T) hz
      (mapsTo_scalingAction hL hR hT P Q))
  have hX : ∃ c₁ : ℝ, ∑ j, z.1 j * (z.1 j)ᴴ = (c₁ : ℂ) • 1 := by
    refine exists_eq_smul_one_of_forall_norm_det (isHermitian_sum_mul_conjTranspose _)
      fun L hL => ?_
    have h := hact L 1 (fun _ => 1) hL (by simp) (fun _ => by simp)
    simp only [pairFrobeniusSq, scalingAction, Matrix.mul_one, Matrix.one_mul, inv_one,
      conjTranspose_one, Finset.sum_add_distrib] at h
    rw [re_trace_sum_mul_conjTranspose, re_trace_mul_sum_mul_conjTranspose]
    linarith
  have hY : ∃ c₂ : ℝ, ∑ j, z.2 j * (z.2 j)ᴴ = (c₂ : ℂ) • 1 := by
    refine exists_eq_smul_one_of_forall_norm_det (isHermitian_sum_mul_conjTranspose _)
      fun R hR => ?_
    have h := hact 1 R (fun _ => 1) (by simp) hR (fun _ => by simp)
    simp only [pairFrobeniusSq, scalingAction, Matrix.mul_one, Matrix.one_mul, inv_one,
      conjTranspose_one, Finset.sum_add_distrib] at h
    rw [re_trace_sum_mul_conjTranspose, re_trace_mul_sum_mul_conjTranspose]
    linarith
  have hbal : ∀ i, (z.1 i)ᴴ * z.1 i = (z.2 i)ᴴ * z.2 i := by
    intro i
    refine eq_of_forall_isUnit_det (isHermitian_conjTranspose_mul_self _)
      (isHermitian_conjTranspose_mul_self _) fun S hS => ?_
    set T₀ : J → Matrix p p ℂ := fun j => if j = i then S else 1
    have hT₀ : ∀ j, IsUnit (T₀ j).det := fun j => by
      by_cases hj : j = i
      · show IsUnit (if j = i then S else 1).det
        rw [ite_eq_left hj]
        exact hS
      · simp [T₀, hj]
    have h := hact 1 1 T₀ (by simp) (by simp) hT₀
    have e : pairFrobeniusSq (scalingAction 1 1 T₀ z) - pairFrobeniusSq z =
        (frobeniusSq (z.1 i * S) + frobeniusSq (z.2 i * S⁻¹ᴴ)) -
          (frobeniusSq (z.1 i) + frobeniusSq (z.2 i)) := by
      simp only [pairFrobeniusSq, scalingAction, Matrix.one_mul, ← Finset.sum_sub_distrib]
      rw [Fintype.sum_eq_single i fun j hj => by simp [T₀, hj]]
      simp [T₀]
    have e1 : (Sᴴ * ((z.1 i)ᴴ * z.1 i) * S).trace.re = frobeniusSq (z.1 i * S) := by
      rw [frobeniusSq_eq_re_trace, conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    have e2 : (S⁻¹ * ((z.2 i)ᴴ * z.2 i) * S⁻¹ᴴ).trace.re = frobeniusSq (z.2 i * S⁻¹ᴴ) := by
      rw [frobeniusSq_eq_re_trace, conjTranspose_mul, conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    rw [e1, e2, ← frobeniusSq_eq_re_trace, ← frobeniusSq_eq_re_trace]
    linarith
  obtain ⟨c₁, hc₁⟩ := hX
  obtain ⟨c₂, hc₂⟩ := hY
  have hN : (0 : ℝ) < Fintype.card p := Nat.cast_pos.2 Fintype.card_pos
  have hsX : ∑ j, frobeniusSq (z.1 j) = c₁ * Fintype.card n := by
    rw [← re_trace_sum_mul_conjTranspose, hc₁, re_trace_smul_one]
  have hsY : ∑ j, frobeniusSq (z.2 j) = c₂ * Fintype.card p := by
    rw [← re_trace_sum_mul_conjTranspose, hc₂, re_trace_smul_one]
  have hXY : ∑ j, frobeniusSq (z.1 j) = ∑ j, frobeniusSq (z.2 j) :=
    Finset.sum_congr rfl fun j _ => by
      rw [frobeniusSq_eq_re_trace, hbal j, ← frobeniusSq_eq_re_trace]
  have hcard' : (Fintype.card n : ℝ) = Fintype.card p := by exact_mod_cast hcard.symm
  have hc : c₁ = c₂ := by
    rw [hsX, hsY, hcard'] at hXY
    exact mul_right_cancel₀ hN.ne' hXY
  refine ⟨z, hz, c₁, ?_, hc₁, by rw [hc]; exact hc₂, hbal⟩
  have hΨ : pairFrobeniusSq z = ∑ j, frobeniusSq (z.1 j) + ∑ j, frobeniusSq (z.2 j) :=
    Finset.sum_add_distrib
  rw [hΨ, hsX, hsY, ← hc, hcard'] at hz0
  nlinarith

end B0120
