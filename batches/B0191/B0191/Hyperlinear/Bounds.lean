module

public import B0191.Statements.Main
public import B0191.Hyperlinear.CompletelyPositiveMap

public section

namespace B0191

open scoped ComplexOrder

universe u

theorem weightedResolventEstimates : Statements.WeightedResolventEstimates := by
  intro d _ u m p c h
  let A := fun i => ∑ j ∈ Finset.range i, c j • p j
  let X := fun i => resolventCommutator (A i) u
  let Z := fun i => u * p i - p i * u
  let E := fun i => c i * ‖matrixVector (Z i)‖ ^ 2
  let D := fun i => ‖matrixVector (X i - X (i + 1))‖ ^ 2 +
    c i * boundaryForm (p i) (X (i + 1) - Z i)
  let W := fun i => c i / (2 + c i) * ‖matrixVector (X i * p i)‖ ^ 2
  have ha (i : ℕ) (hi : i ≤ m) : (A i).PosSemidef := by
    refine Matrix.posSemidef_sum _ fun j hj => ?_
    obtain ⟨hp, hi, hc⟩ := h j ((Finset.mem_range.mp hj).trans_le hi)
    exact (projection_posSemidef hp hi).smul hc
  have ht (i : ℕ) (hi : i ≤ m) :
      commutatorForm (A i) u + (∑ j ∈ Finset.range i, D j) ≤ ∑ j ∈ Finset.range i, E j := by
    induction i with
    | zero => simp [A, commutatorForm, traceForm, normalizedTrace]
    | succ i ih =>
      have hi' : i < m := hi
      obtain ⟨hp, hp', hc⟩ := h i hi'
      have hs : A (i + 1) = A i + c i • p i := Finset.sum_range_succ _ i
      have hh : commutatorForm (A (i + 1)) u + D i ≤ commutatorForm (A i) u + E i := by
        unfold D X
        rw [hs]
        exact variation_bound (ha i hi'.le) hp hp' hc u
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linarith only [hh, ih hi'.le]
  have hw : (∑ i ∈ Finset.range m, W i) ≤ 2 * ∑ i ∈ Finset.range m, E i := by
    have hu : (∑ i ∈ Finset.range m, W i) ≤ ∑ i ∈ Finset.range m, (D i + E i) := by
      refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨hp, hp', hc⟩ := h i (Finset.mem_range.mp hi)
      exact right_boundary_bound hp hp' hc (X i) (X (i + 1)) (Z i)
    rw [Finset.sum_add_distrib] at hu
    linarith only [hu, ht m le_rfl, commutatorForm_nonneg (ha m le_rfl) u]
  refine ⟨ht m le_rfl, hw, fun hc => ?_⟩
  have hh : (∑ i ∈ Finset.range m, ‖matrixVector (X i * p i)‖ ^ 2) ≤
      3 * ∑ i ∈ Finset.range m, W i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have he := hc i (Finset.mem_range.mp hi)
    unfold W
    rw [← mul_assoc, ← mul_div_assoc]
    exact le_mul_of_one_le_left (sq_nonneg _)
      ((le_div_iff₀ (by linarith : 0 < 2 + c i)).mpr (by linarith))
  exact hh.trans ((mul_le_mul_of_nonneg_left hw (by norm_num : (0 : ℝ) ≤ 3)).trans_eq
    (by rw [← mul_assoc]; norm_num [E, Z]))

theorem resolventTraceIdentity : Statements.ResolventTraceIdentity.{u} := by
  intro d _ A ha ι _ L
  let P := ∑ i, L i * star (L i)
  let Q := ∑ i, star (L i) * L i
  let B := ∑ i, L i * A * star (L i)
  let R := resolvent A
  let T := 1 - R
  have he : R * R * A + T * T = T := by
    unfold T
    rw [mul_assoc, resolvent_mul_self ha, ← add_mul, show R + (1 - R) = 1 by abel, one_mul]
  have h₃ := congrArg normalizedTrace he
  rw [normalizedTrace_add] at h₃
  have hr : star R = R := (resolvent_posDef ha).isHermitian
  have hx : (T * T).PosSemidef := by
    have hh := Matrix.posSemidef_conjTranspose_mul_self (1 - R)
    rwa [← Matrix.star_eq_conjTranspose, star_sub, star_one, hr] at hh
  refine ⟨?_, fun hp => normalizedTrace_mul_nonneg hx hp,
    fun hq => normalizedTrace_mul_nonneg hq (sub_one_sub_resolvent ha),
    fun hp hq => resolvent_trace_bound ha L hq hp⟩
  change (∑ i, normalizedTrace (resolventCommutator A (L i) * (1 + A) *
    star (resolventCommutator A (L i)))) + normalizedTrace (T * T * (1 - P)) +
    normalizedTrace ((1 - Q) * (A - T)) = normalizedTrace ((1 - R * R) * (A - B))
  have hk : normalizedTrace B = normalizedTrace (Q * A) := normalizedTrace_kraus _ _
  rw [normalizedTrace_resolvent_intertwining ha, mul_sub (T * T), mul_one,
    sub_mul 1 Q, one_mul, sub_mul 1 (R * R), one_mul, mul_sub Q A T, mul_sub (R * R) A B]
  simp only [normalizedTrace_sub]
  unfold T R P Q B at *
  linarith only [hk, h₃]

end B0191
