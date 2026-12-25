module

public import B0127.Statements.Main
public import B0127.Ultraproduct.NormalizedTrace
public import Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section

namespace B0127

open Statements Filter Topology
open scoped ComplexOrder

universe u

variable {ι : Type u} {U : Ultrafilter ι} {d : ι → ℕ}

def IsBoundedFamily (x : (i : ι) → Mat (d i)) : Prop := ∃ C : ℝ, ∀ i, ‖x i‖ ≤ C

theorem isNullAlong_iff (x : (i : ι) → Mat (d i)) :
    IsNullAlong U d x ↔ Tendsto (fun i => hsNormSq (x i)) (U : Filter ι) (𝓝 0) := Iff.rfl

theorem Statements.IsNullAlong.of_le {x y : (i : ι) → Mat (d i)} (hy : IsNullAlong U d y)
    {c : ℝ} (h : ∀ᶠ i in (U : Filter ι), hsNormSq (x i) ≤ c * hsNormSq (y i)) :
    IsNullAlong U d x :=
  squeeze_zero' (Eventually.of_forall fun i => hsNormSq_nonneg _) h
    (by simpa using ((isNullAlong_iff _).mp hy).const_mul c)

theorem isNullAlong_zero : IsNullAlong U d 0 := by
  rw [isNullAlong_iff]
  refine tendsto_const_nhds.congr fun i => ?_
  exact hsNormSq_zero.symm

theorem Statements.IsNullAlong.congr {x y : (i : ι) → Mat (d i)} (hx : IsNullAlong U d x)
    (h : ∀ᶠ i in (U : Filter ι), x i = y i) : IsNullAlong U d y :=
  hx.of_le (c := 1) (h.mono fun i hi => by rw [hi, one_mul])

theorem Statements.IsNullAlong.add {x y : (i : ι) → Mat (d i)} (hx : IsNullAlong U d x)
    (hy : IsNullAlong U d y) : IsNullAlong U d (x + y) := by
  have h := (((isNullAlong_iff _).mp hx).const_mul 2).add
    (((isNullAlong_iff _).mp hy).const_mul 2)
  simp only [mul_zero, add_zero] at h
  exact squeeze_zero (fun i => hsNormSq_nonneg _) (fun i => hsNormSq_add_le (x i) (y i)) h

theorem Statements.IsNullAlong.neg {x : (i : ι) → Mat (d i)} (hx : IsNullAlong U d x) :
    IsNullAlong U d (-x) :=
  hx.of_le (c := 1) (Eventually.of_forall fun i => by
    rw [one_mul]
    exact (hsNormSq_neg (x i)).le)

theorem Statements.IsNullAlong.sub {x y : (i : ι) → Mat (d i)} (hx : IsNullAlong U d x)
    (hy : IsNullAlong U d y) : IsNullAlong U d (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem Statements.IsNullAlong.smul {x : (i : ι) → Mat (d i)} (hx : IsNullAlong U d x)
    (c : ℂ) : IsNullAlong U d (c • x) :=
  hx.of_le (c := ‖c‖ ^ 2) (Eventually.of_forall fun i => (hsNormSq_smul c (x i)).le)

theorem Statements.IsNullAlong.star {x : (i : ι) → Mat (d i)} (hx : IsNullAlong U d x) :
    IsNullAlong U d (star x) :=
  hx.of_le (c := 1) (Eventually.of_forall fun i => by
    rw [one_mul]
    exact (hsNormSq_star (x i)).le)

theorem Statements.IsNullAlong.mul_left {x : (i : ι) → Mat (d i)} (hx : IsNullAlong U d x)
    {y : (i : ι) → Mat (d i)} (hy : IsBoundedFamily y) : IsNullAlong U d (y * x) := by
  obtain ⟨C, hC⟩ := hy
  refine hx.of_le (c := C ^ 2) (Eventually.of_forall fun i => ?_)
  exact (hsNormSq_mul_le (y i) (x i)).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (hC i) 2) (hsNormSq_nonneg _))

theorem Statements.IsNullAlong.mul_right {x : (i : ι) → Mat (d i)} (hx : IsNullAlong U d x)
    {y : (i : ι) → Mat (d i)} (hy : IsBoundedFamily y) : IsNullAlong U d (x * y) := by
  obtain ⟨C, hC⟩ := hy
  refine hx.of_le (c := C ^ 2) (Eventually.of_forall fun i => ?_)
  rw [mul_comm (C ^ 2)]
  exact (hsNormSq_mul_le' (x i) (y i)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (hC i) 2) (hsNormSq_nonneg _))

theorem isBoundedFamily_one [∀ i, NeZero (d i)] :
    IsBoundedFamily (1 : (i : ι) → Mat (d i)) :=
  ⟨1, fun i => (CStarRing.norm_one (E := Mat (d i))).le⟩

theorem IsBoundedFamily.add {x y : (i : ι) → Mat (d i)} (hx : IsBoundedFamily x)
    (hy : IsBoundedFamily y) : IsBoundedFamily (x + y) := by
  obtain ⟨C, hC⟩ := hx
  obtain ⟨D, hD⟩ := hy
  exact ⟨C + D, fun i => (norm_add_le (x i) (y i)).trans (add_le_add (hC i) (hD i))⟩

theorem IsBoundedFamily.neg {x : (i : ι) → Mat (d i)} (hx : IsBoundedFamily x) :
    IsBoundedFamily (-x) := by
  obtain ⟨C, hC⟩ := hx
  exact ⟨C, fun i => (norm_neg (x i)).le.trans (hC i)⟩

theorem IsBoundedFamily.sub {x y : (i : ι) → Mat (d i)} (hx : IsBoundedFamily x)
    (hy : IsBoundedFamily y) : IsBoundedFamily (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem IsBoundedFamily.mul {x y : (i : ι) → Mat (d i)} (hx : IsBoundedFamily x)
    (hy : IsBoundedFamily y) : IsBoundedFamily (x * y) := by
  obtain ⟨C, hC⟩ := hx
  obtain ⟨D, hD⟩ := hy
  refine ⟨C * D, fun i => (norm_mul_le (x i) (y i)).trans ?_⟩
  exact mul_le_mul (hC i) (hD i) (norm_nonneg _) ((norm_nonneg _).trans (hC i))

theorem IsBoundedFamily.star {x : (i : ι) → Mat (d i)} (hx : IsBoundedFamily x) :
    IsBoundedFamily (star x) := by
  obtain ⟨C, hC⟩ := hx
  exact ⟨C, fun i => (norm_star (x i)).le.trans (hC i)⟩

theorem IsBoundedFamily.smul {x : (i : ι) → Mat (d i)} (hx : IsBoundedFamily x) (c : ℂ) :
    IsBoundedFamily (c • x) := by
  obtain ⟨C, hC⟩ := hx
  exact ⟨‖c‖ * C, fun i => (norm_smul c (x i)).le.trans
    (mul_le_mul_of_nonneg_left (hC i) (norm_nonneg c))⟩

theorem Statements.IsNullAlong.mul_sub_mul {x x' y y' : (i : ι) → Mat (d i)}
    (hx : IsNullAlong U d (x - x')) (hy : IsNullAlong U d (y - y'))
    (hx' : IsBoundedFamily x') (hy0 : IsBoundedFamily y) :
    IsNullAlong U d (x * y - x' * y') := by
  have h := (hx.mul_right hy0).add (hy.mul_left hx')
  have e : (x - x') * y + x' * (y - y') = x * y - x' * y' := by noncomm_ring
  rwa [e] at h

theorem Statements.IsNullAlong.tendsto_ntrace {x : (i : ι) → Mat (d i)}
    (hx : IsNullAlong U d x) : Tendsto (fun i => ntrace (x i)) (U : Filter ι) (𝓝 0) := by
  refine squeeze_zero_norm (a := fun i => √(hsNormSq (x i))) (fun i => ?_) ?_
  · exact (le_abs_self _).trans (Real.abs_le_sqrt (norm_ntrace_sq_le _))
  · simpa using ((isNullAlong_iff _).mp hx).sqrt

theorem tendsto_ntrace_of_null_sub {x y : (i : ι) → Mat (d i)}
    (hxy : IsNullAlong U d (x - y)) {z : ℂ}
    (hy : Tendsto (fun i => ntrace (y i)) (U : Filter ι) (𝓝 z)) :
    Tendsto (fun i => ntrace (x i)) (U : Filter ι) (𝓝 z) := by
  have h := hxy.tendsto_ntrace.add hy
  rw [zero_add] at h
  refine h.congr fun i => ?_
  rw [← ntrace_add]
  exact congrArg ntrace (sub_add_cancel (x i) (y i))

theorem exists_tendsto_of_norm_le (U : Ultrafilter ι) {g : ι → ℂ} {C : ℝ}
    (hg : ∀ i, ‖g i‖ ≤ C) : ∃ z, Tendsto g (U : Filter ι) (𝓝 z) := by
  obtain ⟨z, -, hz⟩ := (isCompact_closedBall (0 : ℂ) C).ultrafilter_le_nhds' (U.map g)
    (Ultrafilter.mem_map.mpr (Filter.univ_mem' fun i => by simpa using hg i))
  exact ⟨z, by rwa [Ultrafilter.coe_map] at hz⟩

theorem IsBoundedFamily.exists_tendsto_ntrace {x : (i : ι) → Mat (d i)}
    (hx : IsBoundedFamily x) (U : Ultrafilter ι) :
    ∃ z, Tendsto (fun i => ntrace (x i)) (U : Filter ι) (𝓝 z) := by
  obtain ⟨C, hC⟩ := hx
  exact exists_tendsto_of_norm_le U fun i => (norm_ntrace_le _).trans (hC i)

end B0127
