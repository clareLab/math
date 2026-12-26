module

public import B0134.Linear.Independence
public import B0134.Linear.Rank
public import Mathlib.RingTheory.Idempotents

@[expose] public section

namespace B0134

open Module B0038

universe u

noncomputable section

variable {K : Type u} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
  {ι : Type*} [Fintype ι]

variable {P : ι → Module.End K V}

theorem apply_of_mem_range (hP : CompleteOrthogonalIdempotents P) {i : ι} {v : V}
    (hv : v ∈ LinearMap.range (P i)) : P i v = v := by
  obtain ⟨u, rfl⟩ := hv
  rw [← mul_apply_eq_comp, (hP.idem i).eq]

theorem apply_of_mem_range_of_ne (hP : CompleteOrthogonalIdempotents P) {i j : ι} (hij : i ≠ j)
    {v : V} (hv : v ∈ LinearMap.range (P j)) : P i v = 0 := by
  obtain ⟨u, rfl⟩ := hv
  rw [← mul_apply_eq_comp, hP.ortho hij, LinearMap.zero_apply]

theorem sum_idempotents_apply (hP : CompleteOrthogonalIdempotents P) (v : V) :
    ∑ i, P i v = v := by
  have h := congrArg (fun f : Module.End K V => f v) hP.complete
  simpa [LinearMap.sum_apply] using h

theorem iSupIndep_range_idempotents (hP : CompleteOrthogonalIdempotents P) :
    iSupIndep fun i => LinearMap.range (P i) := by
  rw [iSupIndep_def]
  intro i
  rw [Submodule.disjoint_def]
  intro v hv hv'
  have hker : (⨆ j, ⨆ (_ : j ≠ i), LinearMap.range (P j)) ≤ LinearMap.ker (P i) := by
    refine iSup₂_le fun j hj => ?_
    intro w hw
    exact apply_of_mem_range_of_ne hP (Ne.symm hj) hw
  have h₁ := hker hv'
  rw [LinearMap.mem_ker, apply_of_mem_range hP hv] at h₁
  exact h₁

variable (P)

def blockSum (B : ∀ i, Module.End K ↥(LinearMap.range (P i))) : Module.End K V :=
  ∑ i, (LinearMap.range (P i)).subtype ∘ₗ B i ∘ₗ (P i).rangeRestrict

theorem blockSum_apply (B : ∀ i, Module.End K ↥(LinearMap.range (P i))) (v : V) :
    blockSum P B v = ∑ i, ((B i ((P i).rangeRestrict v) : ↥(LinearMap.range (P i))) : V) := by
  simp [blockSum, LinearMap.sum_apply]

def blockRestrict (X : Module.End K V) (hX : ∀ i, X * P i = P i * X) (i : ι) :
    Module.End K ↥(LinearMap.range (P i)) :=
  X.restrict (p := LinearMap.range (P i)) (q := LinearMap.range (P i)) fun v hv => by
    obtain ⟨u, rfl⟩ := hv
    exact ⟨X u, by rw [← mul_apply_eq_comp, ← hX i, mul_apply_eq_comp]⟩

omit [Fintype ι] in
theorem blockRestrict_apply (X : Module.End K V) (hX : ∀ i, X * P i = P i * X) (i : ι)
    (v : ↥(LinearMap.range (P i))) : (blockRestrict P X hX i v : V) = X v := rfl

variable {P}

theorem apply_blockSum (hP : CompleteOrthogonalIdempotents P)
    (B : ∀ i, Module.End K ↥(LinearMap.range (P i))) (i : ι) (v : V) :
    P i (blockSum P B v) = (B i ((P i).rangeRestrict v) : V) := by
  rw [blockSum_apply, map_sum, Finset.sum_eq_single i]
  · exact apply_of_mem_range hP (B i _).2
  · intro j _ hj
    exact apply_of_mem_range_of_ne hP (Ne.symm hj) (B j _).2
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem rangeRestrict_blockSum (hP : CompleteOrthogonalIdempotents P)
    (B : ∀ i, Module.End K ↥(LinearMap.range (P i))) (i : ι) (v : V) :
    (P i).rangeRestrict (blockSum P B v) = B i ((P i).rangeRestrict v) :=
  Subtype.ext (apply_blockSum hP B i v)

theorem blockSum_apply_of_mem (hP : CompleteOrthogonalIdempotents P)
    (B : ∀ i, Module.End K ↥(LinearMap.range (P i))) {i : ι} (v : ↥(LinearMap.range (P i))) :
    blockSum P B v = (B i v : V) := by
  rw [blockSum_apply, Finset.sum_eq_single i]
  · congr 2
    exact Subtype.ext (apply_of_mem_range hP v.2)
  · intro j _ hj
    have h : (P j).rangeRestrict (v : V) = 0 := Subtype.ext (apply_of_mem_range_of_ne hP hj v.2)
    rw [h, map_zero, Submodule.coe_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem blockSum_mul (hP : CompleteOrthogonalIdempotents P)
    (B C : ∀ i, Module.End K ↥(LinearMap.range (P i))) :
    blockSum P B * blockSum P C = blockSum P (B * C) := by
  refine LinearMap.ext fun v => ?_
  rw [mul_apply_eq_comp, blockSum_apply, blockSum_apply P (B * C)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rangeRestrict_blockSum hP, Pi.mul_apply, mul_apply_eq_comp]

theorem blockSum_one (hP : CompleteOrthogonalIdempotents P) :
    blockSum P 1 = 1 := by
  refine LinearMap.ext fun v => ?_
  rw [blockSum_apply, one_apply_eq_self]
  conv_rhs => rw [← sum_idempotents_apply hP v]
  rfl

theorem blockSum_sub (B C : ∀ i, Module.End K ↥(LinearMap.range (P i))) :
    blockSum P (B - C) = blockSum P B - blockSum P C := by
  simp only [blockSum, Pi.sub_apply, LinearMap.sub_comp, LinearMap.comp_sub,
    Finset.sum_sub_distrib]

theorem blockSum_blockRestrict (hP : CompleteOrthogonalIdempotents P)
    (X : Module.End K V) (hX : ∀ i, X * P i = P i * X) : blockSum P (blockRestrict P X hX) = X := by
  refine LinearMap.ext fun v => ?_
  rw [blockSum_apply]
  simp only [blockRestrict_apply, LinearMap.codRestrict_apply]
  rw [← map_sum, sum_idempotents_apply hP]

theorem isUnit_blockSum (hP : CompleteOrthogonalIdempotents P)
    {B : ∀ i, Module.End K ↥(LinearMap.range (P i))} (hB : ∀ i, IsUnit (B i)) :
    IsUnit (blockSum P B) := by
  let C : ∀ i, Module.End K ↥(LinearMap.range (P i)) := fun i => ↑(hB i).unit⁻¹
  have h₁ : B * C = 1 := funext fun i => (hB i).mul_val_inv
  have h₂ : C * B = 1 := funext fun i => (hB i).val_inv_mul
  refine ⟨⟨blockSum P B, blockSum P C, ?_, ?_⟩, rfl⟩
  · rw [blockSum_mul hP, h₁, blockSum_one hP]
  · rw [blockSum_mul hP, h₂, blockSum_one hP]

theorem rk_blockSum [FiniteDimensional K V] (hP : CompleteOrthogonalIdempotents P)
    (B : ∀ i, Module.End K ↥(LinearMap.range (P i))) :
    rk (blockSum P B) = ∑ i, rk (B i) := by
  have hr : LinearMap.range (blockSum P B) =
      ⨆ i, (LinearMap.range (B i)).map (LinearMap.range (P i)).subtype := by
    refine le_antisymm ?_ (iSup_le fun i => ?_)
    · rintro _ ⟨v, rfl⟩
      rw [blockSum_apply]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.mem_iSup_of_mem i ⟨_, ⟨_, rfl⟩, rfl⟩
    · rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
      exact ⟨w, blockSum_apply_of_mem hP B w⟩
  unfold rk
  rw [hr, finrank_iSup_eq_sum (iSupIndep_range_idempotents hP) fun i => ?_]
  · exact Finset.sum_congr rfl fun i _ => Submodule.finrank_map_subtype_eq _ _
  · rintro _ ⟨w, _, rfl⟩
    exact w.2

theorem finrank_eq_sum [FiniteDimensional K V] (hP : CompleteOrthogonalIdempotents P) :
    finrank K V = ∑ i, finrank K ↥(LinearMap.range (P i)) := by
  have h := rk_blockSum hP 1
  rw [blockSum_one hP] at h
  have h₁ : ∀ (W : Type _) [AddCommGroup W] [Module K W], rk (1 : Module.End K W) = finrank K W :=
    fun W _ _ => by
      unfold rk
      rw [LinearMap.range_eq_top.2 (fun v => ⟨v, rfl⟩ : Function.Surjective (1 : Module.End K W)),
        finrank_top]
  have h₂ : ∀ i, rk ((1 : ∀ i, Module.End K ↥(LinearMap.range (P i))) i) =
      finrank K ↥(LinearMap.range (P i)) := fun i => by
    rw [Pi.one_apply, h₁]
  rw [← h₁ V, h]
  exact Finset.sum_congr rfl fun i _ => h₂ i

omit [Fintype ι] in
theorem isUnit_blockRestrict [FiniteDimensional K V] (X : Module.End K V)
    (hX : ∀ i, X * P i = P i * X) (i : ι)
    (h : IsUnit X) : IsUnit (blockRestrict P X hX i) := by
  rw [Module.End.isUnit_iff] at h ⊢
  have hi : Function.Injective (blockRestrict P X hX i) := fun v w hvw =>
    Subtype.ext (h.1 (congrArg Subtype.val hvw))
  exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩

theorem blockSum_commute (hP : CompleteOrthogonalIdempotents P)
    (B : ∀ i, Module.End K ↥(LinearMap.range (P i))) (Y : Module.End K V)
    (hY : ∀ i, Y * P i = P i * Y)
    (hB : ∀ i, B i * blockRestrict P Y hY i = blockRestrict P Y hY i * B i) :
    blockSum P B * Y = Y * blockSum P B := by
  conv_lhs => rw [← blockSum_blockRestrict hP Y hY]
  conv_rhs => rw [← blockSum_blockRestrict hP Y hY]
  rw [blockSum_mul hP, blockSum_mul hP]
  congr 1
  exact funext hB

end

end B0134
