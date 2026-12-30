module

public import B0194.Lemmas

@[expose] public noncomputable section

namespace B0194

section Augmentation

variable {k : Type*} [Field k] {G H : Type*} [Group G] [Group H]

theorem augmentation_eq_lift (x : MonoidAlgebra k G) :
    augmentation x = MonoidAlgebra.lift k k G 1 x := by
  simp only [augmentation, MonoidAlgebra.lift_apply, MonoidHom.one_apply, smul_eq_mul, mul_one]

theorem augmentation_mul (x y : MonoidAlgebra k G) :
    augmentation (x * y) = augmentation x * augmentation y := by
  simp only [augmentation_eq_lift, map_mul]

theorem augmentation_add (x y : MonoidAlgebra k G) :
    augmentation (x + y) = augmentation x + augmentation y := by
  simp only [augmentation_eq_lift, map_add]

theorem augmentation_neg (x : MonoidAlgebra k G) : augmentation (-x) = -augmentation x := by
  simp only [augmentation_eq_lift, map_neg]

theorem augmentation_zero : augmentation (0 : MonoidAlgebra k G) = 0 := by
  simp only [augmentation_eq_lift, map_zero]

theorem augmentation_one : augmentation (1 : MonoidAlgebra k G) = 1 := by
  simp only [augmentation_eq_lift, map_one]

theorem augmentation_single (g : G) (c : k) : augmentation (MonoidAlgebra.single g c) = c := by
  simp only [augmentation_eq_lift, MonoidAlgebra.lift_single, MonoidHom.one_apply, smul_eq_mul,
    mul_one]

theorem augmentation_mapDomain (f : G →* H) (x : MonoidAlgebra k G) :
    augmentation (MonoidAlgebra.mapDomainRingHom k f x) = augmentation x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, augmentation_zero, augmentation_zero]
  | add a b ha hb => rw [map_add, augmentation_add, augmentation_add, ha, hb]
  | single g c =>
    rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
      augmentation_single, augmentation_single]

end Augmentation

section Fox

variable {k : Type*} [Field k] {ι : Type*} [DecidableEq ι]

def exponentSum : FreeGroup ι →* Multiplicative (ι → ℤ) :=
  FreeGroup.lift fun i => Multiplicative.ofAdd (Pi.single i 1)

theorem exponentSum_of (i : ι) :
    exponentSum (FreeGroup.of i) = Multiplicative.ofAdd (Pi.single i 1) :=
  FreeGroup.lift_apply_of

variable [Fintype ι]

def FoxExpansion (w : FreeGroup ι) (c : ι → MonoidAlgebra k (FreeGroup ι)) : Prop :=
  MonoidAlgebra.single w (1 : k) - 1 =
      ∑ i, c i * (MonoidAlgebra.single (FreeGroup.of i) 1 - 1) ∧
    ∀ i, augmentation (c i) = ((Multiplicative.toAdd (exponentSum w) i : ℤ) : k)

theorem single_inv_sub_one {G : Type*} [Group G] (w : G) :
    MonoidAlgebra.single w⁻¹ (1 : k) - 1 =
      -(MonoidAlgebra.single w⁻¹ 1 * (MonoidAlgebra.single w 1 - 1)) := by
  rw [mul_sub, MonoidAlgebra.single_mul_single, inv_mul_cancel, mul_one, mul_one,
    ← MonoidAlgebra.one_def, neg_sub]

theorem single_mul_sub_one {G : Type*} [Group G] (x y : G) :
    MonoidAlgebra.single (x * y) (1 : k) - 1 =
      MonoidAlgebra.single x 1 * (MonoidAlgebra.single y 1 - 1) +
        (MonoidAlgebra.single x 1 - 1) := by
  rw [mul_sub, MonoidAlgebra.single_mul_single, mul_one, mul_one]
  abel

theorem exists_foxExpansion (w : FreeGroup ι) :
    ∃ c : ι → MonoidAlgebra k (FreeGroup ι), FoxExpansion w c := by
  induction w using FreeGroup.induction_on with
  | one =>
    refine ⟨0, ?_, fun i => ?_⟩
    · rw [← MonoidAlgebra.one_def, sub_self]
      simp
    · simp [augmentation_zero]
  | of j =>
    refine ⟨fun i => if i = j then 1 else 0, ?_, fun i => ?_⟩
    · simp [ite_mul, Finset.sum_ite_eq']
    · rw [exponentSum_of]
      by_cases h : i = j
      · subst h
        simp [augmentation_one]
      · simp [h, augmentation_zero]
  | inv_of j ih =>
    obtain ⟨c, hc, hca⟩ := ih
    refine ⟨fun i => -(MonoidAlgebra.single (FreeGroup.of j)⁻¹ 1 * c i), ?_, fun i => ?_⟩
    · rw [single_inv_sub_one, hc, Finset.mul_sum, ← Finset.sum_neg_distrib]
      simp only [neg_mul, mul_assoc]
    · rw [augmentation_neg, augmentation_mul, augmentation_single, hca, map_inv, toAdd_inv,
        Pi.neg_apply, Int.cast_neg, one_mul]
  | mul x y hx hy =>
    obtain ⟨c, hc, hca⟩ := hx
    obtain ⟨c', hc', hca'⟩ := hy
    refine ⟨fun i => MonoidAlgebra.single x 1 * c' i + c i, ?_, fun i => ?_⟩
    · rw [single_mul_sub_one, hc, hc', Finset.mul_sum, ← Finset.sum_add_distrib]
      simp only [add_mul, mul_assoc]
    · rw [augmentation_add, augmentation_mul, augmentation_single, hca, hca', map_mul, toAdd_mul,
        Pi.add_apply, Int.cast_add, one_mul, add_comm]

end Fox

end B0194
