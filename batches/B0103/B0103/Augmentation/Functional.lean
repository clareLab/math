module

public import B0103.Basic.Degree
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RingTheory.Ideal.Span

@[expose] public section

namespace B0103

open Finset

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

noncomputable def ringFunctional (f : A → B) : AddMonoidAlgebra ℤ A →+ B :=
  (Finsupp.liftAddHom fun a => zmultiplesHom B (f a)).comp
    (AddMonoidAlgebra.coeffAddEquiv (R := ℤ) (M := A)).toAddMonoidHom

omit [AddCommGroup A] in
theorem ringFunctional_single (f : A → B) (a : A) (c : ℤ) :
    ringFunctional f (AddMonoidAlgebra.single a c) = c • f a := by
  show Finsupp.liftAddHom _ (AddMonoidAlgebra.single a c).coeff = _
  rw [AddMonoidAlgebra.coeff_single, Finsupp.liftAddHom_apply_single]
  rfl

noncomputable def augmentationMap (A : Type*) [AddCommGroup A] :
    AddMonoidAlgebra ℤ A →+* ℤ :=
  AddMonoidAlgebra.lift ℤ ℤ A 1

theorem augmentationMap_single (a : A) (c : ℤ) :
    augmentationMap A (AddMonoidAlgebra.single a c) = c := by
  simp [augmentationMap]

theorem mem_augmentationIdeal {y : AddMonoidAlgebra ℤ A} :
    y ∈ augmentationIdeal A ↔ augmentationMap A y = 0 :=
  RingHom.mem_ker

noncomputable def differenceElement (h : A) : AddMonoidAlgebra ℤ A :=
  AddMonoidAlgebra.single h 1 - 1

theorem differenceElement_mem (h : A) : differenceElement h ∈ augmentationIdeal A := by
  rw [mem_augmentationIdeal, differenceElement, map_sub, map_one, augmentationMap_single,
    sub_self]

theorem ringFunctional_mul_prod (f : A → B) (l : List A) (x : A) :
    ringFunctional f (AddMonoidAlgebra.single x 1 * (l.map differenceElement).prod) =
      (l.foldr fwdDiff f) x := by
  induction l generalizing x with
  | nil =>
    rw [List.map_nil, List.prod_nil, mul_one, ringFunctional_single, one_smul]
    rfl
  | cons h l ih =>
    rw [List.map_cons, List.prod_cons, ← mul_assoc, differenceElement, mul_sub, mul_one,
      AddMonoidAlgebra.single_mul_single, mul_one, sub_mul, map_sub, ih, ih, List.foldr_cons]
    rfl

theorem sub_smul_one_mem_span (y : AddMonoidAlgebra ℤ A) :
    y - augmentationMap A y • (1 : AddMonoidAlgebra ℤ A) ∈
      Ideal.span (Set.range (differenceElement (A := A))) := by
  refine AddMonoidAlgebra.induction_linear
    (motive := fun y : AddMonoidAlgebra ℤ A =>
      y - augmentationMap A y • (1 : AddMonoidAlgebra ℤ A) ∈
        Ideal.span (Set.range (differenceElement (A := A)))) y ?_ ?_ ?_
  · simp
  · intro f g hf hg
    rw [map_add, add_smul, add_sub_add_comm]
    exact Ideal.add_mem _ hf hg
  · intro a c
    have h : (AddMonoidAlgebra.single a c : AddMonoidAlgebra ℤ A) =
        (c : AddMonoidAlgebra ℤ A) * AddMonoidAlgebra.single a 1 := by
      rw [AddMonoidAlgebra.intCast_def, AddMonoidAlgebra.single_mul_single, zero_add,
        Int.cast_id, mul_one]
    have h2 : augmentationMap A (AddMonoidAlgebra.single a c) = c := augmentationMap_single a c
    rw [h2, h, zsmul_eq_mul, ← mul_sub]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨a, rfl⟩)

theorem augmentationIdeal_le_span :
    augmentationIdeal A ≤ Ideal.span (Set.range (differenceElement (A := A))) := by
  intro y hy
  have h := sub_smul_one_mem_span y
  rwa [mem_augmentationIdeal.1 hy, zero_smul, sub_zero] at h

noncomputable def differenceProducts (A : Type*) [AddCommGroup A] (m : ℕ) :
    Set (AddMonoidAlgebra ℤ A) :=
  Set.range fun h : Fin m → A => ((List.ofFn h).map differenceElement).prod

theorem augmentationIdeal_pow_le_span (m : ℕ) :
    augmentationIdeal A ^ m ≤ Ideal.span (differenceProducts A m) := by
  induction m with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, top_le_iff]
    refine (Ideal.eq_top_iff_one _).2 (Ideal.subset_span ⟨Fin.elim0, ?_⟩)
    simp
  | succ m ih =>
    rw [pow_succ]
    refine le_trans (Ideal.mul_mono ih augmentationIdeal_le_span) ?_
    rw [Ideal.span_mul_span]
    refine Ideal.span_mono ?_
    rintro _ ⟨g, ⟨h, rfl⟩, d, ⟨a, rfl⟩, rfl⟩
    refine ⟨Fin.snoc h a, ?_⟩
    simp only
    rw [List.ofFn_succ', List.concat_eq_append, List.map_append, List.prod_append]
    simp [Fin.snoc_castSucc, Fin.snoc_last]

theorem ringFunctional_eq_zero_of_mem_pow {k : ℕ} {f : A → B} (hf : HasDegreeAtMost k f)
    {y : AddMonoidAlgebra ℤ A} (hy : y ∈ augmentationIdeal A ^ (k + 1)) :
    ringFunctional f y = 0 := by
  have hgen : ∀ g ∈ differenceProducts A (k + 1), ∀ r : AddMonoidAlgebra ℤ A,
      ringFunctional f (r * g) = 0 := by
    rintro _ ⟨h, rfl⟩ r
    refine AddMonoidAlgebra.induction_linear (motive := fun r : AddMonoidAlgebra ℤ A =>
      ringFunctional f (r * ((List.ofFn h).map differenceElement).prod) = 0) r ?_ ?_ ?_
    · simp
    · intro u v hu hv
      rw [add_mul, map_add, hu, hv, add_zero]
    · intro x c
      have hs : (AddMonoidAlgebra.single x c : AddMonoidAlgebra ℤ A) =
          (c : AddMonoidAlgebra ℤ A) * AddMonoidAlgebra.single x 1 := by
        rw [AddMonoidAlgebra.intCast_def, AddMonoidAlgebra.single_mul_single, zero_add,
          Int.cast_id, mul_one]
      rw [hs, mul_assoc, ← zsmul_eq_mul, map_zsmul, ringFunctional_mul_prod, hf h x, smul_zero]
  have hspan := augmentationIdeal_pow_le_span (A := A) (k + 1) hy
  have key := Submodule.span_induction
    (p := fun y _ => ∀ r : AddMonoidAlgebra ℤ A, ringFunctional f (r * y) = 0)
    (fun g hg r => hgen g hg r) (fun r => by rw [mul_zero, map_zero])
    (fun u v _ _ hu hv r => by rw [mul_add, map_add, hu, hv, add_zero])
    (fun a u _ hu r => by rw [smul_eq_mul, ← mul_assoc, hu]) hspan
  simpa using key 1

theorem prod_differenceElement_mem_pow (l : List A) :
    (l.map differenceElement).prod ∈ augmentationIdeal A ^ l.length := by
  induction l with
  | nil => simp
  | cons h l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    exact Ideal.mul_mem_mul (differenceElement_mem h) ih

end B0103
