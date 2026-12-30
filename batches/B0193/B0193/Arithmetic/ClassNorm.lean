module

public import B0193.Statements.Main

@[expose] public section

namespace B0193

open scoped nonZeroDivisors

variable (R S : Type) [CommRing R] [CommRing S] [IsDedekindDomain R] [IsDedekindDomain S]
  [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]

noncomputable def idealNorm : (Ideal S)⁰ →* (Ideal R)⁰ where
  toFun I := ⟨Ideal.relNorm R I.val, mem_nonZeroDivisors_iff_ne_zero.mpr
    (Ideal.relNorm_eq_bot_iff.not.mpr (mem_nonZeroDivisors_iff_ne_zero.mp I.property))⟩
  map_one' := Subtype.ext (map_one (Ideal.relNorm R : Ideal S →*₀ Ideal R))
  map_mul' I J := Subtype.ext (map_mul (Ideal.relNorm R) I.val J.val)

attribute [local instance] FractionRing.liftAlgebra

theorem norm_class_eq {I J : (Ideal S)⁰} (h : ClassGroup.mk0 I = ClassGroup.mk0 J) :
    ClassGroup.mk0 (idealNorm R S I) = ClassGroup.mk0 (idealNorm R S J) := by
  obtain ⟨x, y, hx, hy, he⟩ := ClassGroup.mk0_eq_mk0_iff.mp h
  apply ClassGroup.mk0_eq_mk0_iff.mpr
  refine ⟨Algebra.intNorm R S x, Algebra.intNorm R S y,
    Algebra.intNorm_ne_zero.mpr hx, Algebra.intNorm_ne_zero.mpr hy, ?_⟩
  have hn := congrArg (Ideal.relNorm R) he
  rw [map_mul, map_mul, Ideal.relNorm_singleton, Ideal.relNorm_singleton] at hn
  exact hn

theorem exists_class_norm : ∃ N : ClassGroup S →* ClassGroup R, IsClassNorm R S N := by
  choose i hi using (ClassGroup.mk0_surjective (R := S))
  let f := fun c => ClassGroup.mk0 (idealNorm R S (i c))
  have hf (I : (Ideal S)⁰) : f (ClassGroup.mk0 I) = ClassGroup.mk0 (idealNorm R S I) :=
    norm_class_eq R S (hi _)
  have ho : f 1 = 1 := by simpa using hf 1
  have hm (a b : ClassGroup S) : f (a * b) = f a * f b := by
    obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective a
    obtain ⟨J, rfl⟩ := ClassGroup.mk0_surjective b
    rw [← map_mul, hf, hf, hf, map_mul, map_mul]
  refine ⟨⟨⟨f, ho⟩, hm⟩, fun I J h => ?_⟩
  exact (hf I).trans (congrArg ClassGroup.mk0 (Subtype.ext h))

theorem class_norm : Statements.ClassNorm := by
  intro A B _ _ _ _ _ _ _
  obtain ⟨N, hn⟩ := exists_class_norm A B
  constructor
  · refine ⟨N, hn, fun f hf => ?_⟩
    ext x
    obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective x
    exact (hf I (idealNorm A B I) rfl).trans (hn I (idealNorm A B I) rfl).symm
  · intro f hf x
    obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective x
    rw [ClassGroup.extendedHom_mk0, ← map_pow]
    exact hf _ _ (Ideal.relNorm_algebraMap B I.val)

end B0193
