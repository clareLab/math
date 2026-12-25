module

public import B0112.Linear.Block
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

@[expose] public section

namespace B0112

open Matrix

variable {F : Type*} [Field F]

theorem lift_eq_zero_of_mem_span {d r m : ℕ} {P : Fin r → FreeAlgebra F (Fin d)}
    {C : Fin d → Matrix (Fin m) (Fin m) F} (hC : ∀ i, FreeAlgebra.lift F C (P i) = 0)
    {a : FreeAlgebra F (Fin d)} (ha : a ∈ TwoSidedIdeal.span (Set.range P)) :
    FreeAlgebra.lift F C a = 0 := by
  have hle : TwoSidedIdeal.span (Set.range P) ≤ TwoSidedIdeal.ker (FreeAlgebra.lift F C) := by
    rw [TwoSidedIdeal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
    exact hC i
  exact (TwoSidedIdeal.mem_ker _).1 (hle ha)

theorem nonempty_algHom_of_lift_eq_zero {R : Type*} [Ring R] [Algebra F R] {d r m : ℕ}
    (P : Fin r → FreeAlgebra F (Fin d)) (φ : FreeAlgebra F (Fin d) →ₐ[F] R)
    (hφ : Function.Surjective φ) (hker : ∀ a, φ a = 0 → a ∈ TwoSidedIdeal.span (Set.range P))
    (C : Fin d → Matrix (Fin m) (Fin m) F) (hC : ∀ i, FreeAlgebra.lift F C (P i) = 0) :
    Nonempty (R →ₐ[F] Matrix (Fin m) (Fin m) F) := by
  have key : ∀ a b, φ a = φ b → FreeAlgebra.lift F C a = FreeAlgebra.lift F C b := by
    intro a b hab
    have h := lift_eq_zero_of_mem_span hC (hker (a - b) (by rw [map_sub, hab, sub_self]))
    rwa [map_sub, sub_eq_zero] at h
  set g := Function.surjInv hφ with hg
  have hφg : ∀ x, φ (g x) = x := Function.surjInv_eq hφ
  refine ⟨{ toFun := fun x => FreeAlgebra.lift F C (g x),
            map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_, commutes' := ?_ }⟩
  · change FreeAlgebra.lift F C (g 1) = 1
    rw [key (g 1) 1 (by rw [hφg, map_one]), map_one]
  · intro x y
    change FreeAlgebra.lift F C (g (x * y)) =
      FreeAlgebra.lift F C (g x) * FreeAlgebra.lift F C (g y)
    rw [key (g (x * y)) (g x * g y) (by rw [hφg, map_mul, hφg, hφg]), map_mul]
  · change FreeAlgebra.lift F C (g 0) = 0
    rw [key (g 0) 0 (by rw [hφg, map_zero]), map_zero]
  · intro x y
    change FreeAlgebra.lift F C (g (x + y)) =
      FreeAlgebra.lift F C (g x) + FreeAlgebra.lift F C (g y)
    rw [key (g (x + y)) (g x + g y) (by rw [hφg, map_add, hφg, hφg]), map_add]
  · intro c
    rw [key (g (algebraMap F R c)) (algebraMap F _ c) (by rw [hφg, AlgHom.commutes]),
      AlgHom.commutes]

theorem exists_lift_eq_zero_of_algHom {R : Type*} [Ring R] [Algebra F R] {d r m : ℕ}
    (P : Fin r → FreeAlgebra F (Fin d)) (φ : FreeAlgebra F (Fin d) →ₐ[F] R)
    (hker : ∀ a ∈ TwoSidedIdeal.span (Set.range P), φ a = 0)
    (ρ : R →ₐ[F] Matrix (Fin m) (Fin m) F) :
    ∃ C : Fin d → Matrix (Fin m) (Fin m) F, ∀ i, FreeAlgebra.lift F C (P i) = 0 := by
  refine ⟨fun k => ρ (φ (FreeAlgebra.ι F k)), fun i => ?_⟩
  have h : FreeAlgebra.lift F (fun k => ρ (φ (FreeAlgebra.ι F k))) = ρ.comp φ :=
    FreeAlgebra.hom_ext (funext fun k => by simp)
  rw [h, AlgHom.comp_apply, hker _ (TwoSidedIdeal.subset_span ⟨i, rfl⟩), map_zero]

theorem mem_representationDimensions_iff {R : Type*} [Ring R] [Algebra F R] {d r : ℕ}
    (P : Fin r → FreeAlgebra F (Fin d)) (φ : FreeAlgebra F (Fin d) →ₐ[F] R)
    (hφ : Function.Surjective φ) (hker : ∀ a, φ a = 0 ↔ a ∈ TwoSidedIdeal.span (Set.range P))
    (m : ℕ) :
    Nonempty (R →ₐ[F] Matrix (Fin m) (Fin m) F) ↔
      ∃ C : Fin d → Matrix (Fin m) (Fin m) F, ∀ i, FreeAlgebra.lift F C (P i) = 0 := by
  constructor
  · rintro ⟨ρ⟩
    exact exists_lift_eq_zero_of_algHom P φ (fun a ha => (hker a).2 ha) ρ
  · rintro ⟨C, hC⟩
    exact nonempty_algHom_of_lift_eq_zero P φ hφ (fun a ha => (hker a).1 ha) C hC

theorem exists_lift_eq_zero_add {d r p q : ℕ} (P : Fin r → FreeAlgebra F (Fin d))
    (hp : ∃ C : Fin d → Matrix (Fin p) (Fin p) F, ∀ i, FreeAlgebra.lift F C (P i) = 0)
    (hq : ∃ C : Fin d → Matrix (Fin q) (Fin q) F, ∀ i, FreeAlgebra.lift F C (P i) = 0) :
    ∃ C : Fin d → Matrix (Fin (p + q)) (Fin (p + q)) F, ∀ i, FreeAlgebra.lift F C (P i) = 0 := by
  obtain ⟨C, hC⟩ := hp
  obtain ⟨E, hE⟩ := hq
  exact ⟨fun k => blockSum rfl (C k, E k), lift_blockSum_eq_zero rfl P C E hC hE⟩

theorem exists_lift_eq_zero_zero {d r : ℕ} (P : Fin r → FreeAlgebra F (Fin d)) :
    ∃ C : Fin d → Matrix (Fin 0) (Fin 0) F, ∀ i, FreeAlgebra.lift F C (P i) = 0 :=
  ⟨0, fun _ => Subsingleton.elim _ _⟩

theorem exists_lift_eq_zero_mul {d r p : ℕ} (P : Fin r → FreeAlgebra F (Fin d))
    (hp : ∃ C : Fin d → Matrix (Fin p) (Fin p) F, ∀ i, FreeAlgebra.lift F C (P i) = 0)
    (k : ℕ) :
    ∃ C : Fin d → Matrix (Fin (k * p)) (Fin (k * p)) F, ∀ i, FreeAlgebra.lift F C (P i) = 0 := by
  induction k with
  | zero =>
    rw [Nat.zero_mul]
    exact exists_lift_eq_zero_zero P
  | succ k ih =>
    rw [Nat.succ_mul]
    exact exists_lift_eq_zero_add P ih hp

end B0112
