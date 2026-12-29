module

public import B0188.ProP.RowEquivalence
public import B0188.LinearAlgebra.GradedTransition

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open MonoidAlgebra

universe u v w z t

variable {k : Type u} [Field k] {C : Type v} [Group C] [Fintype C]
  {Q : Type w} [Group Q] (π : C →* Q) {V : Type z} [AddCommGroup V] [Module k V]
  (ρ : C →* Module.End k V) {a b c : ℕ}

local notation "B" => MonoidAlgebra k C

variable {n : ℕ} (F : GradedDifferential k n k V)

structure EquivariantDifferential (ρ : C →* Module.End k V)
    (F : GradedDifferential k n k V) : Prop where
  proj : ∀ i g x, F.proj i (ρ g x) = ρ g (F.proj i x)
  differential : ∀ g x, F.d (ρ g x) = ρ g (F.d x)
  aug : ∀ g x, F.aug (ρ g x) = F.aug x

namespace RowModule

variable [Fintype Q] {π ρ F} {T : Mat (MonoidAlgebra k C) a b}
  {A : Mat (MonoidAlgebra k Q) a b} (hT : T.map (mapDomainAlgHom k k π) = A)
  (hf : EquivariantDifferential ρ F)

local notation "S" => MonoidAlgebra k Q
local notation "Y" => RowModule π ρ T
local notation "Z" => RowModule (MonoidHom.id Q) (1 : Q →* Module.End k k) A

def differential (hT : T.map (mapDomainAlgHom k k π) = A) (hf : EquivariantDifferential ρ F) :
    GradedDifferential S n Z Y where
  proj i := map (F.proj i) (end_mem _ (hf.proj i))
  d := map F.d (end_mem _ hf.differential)
  aug := map F.aug (map_mem π (fun _ => rfl) hT _ hf.aug)
  bound := F.bound
  idem i x := ext fun j q => F.idem i (coordinates x j q)
  bounded i hi x := by
    refine ext fun j q => ?_
    rw [coordinates_map, F.bounded i hi, map_zero]
    rfl
  nilpotent := by
    let d : Module.End S Y := map F.d (end_mem _ hf.differential)
    have h (m : ℕ) (x : Y) (j : Fin b) (q : Q) :
        coordinates ((d ^ m) x) j q = (F.d ^ m) (coordinates x j q) := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', mul_apply_eq_comp, pow_succ' F.d, mul_apply_eq_comp]
        change F.d (coordinates ((d ^ m) x) j q) = _
        rw [ih]
    refine LinearMap.ext fun x => ext fun i q => ?_
    change coordinates ((d ^ (n + 1)) x) i q = coordinates (0 : Y) i q
    rw [h, F.nilpotent, LinearMap.zero_apply, map_zero]
    rfl
  lower m i x := by
    let d : Module.End S Y := map F.d (end_mem _ hf.differential)
    have h (y : Y) (j : Fin b) (q : Q) :
        coordinates ((d ^ m) y) j q = (F.d ^ m) (coordinates y j q) := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', mul_apply_eq_comp, pow_succ' F.d, mul_apply_eq_comp]
        change F.d (coordinates ((d ^ m) y) j q) = _
        rw [ih]
    refine ext fun j q => ?_
    rw [coordinates_map, h, h, coordinates_map, F.lower]
  bottom x := by
    refine ext fun i q => ?_
    rw [coordinates_map, coordinates_map, F.bottom, map_zero]
    rfl
  aug_d x := by
    refine ext fun i q => ?_
    rw [coordinates_map, coordinates_map, F.aug_d, map_zero]
    rfl
  onto z := by
    obtain ⟨y, hy⟩ := mem z
    choose v hv he using fun i q => F.onto (y i q)
    let w := rowAction π ρ T v
    let x : Y := ofMem w (LinearMap.mem_range_self _ _)
    refine ⟨x, ?_, ?_⟩
    · have h := rowAction_natural π ρ ρ (F.proj 0) (hf.proj 0) T v
      simp only [hv] at h
      exact ext fun i q => congrFun (congrFun h.symm i) q
    · have h := rowAction_map π ρ π (MonoidHom.id Q) (fun _ => rfl)
        (1 : Q →* Module.End k k) F.aug hf.aug T v
      rw [hT] at h
      simp only [he, hy] at h
      exact ext fun i q => congrFun (congrFun h.symm i) q

end RowModule

end B0188
