module

public import B0188.ProP.RowLifting
public import Mathlib.RepresentationTheory.Basic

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

def rowRepresentation (T : Mat B a b) :
    Representation k Q (LinearMap.range (rowAction π ρ T)) where
  toFun g :=
    { toFun := fun x => ⟨fun i q => x.val i (q * g), by
        obtain ⟨_, y, rfl⟩ := x
        exact ⟨_, rowAction_translate π ρ T y g⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    refine LinearMap.ext fun x => Subtype.ext (funext fun i => funext fun q => ?_)
    exact congrArg (x.val i) (mul_one q)
  map_mul' g h := by
    refine LinearMap.ext fun x => Subtype.ext (funext fun i => funext fun q => ?_)
    exact congrArg (x.val i) (mul_assoc q g h).symm

abbrev RowModule (T : Mat B a b) := (rowRepresentation π ρ T).asModule

namespace RowModule

variable {π ρ}
variable {T : Mat (MonoidAlgebra k C) a b}

def coordinates : RowModule π ρ T →ₗ[k] (Fin b → Q → V) :=
  (LinearMap.range (rowAction π ρ T)).subtype ∘ₗ (rowRepresentation π ρ T).asModuleEquiv

theorem mem (x : RowModule π ρ T) : coordinates x ∈ LinearMap.range (rowAction π ρ T) :=
  ((rowRepresentation π ρ T).asModuleEquiv x).property

theorem ext {x y : RowModule π ρ T} (h : ∀ i q, coordinates x i q = coordinates y i q) : x = y :=
  (rowRepresentation π ρ T).asModuleEquiv.injective (Subtype.ext (funext fun i => funext (h i)))

def ofMem (x : Fin b → Q → V) (hx : x ∈ LinearMap.range (rowAction π ρ T)) : RowModule π ρ T :=
  (rowRepresentation π ρ T).asModuleEquiv.symm ⟨x, hx⟩

theorem coordinates_ofMem (x : Fin b → Q → V) (hx : x ∈ LinearMap.range (rowAction π ρ T)) :
    coordinates (ofMem x hx) = x := rfl

theorem coordinates_single (g : Q) (t : k) (x : RowModule π ρ T) (i : Fin b) (q : Q) :
    coordinates (single g t • x) i q = t • coordinates x i (q * g) := by
  rw [coordinates, LinearMap.comp_apply, LinearEquiv.coe_coe, Representation.asModuleEquiv_map_smul,
    Representation.asAlgebraHom_single]
  rfl

variable {W : Type t} [AddCommGroup W] [Module k W] {D : Type*} [Group D] [Fintype D]
  {σ : D →* Module.End k W} {ψ : D →* Q} {L : Mat (MonoidAlgebra k D) a b}

def map (f : V →ₗ[k] W)
    (hf : ∀ x : RowModule π ρ T, (fun i q => f (coordinates x i q)) ∈
      LinearMap.range (rowAction ψ σ L)) :
    RowModule π ρ T →ₗ[MonoidAlgebra k Q] RowModule ψ σ L where
  toFun x := ofMem _ (hf x)
  map_add' x y := by
    apply ext
    intro i q
    simp only [map_add, coordinates_ofMem, Pi.add_apply]
  map_smul' r x := by
    rw [RingHom.id_apply]
    induction r using induction_linear with
    | zero =>
      rw [zero_smul, zero_smul]
      apply ext
      intro i q
      simp only [coordinates_ofMem, map_zero, Pi.zero_apply]
    | add r s hr hs =>
      rw [add_smul, add_smul, ← hr, ← hs]
      apply ext
      intro i q
      simp only [coordinates_ofMem, map_add, Pi.add_apply]
    | single g t =>
      apply ext
      intro i q
      rw [coordinates_ofMem, coordinates_single, coordinates_single, coordinates_ofMem, map_smul]

theorem coordinates_map (f : V →ₗ[k] W)
    (hf : ∀ x : RowModule π ρ T, (fun i q => f (coordinates x i q)) ∈
      LinearMap.range (rowAction ψ σ L)) (x : RowModule π ρ T) (i : Fin b) (q : Q) :
    coordinates (map f hf x) i q = f (coordinates x i q) := rfl

theorem map_mem (τ : C →* D) (hπ : ∀ g, ψ (τ g) = π g)
    (hT : T.map (mapDomainAlgHom k k τ) = L)
    (f : V →ₗ[k] W) (hf : ∀ g v, f (ρ g v) = σ (τ g) (f v)) (x : RowModule π ρ T) :
    (fun i q => f (coordinates x i q)) ∈ LinearMap.range (rowAction ψ σ L) := by
  obtain ⟨y, hy⟩ := mem x
  rw [← hT, ← hy]
  exact ⟨_, rowAction_map π ρ τ ψ hπ σ f hf T y⟩

theorem end_mem (f : Module.End k V) (hf : ∀ g v, f (ρ g v) = ρ g (f v))
    (x : RowModule π ρ T) :
    (fun i q => f (coordinates x i q)) ∈ LinearMap.range (rowAction π ρ T) := by
  obtain ⟨y, hy⟩ := mem x
  rw [← hy]
  exact ⟨_, rowAction_natural π ρ ρ f hf T y⟩

end RowModule

end B0188

