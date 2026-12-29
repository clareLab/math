module

public import Mathlib.Algebra.Ring.MinimalAxioms
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0177

universe u

@[ext]
structure UpperTriangular (K : Type u) where
  d₁ : K
  d₂ : K
  e : K

namespace UpperTriangular

variable {K : Type u} [Field K]

instance : Zero (UpperTriangular K) := ⟨⟨0, 0, 0⟩⟩

instance : One (UpperTriangular K) := ⟨⟨1, 1, 0⟩⟩

instance : Add (UpperTriangular K) := ⟨fun s t => ⟨s.d₁ + t.d₁, s.d₂ + t.d₂, s.e + t.e⟩⟩

instance : Neg (UpperTriangular K) := ⟨fun s => ⟨-s.d₁, -s.d₂, -s.e⟩⟩

instance : Mul (UpperTriangular K) :=
  ⟨fun s t => ⟨s.d₁ * t.d₁, s.d₂ * t.d₂, s.d₁ * t.e + s.e * t.d₂⟩⟩

section Projections

variable (s t : UpperTriangular K)

@[simp] theorem zero_d₁ : (0 : UpperTriangular K).d₁ = 0 := rfl
@[simp] theorem zero_d₂ : (0 : UpperTriangular K).d₂ = 0 := rfl
@[simp] theorem zero_e : (0 : UpperTriangular K).e = 0 := rfl
@[simp] theorem one_d₁ : (1 : UpperTriangular K).d₁ = 1 := rfl
@[simp] theorem one_d₂ : (1 : UpperTriangular K).d₂ = 1 := rfl
@[simp] theorem one_e : (1 : UpperTriangular K).e = 0 := rfl
@[simp] theorem add_d₁ : (s + t).d₁ = s.d₁ + t.d₁ := rfl
@[simp] theorem add_d₂ : (s + t).d₂ = s.d₂ + t.d₂ := rfl
@[simp] theorem add_e : (s + t).e = s.e + t.e := rfl
@[simp] theorem neg_d₁ : (-s).d₁ = -s.d₁ := rfl
@[simp] theorem neg_d₂ : (-s).d₂ = -s.d₂ := rfl
@[simp] theorem neg_e : (-s).e = -s.e := rfl
@[simp] theorem mul_d₁ : (s * t).d₁ = s.d₁ * t.d₁ := rfl
@[simp] theorem mul_d₂ : (s * t).d₂ = s.d₂ * t.d₂ := rfl
@[simp] theorem mul_e : (s * t).e = s.d₁ * t.e + s.e * t.d₂ := rfl

end Projections

instance : Ring (UpperTriangular K) := Ring.ofMinimalAxioms
  (fun _ _ _ => by ext <;> simp <;> ring)
  (fun _ => by ext <;> simp)
  (fun _ => by ext <;> simp)
  (fun _ _ _ => by ext <;> simp <;> ring)
  (fun _ => by ext <;> simp)
  (fun _ => by ext <;> simp)
  (fun _ _ _ => by ext <;> simp <;> ring)
  (fun _ _ _ => by ext <;> simp <;> ring)

def scalarHom : K →+* UpperTriangular K where
  toFun c := ⟨c, c, 0⟩
  map_one' := rfl
  map_mul' c d := by ext <;> simp
  map_zero' := rfl
  map_add' c d := by ext <;> simp

instance : Algebra K (UpperTriangular K) :=
  RingHom.toAlgebra' scalarHom (fun c s => by ext <;> simp [scalarHom] <;> ring)

theorem algebraMap_def (c : K) : algebraMap K (UpperTriangular K) c = ⟨c, c, 0⟩ := rfl

end UpperTriangular

end B0177
