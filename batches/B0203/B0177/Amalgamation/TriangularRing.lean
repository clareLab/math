module

public import B0177.Rank.Corner
public import Mathlib.Algebra.Ring.MinimalAxioms
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Algebra.Algebra.Defs

@[expose] public section

namespace B0177

open Matrix

universe u

variable {A₁ A₂ S : Type u} [Ring A₁] [Ring A₂] [Ring S]

@[ext]
structure TriRing (ι₁ : S →+* A₁) (ι₂ : S →+* A₂) where
  a₁ : A₁
  a₂ : A₂
  b₁ : A₁
  b₂ : A₂
  c : S

namespace TriRing

variable {ι₁ : S →+* A₁} {ι₂ : S →+* A₂}

instance : Zero (TriRing ι₁ ι₂) := ⟨⟨0, 0, 0, 0, 0⟩⟩

instance : One (TriRing ι₁ ι₂) := ⟨⟨1, 1, 0, 0, 1⟩⟩

instance : Add (TriRing ι₁ ι₂) :=
  ⟨fun x y => ⟨x.a₁ + y.a₁, x.a₂ + y.a₂, x.b₁ + y.b₁, x.b₂ + y.b₂, x.c + y.c⟩⟩

instance : Neg (TriRing ι₁ ι₂) := ⟨fun x => ⟨-x.a₁, -x.a₂, -x.b₁, -x.b₂, -x.c⟩⟩

instance : Mul (TriRing ι₁ ι₂) :=
  ⟨fun x y => ⟨x.a₁ * y.a₁, x.a₂ * y.a₂, x.a₁ * y.b₁ + x.b₁ * ι₁ y.c,
    x.a₂ * y.b₂ + x.b₂ * ι₂ y.c, x.c * y.c⟩⟩

section Projections

variable (x y : TriRing ι₁ ι₂)

@[simp] theorem zero_a₁ : (0 : TriRing ι₁ ι₂).a₁ = 0 := rfl
@[simp] theorem zero_a₂ : (0 : TriRing ι₁ ι₂).a₂ = 0 := rfl
@[simp] theorem zero_b₁ : (0 : TriRing ι₁ ι₂).b₁ = 0 := rfl
@[simp] theorem zero_b₂ : (0 : TriRing ι₁ ι₂).b₂ = 0 := rfl
@[simp] theorem zero_c : (0 : TriRing ι₁ ι₂).c = 0 := rfl
@[simp] theorem one_a₁ : (1 : TriRing ι₁ ι₂).a₁ = 1 := rfl
@[simp] theorem one_a₂ : (1 : TriRing ι₁ ι₂).a₂ = 1 := rfl
@[simp] theorem one_b₁ : (1 : TriRing ι₁ ι₂).b₁ = 0 := rfl
@[simp] theorem one_b₂ : (1 : TriRing ι₁ ι₂).b₂ = 0 := rfl
@[simp] theorem one_c : (1 : TriRing ι₁ ι₂).c = 1 := rfl
@[simp] theorem add_a₁ : (x + y).a₁ = x.a₁ + y.a₁ := rfl
@[simp] theorem add_a₂ : (x + y).a₂ = x.a₂ + y.a₂ := rfl
@[simp] theorem add_b₁ : (x + y).b₁ = x.b₁ + y.b₁ := rfl
@[simp] theorem add_b₂ : (x + y).b₂ = x.b₂ + y.b₂ := rfl
@[simp] theorem add_c : (x + y).c = x.c + y.c := rfl
@[simp] theorem neg_a₁ : (-x).a₁ = -x.a₁ := rfl
@[simp] theorem neg_a₂ : (-x).a₂ = -x.a₂ := rfl
@[simp] theorem neg_b₁ : (-x).b₁ = -x.b₁ := rfl
@[simp] theorem neg_b₂ : (-x).b₂ = -x.b₂ := rfl
@[simp] theorem neg_c : (-x).c = -x.c := rfl
@[simp] theorem mul_a₁ : (x * y).a₁ = x.a₁ * y.a₁ := rfl
@[simp] theorem mul_a₂ : (x * y).a₂ = x.a₂ * y.a₂ := rfl
@[simp] theorem mul_b₁ : (x * y).b₁ = x.a₁ * y.b₁ + x.b₁ * ι₁ y.c := rfl
@[simp] theorem mul_b₂ : (x * y).b₂ = x.a₂ * y.b₂ + x.b₂ * ι₂ y.c := rfl
@[simp] theorem mul_c : (x * y).c = x.c * y.c := rfl

end Projections

instance : Ring (TriRing ι₁ ι₂) := Ring.ofMinimalAxioms
  (fun x y z => by ext <;> simp [add_assoc])
  (fun x => by ext <;> simp)
  (fun x => by ext <;> simp)
  (fun x y z => by ext <;> simp [map_mul] <;> noncomm_ring)
  (fun x => by ext <;> simp)
  (fun x => by ext <;> simp)
  (fun x y z => by ext <;> simp [map_add] <;> noncomm_ring)
  (fun x y z => by ext <;> simp <;> noncomm_ring)

variable (ι₁ ι₂)

def a₁Hom : TriRing ι₁ ι₂ →+* A₁ where
  toFun := a₁
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def a₂Hom : TriRing ι₁ ι₂ →+* A₂ where
  toFun := a₂
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def cHom : TriRing ι₁ ι₂ →+* S where
  toFun := c
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def emb₁ : A₁ →ₙ+* TriRing ι₁ ι₂ where
  toFun a := ⟨a, 0, 0, 0, 0⟩
  map_mul' a b := by ext <;> simp
  map_zero' := rfl
  map_add' a b := by ext <;> simp

def emb₂ : A₂ →ₙ+* TriRing ι₁ ι₂ where
  toFun a := ⟨0, a, 0, 0, 0⟩
  map_mul' a b := by ext <;> simp
  map_zero' := rfl
  map_add' a b := by ext <;> simp

def embS : S →ₙ+* TriRing ι₁ ι₂ where
  toFun s := ⟨0, 0, 0, 0, s⟩
  map_mul' a b := by ext <;> simp
  map_zero' := rfl
  map_add' a b := by ext <;> simp

def arrow₁ : TriRing ι₁ ι₂ := ⟨0, 0, 1, 0, 0⟩

def arrow₂ : TriRing ι₁ ι₂ := ⟨0, 0, 0, 1, 0⟩

@[simp] theorem emb₁_a₁ (a : A₁) : (emb₁ ι₁ ι₂ a).a₁ = a := rfl
@[simp] theorem emb₁_a₂ (a : A₁) : (emb₁ ι₁ ι₂ a).a₂ = 0 := rfl
@[simp] theorem emb₁_b₁ (a : A₁) : (emb₁ ι₁ ι₂ a).b₁ = 0 := rfl
@[simp] theorem emb₁_b₂ (a : A₁) : (emb₁ ι₁ ι₂ a).b₂ = 0 := rfl
@[simp] theorem emb₁_c (a : A₁) : (emb₁ ι₁ ι₂ a).c = 0 := rfl
@[simp] theorem emb₂_a₁ (a : A₂) : (emb₂ ι₁ ι₂ a).a₁ = 0 := rfl
@[simp] theorem emb₂_a₂ (a : A₂) : (emb₂ ι₁ ι₂ a).a₂ = a := rfl
@[simp] theorem emb₂_b₁ (a : A₂) : (emb₂ ι₁ ι₂ a).b₁ = 0 := rfl
@[simp] theorem emb₂_b₂ (a : A₂) : (emb₂ ι₁ ι₂ a).b₂ = 0 := rfl
@[simp] theorem emb₂_c (a : A₂) : (emb₂ ι₁ ι₂ a).c = 0 := rfl
@[simp] theorem embS_a₁ (s : S) : (embS ι₁ ι₂ s).a₁ = 0 := rfl
@[simp] theorem embS_a₂ (s : S) : (embS ι₁ ι₂ s).a₂ = 0 := rfl
@[simp] theorem embS_b₁ (s : S) : (embS ι₁ ι₂ s).b₁ = 0 := rfl
@[simp] theorem embS_b₂ (s : S) : (embS ι₁ ι₂ s).b₂ = 0 := rfl
@[simp] theorem embS_c (s : S) : (embS ι₁ ι₂ s).c = s := rfl
@[simp] theorem arrow₁_a₁ : (arrow₁ ι₁ ι₂).a₁ = 0 := rfl
@[simp] theorem arrow₁_a₂ : (arrow₁ ι₁ ι₂).a₂ = 0 := rfl
@[simp] theorem arrow₁_b₁ : (arrow₁ ι₁ ι₂).b₁ = 1 := rfl
@[simp] theorem arrow₁_b₂ : (arrow₁ ι₁ ι₂).b₂ = 0 := rfl
@[simp] theorem arrow₁_c : (arrow₁ ι₁ ι₂).c = 0 := rfl
@[simp] theorem arrow₂_a₁ : (arrow₂ ι₁ ι₂).a₁ = 0 := rfl
@[simp] theorem arrow₂_a₂ : (arrow₂ ι₁ ι₂).a₂ = 0 := rfl
@[simp] theorem arrow₂_b₁ : (arrow₂ ι₁ ι₂).b₁ = 0 := rfl
@[simp] theorem arrow₂_b₂ : (arrow₂ ι₁ ι₂).b₂ = 1 := rfl
@[simp] theorem arrow₂_c : (arrow₂ ι₁ ι₂).c = 0 := rfl

theorem emb₁_one_mul_arrow₁ : emb₁ ι₁ ι₂ 1 * arrow₁ ι₁ ι₂ = arrow₁ ι₁ ι₂ := by ext <;> simp

theorem arrow₁_mul_embS_one : arrow₁ ι₁ ι₂ * embS ι₁ ι₂ 1 = arrow₁ ι₁ ι₂ := by ext <;> simp

theorem emb₂_one_mul_arrow₂ : emb₂ ι₁ ι₂ 1 * arrow₂ ι₁ ι₂ = arrow₂ ι₁ ι₂ := by ext <;> simp

theorem arrow₂_mul_embS_one : arrow₂ ι₁ ι₂ * embS ι₁ ι₂ 1 = arrow₂ ι₁ ι₂ := by ext <;> simp

theorem emb₁_mul_arrow₁ (s : S) :
    emb₁ ι₁ ι₂ (ι₁ s) * arrow₁ ι₁ ι₂ = arrow₁ ι₁ ι₂ * embS ι₁ ι₂ s := by ext <;> simp

theorem emb₂_mul_arrow₂ (s : S) :
    emb₂ ι₁ ι₂ (ι₂ s) * arrow₂ ι₁ ι₂ = arrow₂ ι₁ ι₂ * embS ι₁ ι₂ s := by ext <;> simp

theorem emb₁_mul_emb₁_one (a : A₁) : emb₁ ι₁ ι₂ a * emb₁ ι₁ ι₂ 1 = emb₁ ι₁ ι₂ a := by
  rw [← map_mul, mul_one]

theorem emb₂_mul_emb₂_one (a : A₂) : emb₂ ι₁ ι₂ a * emb₂ ι₁ ι₂ 1 = emb₂ ι₁ ι₂ a := by
  rw [← map_mul, mul_one]

theorem embS_one_mul_embS (s : S) : embS ι₁ ι₂ 1 * embS ι₁ ι₂ s = embS ι₁ ι₂ s := by
  rw [← map_mul, one_mul]

theorem emb₁_one_idem : emb₁ ι₁ ι₂ (1 : A₁) * emb₁ ι₁ ι₂ 1 = emb₁ ι₁ ι₂ 1 := by
  rw [← map_mul, mul_one]

theorem emb₂_one_idem : emb₂ ι₁ ι₂ (1 : A₂) * emb₂ ι₁ ι₂ 1 = emb₂ ι₁ ι₂ 1 := by
  rw [← map_mul, mul_one]

theorem embS_one_idem : embS ι₁ ι₂ (1 : S) * embS ι₁ ι₂ 1 = embS ι₁ ι₂ 1 := by
  rw [← map_mul, mul_one]

section Algebra

variable (k : Type*) [CommSemiring k] [Algebra k A₁] [Algebra k A₂] [Algebra k S]

def algebraMapHom : k →+* TriRing ι₁ ι₂ where
  toFun c := ⟨algebraMap k A₁ c, algebraMap k A₂ c, 0, 0, algebraMap k S c⟩
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp

theorem algebraMapHom_commute (h₁ : ∀ c : k, ι₁ (algebraMap k S c) = algebraMap k A₁ c)
    (h₂ : ∀ c : k, ι₂ (algebraMap k S c) = algebraMap k A₂ c) (c : k)
    (x : TriRing ι₁ ι₂) :
    algebraMapHom ι₁ ι₂ k c * x = x * algebraMapHom ι₁ ι₂ k c := by
  ext <;> simp [algebraMapHom, Algebra.commutes, h₁, h₂]

theorem emb₁_algebraMap (c : k) :
    emb₁ ι₁ ι₂ (algebraMap k A₁ c) = algebraMapHom ι₁ ι₂ k c * emb₁ ι₁ ι₂ 1 := by
  ext <;> simp [algebraMapHom]

theorem emb₂_algebraMap (c : k) :
    emb₂ ι₁ ι₂ (algebraMap k A₂ c) = algebraMapHom ι₁ ι₂ k c * emb₂ ι₁ ι₂ 1 := by
  ext <;> simp [algebraMapHom]

theorem embS_algebraMap (c : k) :
    embS ι₁ ι₂ (algebraMap k S c) = algebraMapHom ι₁ ι₂ k c * embS ι₁ ι₂ 1 := by
  ext <;> simp [algebraMapHom]

end Algebra

end TriRing

end B0177
