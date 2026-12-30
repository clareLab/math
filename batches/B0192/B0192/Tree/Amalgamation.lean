module

public import B0192.Tree.CosetGraph
public import Mathlib.GroupTheory.QuotientGroup.Basic

@[expose] public section

namespace B0192

universe u

variable {A B G : Type u} [Group A] [Group B] [Group G]

def affineTranslation (c : G → ℤ) : G →* Equiv.Perm (G → ℤ) where
  toFun g :=
    { toFun := fun f x => f (x * g) + c (x * g) - c x
      invFun := fun f x => f (x * g⁻¹) + c (x * g⁻¹) - c x
      left_inv := fun f => funext fun x => by simp
      right_inv := fun f => funext fun x => by simp }
  map_one' := by
    apply Equiv.ext
    intro f
    funext x
    simp
  map_mul' := by
    intro a b
    apply Equiv.ext
    intro f
    funext x
    simp [mul_assoc]

structure IsAmalgam (l : A →* G) (r : B →* G) (a : A) (b : B) : Prop where
  eq : l a = r b
  induction : ∀ P : G → Prop, (∀ x, P (l x)) → (∀ y, P (r y)) →
    (∀ x y, P x → P y → P (x * y)) → ∀ g, P g
  lift : ∀ (H : Type u) [Group H] (p : A →* H) (q : B →* H), p a = q b →
    ∃ t : G →* H, (∀ x, t (l x) = p x) ∧ ∀ y, t (r y) = q y

namespace IsAmalgam

variable {l : A →* G} {r : B →* G} {a : A} {b : B} (h : IsAmalgam l r a b)

include h

theorem potential (c : G → ℤ) (hc : ∀ g, c (g * l a) = c g) :
    ∃ p : G → ℤ, (∀ g, ∀ x ∈ l.range, p (g * x) = p g) ∧
      ∀ g, ∀ x ∈ r.range, p (g * x) + c (g * x) = p g + c g := by
  let L := (affineTranslation (0 : G → ℤ)).comp l
  let R := (affineTranslation c).comp r
  have he : L a = R b := by
    apply Equiv.ext
    intro f
    funext x
    simp [L, R, affineTranslation, ← h.eq, hc]
  obtain ⟨t, hl, hr⟩ := h.lift _ L R he
  have ht (g : G) (f : G → ℤ) (x : G) : t g f x = t g 0 x + f (x * g) := by
    revert f x
    refine h.induction (fun g => ∀ (f : G → ℤ) (x : G), t g f x = t g 0 x + f (x * g))
      ?_ ?_ ?_ g
    · intro v f x
      rw [hl]
      simp [L, affineTranslation]
    · intro v f x
      rw [hr]
      simp [R, affineTranslation]
      omega
    · intro y z hy hz f x
      rw [map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hy, hy (t z 0), hz f,
        add_assoc, mul_assoc]
  refine ⟨fun g => -t g 0 1, ?_, ?_⟩
  · rintro g _ ⟨x, rfl⟩
    change -t (g * l x) 0 1 = -t g 0 1
    rw [map_mul, Equiv.Perm.mul_apply, ht, one_mul, hl]
    simp [L, affineTranslation]
  rintro g _ ⟨x, rfl⟩
  change -t (g * r x) 0 1 + c (g * r x) = -t g 0 1 + c g
  rw [map_mul, Equiv.Perm.mul_apply, ht, one_mul, hr]
  simp [R, affineTranslation]
  omega

theorem isTree : (cosetGraph l.range r.range).IsTree := by
  have hc := cosetGraph_connected l.range r.range fun P hl hr =>
    h.induction P (fun x => hl _ ⟨x, rfl⟩) (fun y => hr _ ⟨y, rfl⟩)
  refine { hc with isAcyclic := cosetGraph_acyclic _ _ ?_ }
  exact fun c he => h.potential c fun g => he g _ ⟨⟨a, rfl⟩, ⟨b, h.eq.symm⟩⟩

theorem intersection : l.range ⊓ r.range = Subgroup.zpowers (l a) := by
  classical
  refine le_antisymm ?_ (Subgroup.zpowers_le.mpr ⟨⟨a, rfl⟩, ⟨b, h.eq.symm⟩⟩)
  let N := Subgroup.zpowers (l a)
  let c (g : G) : ℤ := if g ∈ N then 1 else 0
  have he (g) : c (g * l a) = c g := by
    unfold c
    have hh : l a ∈ N := Subgroup.mem_zpowers _
    have hi : g * l a ∈ N ↔ g ∈ N :=
      ⟨fun h => by simpa using N.mul_mem h (N.inv_mem hh), fun h => N.mul_mem h hh⟩
    simp [hi]
  obtain ⟨p, hp, hp'⟩ := h.potential c he
  intro g hg
  have hh := hp' 1 g hg.2
  rw [hp 1 g hg.1, add_right_inj, one_mul] at hh
  by_contra hn
  simp [c, N, hn] at hh

end IsAmalgam

end B0192
