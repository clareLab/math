module

public import B0192.Tree.TwoSyllables

@[expose] public section

namespace B0192

universe u

variable {A B C G : Type u} [Group A] [Group B] [Group C] [Group G]

structure IsGroupPushout (i : C →* A) (j : C →* B) (l : A →* G) (r : B →* G) : Prop where
  eq : ∀ c, l (i c) = r (j c)
  induction : ∀ P : G → Prop, (∀ a, P (l a)) → (∀ b, P (r b)) →
    (∀ x y, P x → P y → P (x * y)) → ∀ g, P g
  lift : ∀ (H : Type u) [Group H] (p : A →* H) (q : B →* H), (∀ c, p (i c) = q (j c)) →
    ∃ t : G →* H, (∀ a, t (l a) = p a) ∧ ∀ b, t (r b) = q b

theorem exists_amalgam_embeddings {D : Bool → Type u} [∀ b, Group (D b)]
    (f : ∀ b, C →* D b) (hf : ∀ b, Function.Injective (f b)) :
    ∃ (H : Type u) (_ : Group H) (p : D false →* H) (q : D true →* H),
      Function.Injective p ∧ Function.Injective q ∧ ∀ c, p (f false c) = q (f true c) := by
  refine ⟨Monoid.PushoutI f, inferInstance, Monoid.PushoutI.of (φ := f) false,
    Monoid.PushoutI.of (φ := f) true, Monoid.PushoutI.of_injective hf false,
    Monoid.PushoutI.of_injective hf true, fun c => ?_⟩
  exact (Monoid.PushoutI.of_apply_eq_base f false c).trans
    (Monoid.PushoutI.of_apply_eq_base f true c).symm

namespace IsGroupPushout

variable {i : C →* A} {j : C →* B} {l : A →* G} {r : B →* G}
  (h : IsGroupPushout i j l r)

include h

theorem symm : IsGroupPushout j i r l := by
  refine ⟨fun c => (h.eq c).symm, fun P hr hl => h.induction P hl hr, ?_⟩
  intro H _ p q he
  obtain ⟨f, hf, hg⟩ := h.lift H q p (fun c => (he c).symm)
  exact ⟨f, hg, hf⟩

theorem injective (hi : Function.Injective i) (hj : Function.Injective j) :
    Function.Injective l ∧ Function.Injective r := by
  let D : Bool → Type u := Bool.rec (motive := fun _ => Type u) A B
  let _ : ∀ b, Group (D b) := Bool.rec (motive := fun b => Group (D b))
    (inferInstance : Group A) (inferInstance : Group B)
  let f : ∀ b, C →* D b := Bool.rec (motive := fun b => C →* D b) i j
  have hf : ∀ b, Function.Injective (f b) := by
    rintro (_ | _)
    · exact hi
    · exact hj
  obtain ⟨H, _, p, q, hp, hq, he⟩ := exists_amalgam_embeddings (D := D) f hf
  obtain ⟨t, ht, hu⟩ := h.lift H p q he
  exact ⟨fun x y e => hp ((ht x).symm.trans ((congrArg t e).trans (ht y))),
    fun x y e => hq ((hu x).symm.trans ((congrArg t e).trans (hu y)))⟩

theorem potential (c : G → ℤ) (hc : ∀ g z, c (g * l (i z)) = c g) :
    ∃ p : G → ℤ, (∀ g, ∀ x ∈ l.range, p (g * x) = p g) ∧
      ∀ g, ∀ x ∈ r.range, p (g * x) + c (g * x) = p g + c g := by
  let L := (affineTranslation (0 : G → ℤ)).comp l
  let R := (affineTranslation c).comp r
  have he (z) : L (i z) = R (j z) := by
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
  exact fun c he => h.potential c fun g z => he g _ ⟨⟨i z, rfl⟩, ⟨j z, (h.eq z).symm⟩⟩

theorem intersection : l.range ⊓ r.range = (l.comp i).range := by
  classical
  refine le_antisymm ?_ ?_
  · let N := (l.comp i).range
    let c (g : G) : ℤ := if g ∈ N then 1 else 0
    have he (g z) : c (g * l (i z)) = c g := by
      have hh : l (i z) ∈ N := ⟨z, rfl⟩
      have hi : g * l (i z) ∈ N ↔ g ∈ N :=
        ⟨fun h => by simpa using N.mul_mem h (N.inv_mem hh), fun h => N.mul_mem h hh⟩
      simp [c, hi]
    obtain ⟨p, hp, hp'⟩ := h.potential c he
    intro g hg
    have hh := hp' 1 g hg.2
    rw [hp 1 g hg.1, add_right_inj, one_mul] at hh
    by_contra hn
    have h0 : c g = 0 := ite_eq_right hn
    have h1 : c 1 = 1 := ite_eq_left N.one_mem
    exact zero_ne_one (h0.symm.trans (hh.trans h1))
  rintro _ ⟨z, rfl⟩
  exact ⟨⟨i z, rfl⟩, ⟨j z, (h.eq z).symm⟩⟩

end IsGroupPushout

end B0192
