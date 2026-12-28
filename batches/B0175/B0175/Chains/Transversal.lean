module

public import Mathlib.GroupTheory.Complement

@[expose] public section

namespace B0175

variable {G : Type*} [Group G] {H : Subgroup G} {T : Set G}
  (hT : Subgroup.IsComplement (H : Set G) T)

noncomputable def cosetPart (g : G) : H :=
  ⟨((hT.equiv g).1 : G), (hT.equiv g).1.2⟩

noncomputable def transversalPart (g : G) : T :=
  (hT.equiv g).2

theorem cosetPart_mul_transversalPart (g : G) :
    (cosetPart hT g : G) * transversalPart hT g = g :=
  hT.equiv_fst_mul_equiv_snd g

theorem coe_cosetPart_mul (h : H) (g : G) :
    (cosetPart hT (h * g) : G) = h * cosetPart hT g := by
  show ((hT.equiv (h * g)).1 : G) = h * ((hT.equiv g).1 : G)
  rw [hT.equiv_mul_left h g]
  rfl

theorem cosetPart_mul (h : H) (g : G) : cosetPart hT (h * g) = h * cosetPart hT g :=
  Subtype.ext (coe_cosetPart_mul hT h g)

theorem transversalPart_mul (h : H) (g : G) :
    transversalPart hT (h * g) = transversalPart hT g := by
  show (hT.equiv (h * g)).2 = (hT.equiv g).2
  rw [hT.equiv_mul_left h g]

theorem equiv_mul_of_mem (h : H) (t : T) : hT.equiv (h * t) = (⟨h, h.2⟩, t) :=
  hT.equiv.apply_symm_apply (⟨h, h.2⟩, t)

theorem cosetPart_mul_of_mem (h : H) (t : T) : cosetPart hT (h * t) = h := by
  apply Subtype.ext
  show ((hT.equiv (h * t)).1 : G) = h
  rw [equiv_mul_of_mem]

theorem transversalPart_mul_of_mem (h : H) (t : T) : transversalPart hT (h * t) = t := by
  show (hT.equiv (h * t)).2 = t
  rw [equiv_mul_of_mem]

theorem cosetPart_transversal (t : T) : cosetPart hT t = 1 := by
  have h := cosetPart_mul_of_mem hT 1 t
  rwa [OneMemClass.coe_one, one_mul] at h

theorem transversalPart_transversal (t : T) : transversalPart hT t = t := by
  have h := transversalPart_mul_of_mem hT 1 t
  rwa [OneMemClass.coe_one, one_mul] at h

end B0175
