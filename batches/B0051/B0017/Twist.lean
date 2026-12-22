module

public import B0017.Shift

@[expose] public section

namespace B0017.Z4Cube
open B0017.Statements
open Finset
noncomputable section

variable {E : Type} [AddCommGroup E] {H : Label → AddSubgroup (W × E)}

theorem digits_add (i : Label) (x y : W × E) :
    digits E i (x+y+lift E (carryCocycle i (proj x) (proj y))) = digits E i x + digits E i y :=
  Prod.ext (digitEquiv_add i x.1 y.1) (add_zero _)

def twistedSubgroup (exp : ∀ t : E, t+t = 0) (k : Label) (w t : V)
    (nz : w ≠ 0) (on_ : ortho k w) (off : ¬ ortho k t)
    (L : AddSubgroup (W × E)) (shape : (projImage L : Set V) = plane k) :
    AddSubgroup ((V × V) × E) where
  carrier := {u | shift w t ((digits E k).symm u) ∈ L}
  zero_mem' := by
    have eq : digits E k 0 = 0 :=
      Prod.ext ((show ∀ j, digitEquiv j 0 = 0 by decide +kernel) k) rfl
    change shift w t ((digits E k).symm 0) ∈ L
    rw [← eq, Equiv.symm_apply_apply, shift, map_zero, pointIndicator, ite_eq_right (Ne.symm nz),
      map_zero, add_zero]
    exact L.zero_mem
  neg_mem' := by
    intro x hx
    have neg : -x = x := by
      apply neg_eq_of_add_eq_zero_right
      exact Prod.ext (Prod.ext (twice _) (twice _)) (exp _)
    rwa [neg]
  add_mem' := by
    intro u v
    obtain ⟨x, rfl⟩ := (digits E k).surjective u
    obtain ⟨y, rfl⟩ := (digits E k).surjective v
    simp only [Set.mem_ofPred_eq, Equiv.symm_apply_apply, ← digits_add]
    intro hx hy
    have eq (z : W × E) (hz : shift w t z ∈ L) : ortho k (proj z) := by
      change proj z ∈ plane k
      rw [← shape]
      exact ⟨_, hz, proj_shift w t z⟩
    have mem : shiftedCocycle k w t (proj x) (proj y) ∈ (projImage L : Set V) := by
      rw [shape]
      exact ortho_shiftedCocycle k w t nz on_ off _ _ (eq x hx) (eq y hy)
    have hmem := L.add_mem (L.add_mem hx hy) (double_mem exp mem)
    have id := shift_add k w t (shift w t x) (shift w t y)
    dsimp only at id
    rw [shift_twice, shift_twice, proj_shift, proj_shift] at id
    rw [id]
    exact hmem

theorem transverse : ∀ (i k : Label), i ≠ k → ∃ t, ortho i t ∧ ¬ ortho k t := by
  decide +kernel

theorem parallel : ∀ k t u, ¬ ortho k t → ¬ ortho k u → ortho k (t+u) := by
  decide +kernel

variable (exp : ∀ t : E, t + t = 0) (al : PlaneImages H)
variable {k : Label} {w t : V} (nz : w ≠ 0) (on_ : ortho k w) (off : ¬ ortho k t)

def twistedFamily (l : Label) : AddSubgroup ((V × V) × E) :=
  if h : l = k then twistedSubgroup exp k w t nz on_ off (H k) (al k)
  else binaryImage exp k (H l) (by rw [al]; exact fun he => h (distinct he))

theorem twistedFamily_mem (l : Label) (x : W × E) :
    digits E k x ∈ twistedFamily exp al nz on_ off l ↔
      (if l = k then shift w t x else x) ∈ H l := by
  unfold twistedFamily
  split
  · next h =>
    subst l
    change shift w t ((digits E k).symm (digits E k x)) ∈ H k ↔ _
    rw [Equiv.symm_apply_apply]
  · exact digits_mem _ _ _ _ _

end
end B0017.Z4Cube
