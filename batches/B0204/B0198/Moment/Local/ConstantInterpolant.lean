module

public import B0198.Moment.Local.Conditions
public import B0198.RamifiedCharacters.Algebra.LocalReplacement
import Mathlib.Tactic.Abel

public section

namespace B0198.Moment.Local

open B0198.RamifiedCharacters

variable {V : Type} [AddCommGroup V] (q : Refinement V)

theorem refinement_zero_left (x : V) : q.B 0 x = 0 := by
  have h := q.add 0 0 x
  rw [add_zero] at h
  exact left_eq_add.mp h

theorem refinement_zero_right (x : V) : q.B x 0 = 0 := by
  rw [q.symm]
  exact refinement_zero_left q x

theorem top_zero_left (y : Coefficients V) : top q 0 y = 0 := by
  simp [top, pair, refinement_zero_left, refinement_zero_right]

theorem cochain_constant (f f' : V) (α : R) :
    cochain q ⟨false, false⟩ ⟨false, false⟩ (f, 0, 0, 0) (f', 0, 0, 0) 0 α = 0 := by
  simp [cochain, contraction, pair, correction, central, translate, bit,
    refinement_zero_left, refinement_zero_right]

theorem constant_local_entry : ConstantLocalEntry := by
  intro G V _ _ _ q a Λ hΛ X c α hX hc crossed shape bits hE hD
  refine ⟨fun g => -pair q (X g) (X g - c g), hX.comp₂ hc fun x y => -pair q x (x - y),
    fun g h => ?_⟩
  have key := local_replacement q a Λ hΛ X c (X - c) α (fun g => (hE g).coefficients) hD
    (fun g => hE g) g h
  have e : X - (X - c) = c := by
    funext g
    simp
  have zero : localCochain q a c c α g h = 0 := by
    have hd : a.diff c g h = 0 := by
      change c g + a.act g (c h) - c (g * h) = 0
      rw [crossed]
      exact sub_self _
    unfold localCochain
    rw [hd, bits g, bits h, sub_self, top_zero_left, shape g, shape h]
    cases a.s g
    · simpa [sign] using cochain_constant q (c g).1 (c h).1 (α g)
    · simpa [sign] using cochain_constant q (c g).1 (-(c h).1) (α g)
  rw [e, zero, sub_zero] at key
  rw [key]
  simp only [Pi.sub_apply]
  abel

end B0198.Moment.Local
