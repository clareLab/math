module

public import B0198.RamifiedCharacters.Algebra.Restriction
import Mathlib.Tactic.Ring

public section

namespace B0198.RamifiedCharacters

variable {M N : Type} [AddCommGroup M] [Module Binary M] [AddCommGroup N] [Module Binary N]

theorem binary_map (f : M →+ N) (r : Binary) (x : M) : f (r • x) = r • f x := by
  have hb : ∀ t : Binary, t = 0 ∨ t = 1 := by decide
  rcases hb r with rfl | rfl <;> simp

theorem binary_sum (x : M) : x + x = 0 := by
  have h : (1 : Binary) + 1 = 0 := by decide
  simpa only [add_smul, one_smul, zero_smul] using congrArg (fun r : Binary => r • x) h

theorem affine_isometries : Statements.AffineIsometries := by
  intro G M _ _ _ a h₁ hρ hf hs hd hp hq
  have hb (g : G) (x y : M) : a.B (a.ρ g x) (a.ρ g y) = a.B x y := by
    have e := hq g (x + y)
    rw [map_add, hp, hp, hq, hq] at e
    exact add_left_cancel e
  have he : a.f 1 = 0 := by
    have e := hf 1 1
    rw [one_mul, h₁, binary_sum] at e
    exact e
  refine ⟨AffineAction.trivial_act ⟨he, h₁⟩, ?_, ?_⟩
  · rintro g h ⟨c, x, r⟩
    simp only [AffineAction.act, hf, hp, hq, hρ, map_add, AddMonoidHom.add_apply,
      hb, binary_map, smul_add, smul_eq_mul, Prod.mk.injEq]
    exact ⟨by ring, by abel, trivial⟩
  · rintro g ⟨c, x, r⟩ ⟨d, y, s⟩
    simp only [AffineAction.form, AffineAction.act, map_add, AddMonoidHom.add_apply,
      binary_map, AddMonoidHom.smul_apply, smul_eq_mul, hd, hb]
    rw [hs (a.ρ g x) (a.f g)]
    calc
      _ = c * s + d * r + a.B x y +
        ((a.B (a.f g) (a.ρ g x) * s + a.B (a.f g) (a.ρ g y) * r + r * s * a.Q (a.f g)) +
         (a.B (a.f g) (a.ρ g x) * s + a.B (a.f g) (a.ρ g y) * r + r * s * a.Q (a.f g))) := by
          ring
      _ = _ := by rw [binary_sum, add_zero]

theorem crossed_coordinates : Statements.CrossedCoordinates := by
  intro G M _ _ _ a z hf hz g h
  have e : a.component z h + (z h).2.2 • a.f h = (z h).2.1 := by
    rw [AffineAction.component, add_assoc, binary_sum, add_zero]
  rw [e]
  simp only [AffineAction.component, hz g h, AffineAction.act, Prod.fst_add, Prod.snd_add,
    hf, map_add, binary_map, add_smul, smul_add]
  refine ⟨trivial, ?_, by abel⟩
  conv_rhs => rw [← add_zero (_ + _), ← binary_sum ((z h).2.2 • a.f g)]
  abel

end B0198.RamifiedCharacters
