module

public import B0198.RamifiedCharacters.Algebra.InflationSurjective
public import B0198.RamifiedCharacters.Algebra.TameRepresentatives
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic.Abel

public section

namespace B0198.RamifiedCharacters

abbrev trivialAction (H A : Type) [Group H] [AddCommGroup A] : DistribMulAction H A where
  smul _ a := a
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_add _ _ _ := rfl
  smul_zero _ := rfl

theorem odd_bijective {A : Type} [AddCommGroup A] (ann : ∀ a : A, 2 • a = 0)
    (n : ℕ) (o : Odd n) : Function.Bijective (fun a : A => n • a) := by
  obtain ⟨m, rfl⟩ := o
  have eq : (fun a : A => (2 * m + 1) • a) = id := by
    funext a
    rw [add_smul, one_smul, Nat.mul_comm, mul_smul, ann, smul_zero, zero_add]
    rfl
  rw [eq]
  exact Function.bijective_id

theorem tame_inflation : Statements.TameInflation := by
  intro G H _ _ _ _ _ _ _ _ _ _ _ _ π cp sp odd τ φ n it ip fac rel
  obtain ⟨u, v, cu, cv, hu, hv, ut, up, vt, vp, rep⟩ :=
    tame_representatives τ φ n it ip fac rel
  refine ⟨u, v, cu, cv, hu, hv, ut, up, vt, vp, ?_⟩
  intro A _ _ ann w cw hw
  let _ := trivialAction H A
  obtain ⟨z, b, cz, cb, hz, hb⟩ := inflation_surjective π cp sp odd (odd_bijective ann)
    (fun a => IsLocallyConstant.const a) w cw hw
  change ∀ g h, w g h - z (π g) (π h) = b g + b h - b (g * h) at hb
  let a := tameError φ τ (2 * n) z
  let t (r : A) (x y : H) := if u x * v y = 1 then r else 0
  have test (r : A) :
      (∃ c : G → A, IsLocallyConstant c ∧
        ∀ g h, z (π g) (π h) - t r (π g) (π h) = c g + c h - c (g * h)) ↔ a = r :=
    (inflation_injective π cp sp odd (fun m o => (odd_bijective ann m o).1)
      (fun x y => z x y - t r x y)).trans ((rep ann r).2.2.2 z cz hz)
  obtain ⟨c, cc, hc⟩ := (test a).mpr rfl
  let f (g : G) := b g + c g
  have cf : IsLocallyConstant f := cb.comp₂ cc (· + ·)
  have eq (g h : G) : w g h - t a (π g) (π h) = f g + f h - f (g * h) := by
    rw [← sub_add_sub_cancel (w g h) (z (π g) (π h)), hb, hc]
    unfold f
    abel
  refine ⟨⟨a, ⟨f, cf, eq⟩, ?_⟩, f, cf, ?_⟩
  · rintro r ⟨d, cd, hd⟩
    symm
    apply (test r).mp
    refine ⟨fun g => d g - b g, cd.comp₂ cb (· - ·), fun g h => ?_⟩
    rw [show z (π g) (π h) - t r (π g) (π h) =
      (w g h - t r (π g) (π h)) - (w g h - z (π g) (π h)) by abel]
    unfold t
    rw [hd, hb]
    dsimp only
    abel
  · intro g h zero _
    simpa [t, zero] using eq g h

end B0198.RamifiedCharacters
