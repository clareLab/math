module

public import B0198.RamifiedCharacters.Algebra.FactorSet
public import B0198.RamifiedCharacters.Algebra.TameSection
public import B0198.RamifiedCharacters.Algebra.TameCoboundary
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic.Abel

public section

namespace B0198.RamifiedCharacters

theorem tame_vanishing : Statements.TameVanishing := by
  intro G A _ _ _ _ _ _ _ _ ann τ φ n it ip fac rel w cw hw
  have kill (a : A) : (2 * n) • a = 0 := by rw [mul_smul, ann]
  constructor
  · rintro ⟨b, _, e⟩
    have h := tame_coboundary φ τ (2 * n) rel (fun _ _ => (0 : A)) b
    simp only [zero_add, ← e, kill, sub_zero] at h
    rw [h]
    simp [tameError]
  intro zero
  let _ : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  let _ := factorGroup w hw
  have cont : Continuous (Function.uncurry w) := cw.continuous
  have : IsTopologicalGroup (A × G) := by
    refine { continuous_mul := ?_, continuous_inv := ?_ }
    · change Continuous (fun p : (A × G) × (A × G) =>
        (p.1.1 + p.2.1 + Function.uncurry w (p.1.2, p.2.2), p.1.2 * p.2.2))
      fun_prop
    · change Continuous (fun p : A × G =>
        (-w 1 1 - p.1 - Function.uncurry w (p.2⁻¹, p.2), p.2⁻¹))
      fun_prop
  let π : A × G →* G :=
    { toFun := Prod.snd
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have ker (p : A × G) (hp : π p = 1) : p ^ 2 = 1 := by
    rw [sq]
    change p.2 = 1 at hp
    change (p.1 + p.1 + w p.2 p.2, p.2 * p.2) = (-w 1 1, 1)
    rw [hp, one_mul, ← two_nsmul, ann, zero_add]
    have h := ann (w 1 1)
    rw [two_nsmul] at h
    rw [neg_eq_of_add_eq_zero_left h]
  let x : A × G := (0, τ)
  let y : A × G := (0, φ)
  have he : y * x = x ^ (2 * n + 1) * y := by
    have e := factor_error w hw φ τ (2 * n) rel kill y rfl
    change y * x = (tameError φ τ (2 * n) w - w 1 1, (1 : G)) * (x ^ (2 * n + 1) * y) at e
    rw [zero, zero_sub] at e
    exact e.trans (one_mul _)
  obtain ⟨s, cs, sec, _, _⟩ := (tame_section π continuous_snd
    (fun g => ⟨(0, g), rfl⟩) ker τ φ (2 * n + 1) it ip fac rel x y rfl rfl).mpr he
  refine ⟨fun g => -(s g).1, (IsLocallyConstant.of_discrete (fun a : A => -a)).comp_continuous
    (continuous_fst.comp cs), ?_⟩
  intro g h
  have e := congrArg Prod.fst (map_mul s g h)
  change (s (g * h)).1 = (s g).1 + (s h).1 + w (π (s g)) (π (s h)) at e
  rw [sec, sec] at e
  dsimp only
  rw [e]
  abel

end B0198.RamifiedCharacters
