module

public import B0198.RamifiedCharacters.Algebra.TameVanishing
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic.Abel

public section

namespace B0198.RamifiedCharacters

open Multiplicative

theorem tame_representatives : Statements.TameRepresentatives := by
  intro G _ _ _ _ _ _ τ φ n it ip fac rel
  have char (a b : Binary) : ∃ f : G → Binary, IsLocallyConstant f ∧
      (∀ g h, f (g * h) = f g + f h) ∧ f τ = a ∧ f φ = b := by
    let _ : TopologicalSpace (Multiplicative Binary) := ⊥
    have : DiscreteTopology (Multiplicative Binary) := ⟨rfl⟩
    let π : Multiplicative Binary × G →* G := MonoidHom.snd _ _
    have sqr : ∀ t : Multiplicative Binary, t ^ 2 = 1 := by decide
    have ker (p : Multiplicative Binary × G) (hp : π p = 1) : p ^ 2 = 1 := by
      change p.2 = 1 at hp
      exact Prod.ext (sqr p.1) (show p.2 ^ 2 = 1 by rw [hp, one_pow])
    let x := (ofAdd a, τ)
    let y := (ofAdd b, φ)
    have e : y * x = x ^ (2 * n + 1) * y := by
      apply Prod.ext _ rel
      change ofAdd b * ofAdd a = MonoidHom.fst _ _ (x ^ (2 * n + 1)) * ofAdd b
      rw [map_pow, pow_succ, pow_mul, sqr, one_pow, one_mul]
      exact mul_comm _ _
    obtain ⟨s, cs, _, ex, ey⟩ := (tame_section π continuous_snd
      (fun g => ⟨(1, g), rfl⟩) ker τ φ (2 * n + 1) it ip fac rel x y rfl rfl).mpr e
    refine ⟨fun g => toAdd (s g).1, (IsLocallyConstant.of_discrete
      (toAdd : Multiplicative Binary → Binary)).comp_continuous (continuous_fst.comp cs),
      fun g h => ?_, ?_, ?_⟩
    · dsimp only
      rw [map_mul]; rfl
    · dsimp only
      rw [ex]; rfl
    · dsimp only
      rw [ey]; rfl
  obtain ⟨u, cu, hu, ut, up⟩ := char 0 1
  obtain ⟨v, cv, hv, vt, vp⟩ := char 1 0
  refine ⟨u, v, cu, cv, hu, hv, ut, up, vt, vp, ?_⟩
  intro A _ _ ann a w
  let f (r : Binary) := if r = 1 then a else 0
  have add (r s : Binary) : f (r + s) = f r + f s := by
    have cases₂ : ∀ i : Binary, i = 0 ∨ i = 1 := by decide
    have two : (1 : Binary) + 1 = 0 := by decide
    have aa := ann a
    rw [two_nsmul] at aa
    rcases cases₂ r with rfl | rfl <;> rcases cases₂ s with rfl | rfl <;>
      simp [f, two, aa]
  have cw : IsLocallyConstant (Function.uncurry w) :=
    ((cu.comp_continuous (continuous_fst (Y := G))).prodMk
      (cv.comp_continuous (continuous_snd (X := G)))).comp (fun p => f (p.1 * p.2))
  have hw (g h k : G) : w g h + w (g * h) k = w h k + w g (h * k) := by
    change f (u g * v h) + f (u (g * h) * v k) = f (u h * v k) + f (u g * v (h * k))
    rw [hu, hv, add_mul, mul_add, add, add]
    abel
  have pt (m : ℕ) : u (τ ^ (m + 1)) = 0 := by
    induction m with
    | zero => simpa using ut
    | succ m ih => rw [pow_succ τ (m + 1), hu, ih, ut, zero_add]
  have ew : tameError φ τ (2 * n) w = a := by
    simp [tameError, w, pt, up, vt]
  refine ⟨cw, hw, ew, ?_⟩
  intro z cz hz
  let d (g h : G) := z g h - w g h
  have cd : IsLocallyConstant (Function.uncurry d) := (cz.prodMk cw).comp (fun p => p.1 - p.2)
  have hd (g h k : G) : d g h + d (g * h) k = d h k + d g (h * k) := by
    unfold d
    rw [sub_add_sub_comm, hz, hw]
    abel
  have ed : tameError φ τ (2 * n) d = tameError φ τ (2 * n) z - a := by
    rw [← ew]
    unfold tameError d
    rw [Finset.sum_sub_distrib]
    abel
  exact (tame_vanishing ann τ φ n it ip fac rel d cd hd).trans
    (by rw [ed, sub_eq_zero])

end B0198.RamifiedCharacters
