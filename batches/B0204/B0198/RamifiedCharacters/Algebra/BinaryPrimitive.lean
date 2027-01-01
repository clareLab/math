module

public import B0198.RamifiedCharacters.Algebra.TameRepresentatives
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic.Abel

public section

namespace B0198.RamifiedCharacters

theorem binary_primitive {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [ZeroDimensionalSpace G] [AddCommGroup A] [Finite A]
    (ann : ∀ a : A, 2 • a = 0) (τ φ : G) (n : ℕ) (it : infiniteTwoPart τ)
    (ip : infiniteTwoPart φ) (fac : Function.Bijective
      (fun p : procyclicSubgroup τ × procyclicSubgroup φ => (p.1 : G) * (p.2 : G)))
    (rel : φ * τ = τ ^ (2 * n + 1) * φ)
    (w : G → G → A) (cw : IsLocallyConstant (Function.uncurry w))
    (hw : ∀ g h k, w g h + w (g * h) k = w h k + w g (h * k))
    (zero : tameError φ τ (2 * n) w = 0) (a : A) :
    ∃ b : G → A, IsLocallyConstant b ∧ b τ = a ∧
      ∀ g h, w g h = b g + b h - b (g * h) := by
  obtain ⟨b, cb, hb⟩ := (tame_vanishing ann τ φ n it ip fac rel w cw hw).mpr zero
  obtain ⟨_, v, _, cv, _, hv, _, _, vt, _, _⟩ := tame_representatives τ φ n it ip fac rel
  let f (i : Binary) := if i = 1 then a - b τ else 0
  have add (i j : Binary) : f (i + j) = f i + f j := by
    have cases₂ : ∀ r : Binary, r = 0 ∨ r = 1 := by decide
    have two : (1 : Binary) + 1 = 0 := by decide
    have aa := ann (a - b τ)
    rw [two_nsmul] at aa
    rcases cases₂ i with rfl | rfl <;> rcases cases₂ j with rfl | rfl <;>
      simp [f, two, aa]
  refine ⟨fun g => b g + f (v g), cb.comp₂ (cv.comp f) (· + ·), ?_, fun g h => ?_⟩
  · simp [vt, f]
  · dsimp only
    rw [hv, add, hb]
    abel

theorem tameError_map {G A B : Type} [Group G] [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (φ τ : G) (q : ℕ) (w : G → G → A) :
    f (tameError φ τ q w) = tameError φ τ q (fun g h => f (w g h)) := by
  simp only [tameError, map_sub, map_sum]

end B0198.RamifiedCharacters
