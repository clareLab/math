module

public import B0198.Cohomology.CyclicPrimitive
public import B0198.Cohomology.TameCoboundary
import Mathlib.Tactic.Abel

public section

namespace B0198.Cohomology

variable {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup A] {φ τ : G} {q : ℕ} {c : G → G → A}

theorem tame_normalize [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (coords : HasTameCoordinates φ τ) (h2 : ∀ a : A, a + a = 0)
    (hc : CentralCocycle c) :
    ∃ b : G → A, IsLocallyConstant b ∧ ∀ a d : ℕ,
      b (τ ^ a * φ ^ d) =
        cyclicPrimitive c τ a + cyclicPrimitive c φ d - c (τ ^ a) (φ ^ d) := by
  obtain ⟨U, ho, hp⟩ := hc.period
  obtain ⟨m, n, hm, hn, ht, hf, i, j, hi, hj, he⟩ := coords.2 U ho
  let b (g : G) := cyclicPrimitive c τ (i g) + cyclicPrimitive c φ (j g) -
    c (τ ^ i g) ((τ ^ i g)⁻¹ * g)
  refine ⟨b, ?_, fun a d => ?_⟩
  · have ct : Continuous (fun g => τ ^ i g) := (hi.comp (fun r => τ ^ r)).continuous
    exact ((hi.comp (cyclicPrimitive c τ)).add (hj.comp (cyclicPrimitive c φ))).sub
      (hc.1.comp_continuous (ct.prodMk (ct.inv.mul continuous_id)))
  · have et := cyclicPrimitive_mod (c := c) h2 τ hm (fun g => hp g τ _ ht) a
    have ef := cyclicPrimitive_mod (c := c) h2 φ hn (fun g => hp g φ _ hf) d
    unfold b
    rw [(he a d).1, (he a d).2, et, ef]
    have e := hc.2 (τ ^ (a % (2 * m))) (τ ^ (2 * m * (a / (2 * m)))) (φ ^ d)
    rw [← pow_add, Nat.mod_add_div] at e
    have mem : τ ^ (2 * m * (a / (2 * m))) ∈ U := by
      rw [mul_comm 2, pow_mul, pow_mul]
      exact U.pow_mem (U.pow_mem ht 2) _
    have h (x : G) : c (τ ^ (2 * m * (a / (2 * m)))) x = c 1 1 := by
      simpa only [one_mul, hc.one_left] using hp 1 x _ mem
    have z := cyclicPrimitive_add hc τ (a % (2 * m)) (2 * m * (a / (2 * m)))
    rw [Nat.mod_add_div, et] at z
    have r (k : ℕ) : cyclicPrimitive c τ (2 * m * k) = c 1 1 := by
      have t := cyclicPrimitive_mod (c := c) h2 τ hm (fun g => hp g τ _ ht) (2 * m * k)
      simpa [cyclicPrimitive] using t.symm
    rw [r] at z
    have p : τ ^ (a % (2 * m)) * τ ^ (2 * m * (a / (2 * m))) = τ ^ a := by
      rw [← pow_add, Nat.mod_add_div]
    rw [← p, mul_assoc, inv_mul_cancel_left]
    rw [h] at e
    grind

end B0198.Cohomology
