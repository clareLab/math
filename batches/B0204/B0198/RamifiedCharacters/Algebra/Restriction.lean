module

public import B0198.RamifiedCharacters.Defs
import Mathlib.Tactic.Abel

public section

namespace B0198.RamifiedCharacters

variable {G M : Type} [AddCommGroup M] [Module Binary M]

theorem AffineAction.act_add (a : AffineAction G M) (g : G) (v w : Extension M) :
    a.act g (v + w) = a.act g v + a.act g w := by
  rcases v with ⟨c, x, r⟩
  rcases w with ⟨d, y, s⟩
  simp [act, Prod.mk_add_mk, add_smul, add_mul]
  repeat' apply And.intro
  all_goals abel

theorem AffineAction.trivial_act {a : AffineAction G M} {g : G}
    (h : a.TrivialAt g) (v : Extension M) : a.act g v = v := by
  simp [act, h.1, h.2, a.zero]

theorem restriction : Statements.Restriction := by
  intro G H N _ _ _ ι M _ _ a z p hz ht
  have hadd (n : N) (h k : H) : z n (ι (h * k)) = z n (ι h) + z n (ι k) := by
    rw [map_mul, hz n, AffineAction.trivial_act (ht n h)]
  refine ⟨hadd, ?_, ?_, ?_⟩
  · intro n h v
    rw [AffineAction.trivial_act (ht n h), add_sub_cancel_right]
  · intro n g h
    have hu : z n 1 = 0 := by
      have e := hadd n 1 1
      rw [one_mul, map_one] at e
      exact add_left_cancel (show z n 1 + z n 1 = z n 1 + 0 by rw [← e, add_zero])
    rw [mul_assoc, hz n g, hz n (ι h), AffineAction.trivial_act (ht n h),
      AffineAction.act_add, add_left_comm, ← hz n, mul_inv_cancel, hu, add_zero]
  · intro h k
    simp only [hadd, map_add, Finset.sum_add_distrib]

theorem difference_zero [Group G] (L : G → Binary) (h : ∀ g, L g = 0) (t : List G) (g : G) :
    difference L t g = 0 := by
  induction t generalizing g with
  | nil => exact h g
  | cons s t ih => rw [difference, ih, ih, sub_zero]

theorem conjugate_separation : Statements.ConjugateSeparation := by
  intro G I _ r τ hzero hd i j hij
  obtain ⟨t, ht⟩ := hd i
  by_contra hn
  apply ht
  apply difference_zero
  intro g
  by_contra hg
  apply hn
  exact ⟨g * τ i * g⁻¹, by rw [hzero i j hij g, add_zero]; exact hg⟩

end B0198.RamifiedCharacters
