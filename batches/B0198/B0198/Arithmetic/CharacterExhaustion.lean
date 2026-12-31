module

public import B0198.Arithmetic.AnnihilatorBound

public section

namespace B0198.Arithmetic

open Subgroup

variable {G : Type*} [CommGroup G]

theorem character_exhaustion {P : Type*} [Group P] (q : G →* P) (A B U : Subgroup G)
    (h : A ⊔ B = ⊤) (hd : q.ker ≤ A ⊓ B) (hu : A ⊓ U ≤ q.ker)
    (hn : (A ⊓ B).index ≠ 0) (hb : (A ⊓ B).index ≤ q.ker.relIndex U ^ 2)
    (R : G → (G →* Multiplicative (ZMod 2)) → Prop)
    (he : ∀ x ∈ B ⊓ U, ∃ f, R x f ∧ A ⊔ U ≤ f.ker)
    (hi : ∀ x ∈ U, ∀ y ∈ U, ∀ f, R x f → R y f → q x = q y)
    (x : G) (hx : x ∈ U) (f : G →* Multiplicative (ZMod 2)) (hf : R x f)
    (hk : A ⊔ U ≤ f.ker) : x ∈ B := by
  let C := (B ⊓ U).map q
  let X := {f : G →* Multiplicative (ZMod 2) // A ⊔ U ≤ f.ker}
  have hl (c : C) : ∃ y ∈ B ⊓ U, q y = c.val := c.property
  choose y hy hy' using hl
  have ht (c : C) : ∃ g : X, R (y c) g.val := by
    obtain ⟨g, hg, hg'⟩ := he (y c) (hy c)
    exact ⟨⟨g, hg'⟩, hg⟩
  choose g hg using ht
  have hj : Function.Injective g := by
    intro b c e
    apply Subtype.ext
    rw [← hy', ← hy']
    exact hi _ (hy b).2 _ (hy c).2 _ (hg b) (e.symm ▸ hg c)
  have hz : (A ⊔ U).index ≠ 0 :=
    ne_zero_of_dvd_ne_zero hn (index_dvd_of_le (inf_le_left.trans le_sup_left))
  have hc : Nat.card X ≤ Nat.card C := by
    have hh := character_index_bound A B q.ker U h hd hu hn hb
    rw [relIndex_ker] at hh
    exact (binary_character_bound _ hz).trans hh
  have hf' : Finite X := by
    have : Finite (G ⧸ (A ⊔ U)) := Nat.finite_of_card_ne_zero hz
    let l (g : X) := QuotientGroup.lift (A ⊔ U) g.val g.property
    have : Finite ((G ⧸ (A ⊔ U)) →* Multiplicative (ZMod 2)) :=
      Finite.of_injective DFunLike.coe DFunLike.coe_injective
    exact Finite.of_injective l fun u v e => Subtype.ext (MonoidHom.ext fun t =>
      DFunLike.congr_fun e (QuotientGroup.mk t))
  have hs := ((Nat.bijective_iff_injective_and_card g).mpr
    ⟨hj, (Nat.card_le_card_of_injective g hj).antisymm hc⟩).2
  obtain ⟨c, heq⟩ := hs ⟨f, hk⟩
  have h' : R (y c) f := by simpa only [heq] using hg c
  have hq := hi x hx _ (hy c).2 f hf h'
  have hm : x / y c ∈ q.ker := by rw [MonoidHom.mem_ker, map_div, hq, div_self']
  simpa using B.mul_mem (hd hm).2 (hy c).1

end B0198.Arithmetic
