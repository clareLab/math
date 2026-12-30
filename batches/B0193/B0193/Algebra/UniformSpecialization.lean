module

public import B0193.Algebra.CyclicReduction
public import B0193.Algebra.TorsionImage
public import B0193.Algebra.UniformGrowth
import Mathlib.Data.Nat.Log

public section

namespace B0193

open Submodule

theorem uniform_specialization : Statements.UniformSpecialization := by
  intro p hp R M _ _ _ _ _ _ _ h hdim hfin a c
  obtain ⟨e, he⟩ := cyclic_reduction p R M h hdim hfin
  let V := LinearMap.ker ((p : R) ^ e • (LinearMap.id : M →ₗ[R] M))
  let Q := fun m : ℕ => V ⧸
    (Ideal.span {(p : R), h ^ (p ^ m) - 1} • (⊤ : Submodule R V))
  have hv : Finite (M ⧸ (V ⊔ multiples p R M)) := he.1
  let B := a + quotientRank p V
  let q := Nat.clog p (Nat.card (Q 0))
  let d := max c (Nat.clog p q)
  let b := max (d + e) (Nat.clog p (B + 1))
  refine ⟨b, B, ?_⟩
  intro m Y _ _ _ f ht hf hz J hj hr n hn
  let S := Series p 1
  obtain ⟨W, hw, g, hg, hgf⟩ := torsion_image p e S f hf
  have hwf (x : M) (hx : x ∈ V) : f x ∈ W := by
    rw [← hgf ⟨x, hx⟩]
    exact (g ⟨x, hx⟩).property
  obtain ⟨hu, huc⟩ := quotient_card_of_cover p a V W f hwf hz
  have hb : Nat.card (Y ⧸ (W ⊔ multiples p S Y)) ≤ p ^ B := by
    unfold B
    rw [pow_add, ← card_reduction p V]
    exact huc
  have hQ : Finite (Q m) := (he.2 m).1
  have hgt (x : V) : g ((h ^ (p ^ m) - 1) • x) = 0 := by
    apply Subtype.ext
    rw [hgf]
    exact ht x.val
  obtain ⟨hwq, hc⟩ := quotient_card_of_annihilation S p _ g hg hgt
  have hwc : Nat.card (W ⧸ multiples p S W) ≤ p ^ (p ^ (m + d)) := by
    refine hc.trans ((he.2 m).2.trans ?_)
    have hq : Nat.card (Q 0) ≤ p ^ q := Nat.le_pow_clog hp.out.one_lt _
    refine (Nat.pow_le_pow_left hq (p ^ m)).trans ?_
    rw [← pow_mul, pow_add, mul_comm q]
    apply Nat.pow_le_pow_right hp.out.pos
    exact Nat.mul_le_mul_left _ ((Nat.le_pow_clog hp.out.one_lt q).trans
      (Nat.pow_le_pow_right hp.out.pos (le_max_right _ _)))
  have hcd : m + c ≤ m + d := Nat.add_le_add_left (le_max_left _ _) _
  have hn' : m + d + e ≤ n := by unfold b at hn; omega
  have ht' : B < (p - 1) * p ^ n := by
    have hle : Nat.clog p (B + 1) ≤ n := by unfold b at hn; omega
    exact ((Nat.le_pow_clog hp.out.one_lt (B + 1)).trans
      (Nat.pow_le_pow_right hp.out.pos hle)).trans
        (Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt hp.out.one_lt))
  exact (uniform_growth p (m + d) e B Y J W (fun i hi => hj i (hcd.trans hi))
    (fun i hi => hr i (hcd.trans hi)) hw hwq hwc hu hb n hn').2.2 ht'

end B0193
