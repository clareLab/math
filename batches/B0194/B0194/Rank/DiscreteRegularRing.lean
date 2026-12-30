module

public import B0194.Rank.RankCongruence
public import B0194.Lemmas
public import Mathlib.RingTheory.SimpleModule.Basic

@[expose] public noncomputable section

namespace B0194

open Matrix

universe u

variable {R : Type*} [Ring R]

theorem SylvesterRank.scalarRank_add_le_of_orthogonal (ρ : SylvesterRank R) {e g : R}
    (he : e * e = e) (hg : g * g = g) (h1 : e * g = 0) (h2 : g * e = 0) :
    ρ.scalarRank e + ρ.scalarRank g ≤ ρ.scalarRank (e + g) := by
  let M (x : R) : Mat R 1 1 := Matrix.of fun _ _ => x
  have hm (x y) : M x * M y = M (x * y) := by
    ext i j
    simp [M, Matrix.mul_apply]
  let X := fromRows (M e) (M g)
  let Y := fromCols (M e) (M g)
  have hh : X * M (e + g) * Y = fromBlocks (M e) 0 0 (M g) := by
    unfold X Y
    rw [fromRows_mul, fromRows_mul, Matrix.mul_fromCols, Matrix.mul_fromCols,
      fromRows_fromCols_eq_fromBlocks]
    simp only [hm, mul_add, he, h1, h2, hg, zero_add, add_zero]
    rfl
  have hl := (ρ.rankOf_mul_le_left (X * M (e + g)) Y).trans (ρ.rankOf_mul_le_right _ _)
  rw [hh, ρ.rankOf_fromBlocks_diagonal, ρ.rankOf_fin, ρ.rankOf_fin, ρ.rankOf_fin] at hl
  exact hl

theorem exists_complement_of_idempotent (I : Submodule R R) (e : R) (h : e ∈ I)
    (he : e * e = e) (hf : ∀ a ∈ I, a * e = a) :
    ∃ J : Submodule R R, IsCompl I J := by
  let J : Submodule R R :=
    { carrier := {a | a * e = 0}
      zero_mem' := zero_mul _
      add_mem' := fun {a b} ha hb => by
        change (a + b) * e = 0
        rw [add_mul, show a * e = 0 from ha, show b * e = 0 from hb, zero_add]
      smul_mem' := fun r a ha => by
        change r * a * e = 0
        rw [mul_assoc, show a * e = 0 from ha, mul_zero] }
  refine ⟨J, disjoint_iff.mpr (bot_unique ?_), codisjoint_iff.mpr (top_unique ?_)⟩
  · intro a ha
    exact (Submodule.mem_bot R).mpr ((hf a ha.1).symm.trans ha.2)
  intro a _
  exact Submodule.mem_sup.mpr ⟨a * e, I.smul_mem a h, a - a * e, by
    change (a - a * e) * e = 0
    rw [sub_mul, mul_assoc, he, sub_self], add_sub_cancel _ _⟩

theorem discreteRegularRing : Statements.DiscreteRegularRing.{u} := by
  intro R _ hr ρ d hd hz hi I
  by_contra hn
  have hw (n : ℕ) : ∃ e ∈ I, e * e = e ∧ (n : ℝ) ≤ d * ρ.scalarRank e := by
    induction n with
    | zero => exact ⟨0, I.zero_mem, zero_mul _, by simp [ρ.scalarRank_zero]⟩
    | succ n ih =>
      obtain ⟨e, he, hee, hl⟩ := ih
      have hh : ¬ ∀ a ∈ I, a * e = a := fun h =>
        hn (exists_complement_of_idempotent I e he hee h)
      push Not at hh
      obtain ⟨a, ha, hne⟩ := hh
      let b := a - a * e
      have hb : b ∈ I := I.sub_mem ha (I.smul_mem a he)
      have hb0 : b ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      have hbe : b * e = 0 := by
        unfold b
        rw [sub_mul, mul_assoc, hee, sub_self]
      obtain ⟨c, hc⟩ := hr b
      let g := (1 - e) * c * b
      have hg : g ∈ I := I.smul_mem ((1 - e) * c) hb
      have heg : e * g = 0 := by
        unfold g
        rw [← mul_assoc, ← mul_assoc, mul_sub e 1 e, mul_one, hee, sub_self,
          zero_mul, zero_mul]
      have hge : g * e = 0 := by
        unfold g
        rw [mul_assoc, hbe, mul_zero]
      have hbg : b * g = b := by
        unfold g
        rw [← mul_assoc, ← mul_assoc, mul_sub b 1 e, mul_one, hbe, sub_zero, hc]
      have hgg : g * g = g := by
        change (1 - e) * c * b * g = _
        rw [mul_assoc, hbg]
      have hpos : 0 < ρ.scalarRank g := by
        refine (ρ.rank_nonneg _).lt_of_ne fun h => hb0 ?_
        rw [← hbg, hz g h.symm, mul_zero]
      obtain ⟨z, hz'⟩ := hi g
      change (d : ℝ) * ρ.scalarRank g = z at hz'
      have hzp : 0 < (z : ℝ) := hz' ▸ mul_pos (by positivity) hpos
      have hzi : (1 : ℤ) ≤ z := Int.add_one_le_of_lt (by exact_mod_cast hzp)
      have hzr : (1 : ℝ) ≤ z := by exact_mod_cast hzi
      refine ⟨e + g, I.add_mem he hg, ?_, ?_⟩
      · rw [add_mul, mul_add, mul_add, hee, heg, hge, hgg, add_zero, zero_add]
      rw [Nat.cast_succ]
      have h := ρ.scalarRank_add_le_of_orthogonal hee hgg heg hge
      refine le_trans (add_le_add hl (hz'.symm ▸ hzr)) ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left h (by positivity)
  obtain ⟨e, _, _, he⟩ := hw (d + 1)
  have hu : ρ.scalarRank e ≤ 1 := by
    have ht := ρ.rank_le_width (Matrix.of fun (_ _ : Fin 1) => e)
    rw [Nat.cast_one] at ht
    exact ht
  rw [Nat.cast_succ] at he
  linarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) d)]

theorem isSemisimpleRing_of_discrete (hr : ∀ a : R, ∃ b : R, a * b * a = a)
    (ρ : SylvesterRank R) (d : ℕ) (hd : 0 < d)
    (hz : ∀ a, ρ.scalarRank a = 0 → a = 0) (hi : ∀ a, ∃ z : ℤ, (d : ℝ) * ρ.scalarRank a = z) :
    IsSemisimpleRing R :=
  (isSemisimpleModule_iff R R).mpr ⟨discreteRegularRing R hr ρ d hd hz hi⟩

end B0194
