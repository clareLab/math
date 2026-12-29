module

public import B0184.Lists.Flagged

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {A B : Type} [Fintype A] [Fintype B] {P : Table A B}

theorem deficit_restrict (hP : IsLaw P) (S : A × B → Prop) (b : ℝ)
    (hb : prob P S = b) (hb0 : 0 < b) (r : Extension (condLaw P S)) :
    b * r.ingletonDeficit - 2 * binEntropy b ≤ M P - T P := by
  let w := fun i => b * r.μ i
  let v := fun z => if S z then 0 else P z
  let X : r.Ω ⊕ (A × B) → A := Sum.elim r.X Prod.fst
  let Y : r.Ω ⊕ (A × B) → B := Sum.elim r.Y Prod.snd
  let t := fun n => Nat.pair 0 n
  let C := Sum.elim (fun i => t (r.C i)) (fun z : A × B => Nat.pair 1 (code z.1))
  let D := Sum.elim (fun i => t (r.D i)) (fun _ : A × B => Nat.pair 1 0)
  have hw : ∀ i, 0 ≤ w i := fun i => mul_nonneg hb0.le (r.isLaw.1 i)
  have hv : ∀ z, 0 ≤ v z := by
    intro z
    unfold v
    split
    · exact le_rfl
    · exact hP.1 _
  have hm : law (sumWeight w v) (fun i => (X i, Y i)) = P := by
    funext z
    rw [law_sumWeight]
    change law (fun i => b * r.μ i) (fun i => (r.X i, r.Y i)) z +
      law v (fun z => (z.1, z.2)) z = _
    rw [law_smul_weight, r.marginal, law_pair_self, condLaw, hb]
    unfold v
    split_ifs
    · field_simp
      ring
    · ring
  have hs : IsLaw (sumWeight w v) := by
    refine ⟨sumWeight_nonneg hw hv, ?_⟩
    rw [← law_sum _ (fun i => (X i, Y i)), hm, hP.2]
  let q : Extension P :=
    { Ω := r.Ω ⊕ (A × B)
      μ := sumWeight w v
      isLaw := hs
      X := X
      Y := Y
      C := C
      D := D
      marginal := hm }
  have hw' : ∑ i, w i = b := by unfold w; rw [← mul_sum, r.isLaw.2, mul_one]
  have hsum : ∑ i, w i + ∑ z, v z = 1 := (sum_sumWeight w v).symm.trans hs.2
  have hv' : ∑ z, v z = 1 - b := by linarith
  have ht : Function.Injective t := fun _ _ h => (Nat.pair_eq_pair.mp h).2
  have hq : q.costT = b * r.costT - b * log b + mutualInfo v Prod.fst Prod.snd := by
    change costTOf (sumWeight w v) X Y C D = _
    unfold X Y C D
    rw [costTOf_sumWeight hw hv _ _ _ _ _ _ _ _ (fun _ _ => pair_tag_ne zero_ne_one)
      (fun _ _ => pair_tag_ne zero_ne_one),
      costTOf_comp_aux hw r.X r.Y r.C r.D ht ht,
      costTOf_copy_const hv Prod.fst Prod.snd (φ := fun x => Nat.pair 1 (code x))
        (fun _ _ h => code_injective (Nat.pair_eq_pair.mp h).2)]
    unfold w
    rw [costTOf_smul r.isLaw hb0.le, Extension.costT_eq]
  have h1 : ∀ i, 0 < w i → decide (S (r.X i, r.Y i)) = true := by
    intro i hi
    have hh := law_pos hw (fun i => (r.X i, r.Y i)) hi
    unfold w at hh
    rw [law_smul_weight, r.marginal, condLaw] at hh
    split_ifs at hh with e
    · exact decide_eq_true e
    · simp at hh
  have h2 : ∀ z, 0 < v z → decide (S z) = false := by
    intro z hz
    unfold v at hz
    split_ifs at hz with e
    · exact absurd hz (lt_irrefl _)
    · exact decide_eq_false e
  have hM := mutualInfo_sumWeight_ge hw hv hsum r.X Prod.fst r.Y Prod.snd
    (fun z => decide (S z)) h1 h2
  rw [hw', hv', ← binEntropy_eq_negMulLog_add_negMulLog_one_sub] at hM
  have he : mutualInfo (sumWeight w v) X Y = M P := q.mutualInfo_source hP
  change mutualInfo w r.X r.Y + mutualInfo v Prod.fst Prod.snd - 2 * binEntropy b ≤
    mutualInfo (sumWeight w v) X Y at hM
  rw [he, show mutualInfo w r.X r.Y = _ from mutualInfo_smul r.isLaw hb0.le r.X r.Y] at hM
  rw [Extension.ingletonDeficit]
  linarith only [hM, hq, T_le q]

end B0184
