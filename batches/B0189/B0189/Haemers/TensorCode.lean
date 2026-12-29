module

public import B0189.Haemers.Codes
public import B0189.Petz.KroneckerInequality

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix
open scoped ComplexOrder Kronecker

variable {G H G' H' : Graph} {d d' : ℕ}

theorem Statements.MaximallyEntangledInDimension.comp_classical
    (h : MaximallyEntangledInDimension d G H) (f : ClassicalCohomomorphism G' G) :
    MaximallyEntangledInDimension d G' H := by
  obtain ⟨hd, P, hp, hs, ho⟩ := h
  obtain ⟨f, hf⟩ := f
  exact ⟨hd, fun v => P (f v), fun v => hp _, fun v => hs _,
    fun v w y z hvw => ho _ _ y z (hf v w hvw)⟩

theorem maximallyEntangledInDimension_of_classical
    (hd : 0 < d) (f : ClassicalCohomomorphism G H) :
    MaximallyEntangledInDimension d G H := by
  obtain ⟨f, hf⟩ := f
  refine ⟨hd, fun v y => if f v = y then 1 else 0, fun v y => ?_,
    fun v => by simp, fun v w y z hvw hyz => ?_⟩
  · dsimp only
    split
    · exact PosSemidef.one
    · exact PosSemidef.zero
  · by_cases h : f v = y
    · subst y
      have h' : f w ≠ z := fun e => hf v w hvw (e.symm ▸ hyz)
      simp [h']
    · simp [h]

theorem Statements.MaximallyEntangledInDimension.tensor
    (h : MaximallyEntangledInDimension d G H) (h' : MaximallyEntangledInDimension d' G' H') :
    MaximallyEntangledInDimension (d * d') (strongProduct G G') (strongProduct H H') := by
  obtain ⟨hd, P, hp, hs, ho⟩ := h
  obtain ⟨hd', Q, hq, ht, hu⟩ := h'
  let e : Fin (strongProduct G G').n ≃ Fin G.n × Fin G'.n := (Fintype.equivFin _).symm
  let f : Fin (strongProduct H H').n ≃ Fin H.n × Fin H'.n := (Fintype.equivFin _).symm
  let g : Fin (d * d') ≃ Fin d × Fin d' := finProdFinEquiv.symm
  let A := fun i (y : Fin H.n × Fin H'.n) => P (e i).1 y.1 ⊗ₖ Q (e i).2 y.2
  refine ⟨Nat.mul_pos hd hd', fun i y => (A i (f y)).submatrix g g,
    fun i y => ((hp _ _).kronecker (hq _ _)).submatrix _, fun i => ?_,
    fun i j y z hij hyz => ?_⟩
  · have he : ∑ y, A i (f y) = 1 := by
      rw [f.sum_comp, Fintype.sum_prod_type]
      simp only [A, ← kronecker_sum_right, ht, ← kronecker_sum_left, hs, one_kronecker_one]
    rw [← submatrix_one_equiv g, ← he]
    ext a b
    simp only [Matrix.sum_apply, submatrix_apply]
  · change ¬ (G.rel (e i).1 (e j).1 ∧ G'.rel (e i).2 (e j).2) at hij
    change H.rel (f y).1 (f z).1 ∧ H'.rel (f y).2 (f z).2 at hyz
    unfold A
    rw [submatrix_mul_equiv, ← mul_kronecker_mul]
    by_cases h₁ : G.rel (e i).1 (e j).1
    · rw [hu _ _ _ _ (fun h₂ => hij ⟨h₁, h₂⟩) hyz.2, kronecker_zero]
      rfl
    · rw [ho _ _ _ _ h₁ hyz.1, zero_kronecker]
      rfl

theorem Statements.MaximallyEntangledInDimension.power (h : MaximallyEntangledInDimension d G H)
    (n : ℕ) : MaximallyEntangledInDimension (d ^ n) (strongPower G n) (strongPower H n) := by
  induction n with
  | zero =>
    rw [pow_zero, strongPower, strongPower]
    exact maximallyEntangledInDimension_of_classical one_pos ⟨id, fun _ _ => id⟩
  | succ n ih =>
    rw [pow_succ, strongPower, strongPower]
    exact ih.tensor h

theorem classicalCohomomorphism_edgeless_power (s n : ℕ) :
    ClassicalCohomomorphism (edgeless (s ^ n)) (strongPower (edgeless s) n) := by
  induction n with
  | zero =>
    rw [pow_zero, strongPower]
    exact ⟨id, fun _ _ => id⟩
  | succ n ih =>
    rw [pow_succ, strongPower]
    obtain ⟨f, hf⟩ := ih
    let e : Fin (s ^ n * s) ≃ Fin (s ^ n) × Fin s := finProdFinEquiv.symm
    let g : Fin (strongPower (edgeless s) n).n × Fin s ≃
        Fin (strongProduct (strongPower (edgeless s) n) (edgeless s)).n := Fintype.equivFin _
    refine ⟨fun i => g (f (e i).1, (e i).2), fun i j hij hr => ?_⟩
    change (strongPower (edgeless s) n).rel
      (g.symm (g (f (e i).1, (e i).2))).1 (g.symm (g (f (e j).1, (e j).2))).1 ∧
        (g.symm (g (f (e i).1, (e i).2))).2 = (g.symm (g (f (e j).1, (e j).2))).2 at hr
    simp only [Equiv.symm_apply_apply] at hr
    exact hij (e.injective (Prod.ext (Classical.byContradiction fun hn => hf _ _ hn hr.1) hr.2))

end B0189

end
