module

public import B0192.Sylvester.Product
public import Mathlib.Algebra.Ring.MinimalAxioms

@[expose] public section

namespace B0192

open Matrix

variable {R : Type*} [Ring R]

namespace LinearRepresentation

theorem isValueZero_neg_add (σ : LinearRepresentation R) : (σ.neg.add σ).IsValueZero := by
  refine (isValueZero_iff_of_equiv (ρ := σ.add σ.neg) (Equiv.sumComm _ _) ?_ ?_ ?_).2
    (equivalent_refl σ)
  · rintro (a | a) (b | b) <;> simp
  · rintro (a | a) <;> simp
  · rintro (a | a) <;> simp

theorem one_le_innerRank_of_ne_zero {r : R} (hr : r ≠ 0) :
    1 ≤ innerRank (of fun (_ : Unit) (_ : Unit) => r) := by
  refine le_innerRank fun s P Q h => ?_
  rcases Nat.eq_zero_or_pos s with hs | hs
  · subst hs
    exact absurd (by simpa [Matrix.mul_apply] using congrFun (congrFun h ()) ()) hr
  · exact hs

theorem not_isValueZero_ofElement (hR : IsSylvesterDomain R) {r : R} (hr : r ≠ 0) :
    ¬(ofElement r).IsValueZero := by
  intro h
  unfold IsValueZero at h
  let V : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) R := fromBlocks 1 1 0 1
  let W : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) R := fromBlocks 1 (-1) 0 1
  have hWV : W * V = 1 := by
    ext (u | u) (v | v) <;> simp [V, W, Matrix.mul_apply, Fintype.sum_sum_type]
  have h1 : (ofElement r).bordered.matrix * W =
      fromBlocks 1 0 (of fun _ _ => r) (of fun _ _ => -r) := by
    ext (u | u) (v | v) <;> simp [W, Matrix.mul_apply, Fintype.sum_sum_type]
  have h2 := hR.add_le_innerRank_fromBlocks' (1 : Matrix Unit Unit R)
    (of fun _ _ => r : Matrix Unit Unit R) (of fun _ _ => -r : Matrix Unit Unit R)
  rw [← h1, innerRank_mul_eq_of_mul_eq_one' W V hWV, hR.innerRank_one] at h2
  have h3 := one_le_innerRank_of_ne_zero (neg_ne_zero.2 hr)
  have h4 : Fintype.card (ofElement r).ι = 1 := rfl
  have h5 : Fintype.card Unit = 1 := rfl
  omega

theorem Equivalent.add_congr (hR : IsSylvesterDomain R) {a a' b b' : LinearRepresentation R}
    (ha : a.Equivalent a') (hb : b.Equivalent b') : (a.add b).Equivalent (a'.add b') := by
  have h := IsValueZero.add hR ha hb
  unfold Equivalent
  refine (isValueZero_iff_of_equiv (ρ := (a.add a'.neg).add (b.add b'.neg))
    (Equiv.sumSumSumComm _ _ _ _) ?_ ?_ ?_).2 h
  · rintro ((x | x) | (x | x)) ((y | y) | (y | y)) <;> simp
  · rintro ((x | x) | (x | x)) <;> simp
  · rintro ((x | x) | (x | x)) <;> simp

theorem Equivalent.neg_congr {a a' : LinearRepresentation R} (h : a.Equivalent a') :
    a.neg.Equivalent a'.neg := by
  unfold Equivalent at h ⊢
  rw [← isValueZero_neg_iff] at h
  refine (isValueZero_iff_of_equiv (ρ := (a.add a'.neg).neg) (σ := a.neg.add a'.neg.neg)
    (Equiv.refl _) ?_ ?_ ?_).2 h
  · rintro (x | x) (y | y) <;> simp
  · rintro (x | x) <;> simp
  · rintro (x | x) <;> simp

end LinearRepresentation

open LinearRepresentation

def FullRepresentation (R : Type*) [Ring R] : Type _ :=
  {ρ : LinearRepresentation R // ρ.IsFull}

def fractionSetoid (hR : IsSylvesterDomain R) : Setoid (FullRepresentation R) where
  r ρ σ := ρ.1.Equivalent σ.1
  iseqv := ⟨fun ρ => equivalent_refl ρ.1, fun h => h.symm,
    fun {_ y _} h₁ h₂ => Equivalent.trans hR y.2 h₁ h₂⟩

def FieldOfFractions (hR : IsSylvesterDomain R) : Type _ :=
  Quotient (fractionSetoid hR)

namespace FieldOfFractions

variable (hR : IsSylvesterDomain R)

def mk (ρ : LinearRepresentation R) (hρ : ρ.IsFull) : FieldOfFractions hR :=
  Quotient.mk (fractionSetoid hR) ⟨ρ, hρ⟩

theorem mk_eq_mk {ρ σ : LinearRepresentation R} (hρ : ρ.IsFull) (hσ : σ.IsFull)
    (h : ρ.Equivalent σ) : mk hR ρ hρ = mk hR σ hσ :=
  Quotient.sound h

theorem equivalent_of_mk_eq {ρ σ : LinearRepresentation R} {hρ : ρ.IsFull} {hσ : σ.IsFull}
    (h : mk hR ρ hρ = mk hR σ hσ) : ρ.Equivalent σ :=
  Quotient.exact h

instance : Zero (FieldOfFractions hR) := ⟨mk hR empty isFull_empty⟩

instance : One (FieldOfFractions hR) := ⟨mk hR (ofElement 1) (isFull_ofElement hR 1)⟩

instance : Add (FieldOfFractions hR) :=
  ⟨Quotient.map₂ (fun ρ σ => ⟨ρ.1.add σ.1, isFull_add hR ρ.2 σ.2⟩)
    fun _ _ ha _ _ hb => Equivalent.add_congr hR ha hb⟩

instance : Neg (FieldOfFractions hR) :=
  ⟨Quotient.map (fun ρ => ⟨ρ.1.neg, isFull_neg ρ.2⟩) fun _ _ h => Equivalent.neg_congr h⟩

instance : Mul (FieldOfFractions hR) :=
  ⟨Quotient.map₂ (fun ρ σ => ⟨ρ.1.mul σ.1, isFull_mul hR ρ.2 σ.2⟩)
    fun a a' ha b b' hb => Equivalent.trans hR (isFull_mul hR a'.2 b.2)
      (Equivalent.mul_congr_left hR a.2 a'.2 b.2 ha)
      (Equivalent.mul_congr_right hR a'.2 b.2 b'.2 hb)⟩

theorem mk_add {ρ σ : LinearRepresentation R} (hρ : ρ.IsFull) (hσ : σ.IsFull) :
    mk hR ρ hρ + mk hR σ hσ = mk hR (ρ.add σ) (isFull_add hR hρ hσ) :=
  rfl

theorem mk_neg {ρ : LinearRepresentation R} (hρ : ρ.IsFull) :
    -mk hR ρ hρ = mk hR ρ.neg (isFull_neg hρ) :=
  rfl

theorem mk_mul {ρ σ : LinearRepresentation R} (hρ : ρ.IsFull) (hσ : σ.IsFull) :
    mk hR ρ hρ * mk hR σ hσ = mk hR (ρ.mul σ) (isFull_mul hR hρ hσ) :=
  rfl

@[elab_as_elim]
theorem induction_on {p : FieldOfFractions hR → Prop} (x : FieldOfFractions hR)
    (h : ∀ ρ hρ, p (mk hR ρ hρ)) : p x :=
  Quotient.inductionOn x fun ρ => h ρ.1 ρ.2

theorem mk_eq_zero_iff {ρ : LinearRepresentation R} (hρ : ρ.IsFull) :
    mk hR ρ hρ = 0 ↔ ρ.IsValueZero := by
  rw [isValueZero_iff_equivalent_empty]
  exact ⟨fun h => equivalent_of_mk_eq hR h, fun h => mk_eq_mk hR hρ isFull_empty h⟩

instance : Ring (FieldOfFractions hR) :=
  Ring.ofMinimalAxioms
    (fun a b c => induction_on hR a fun ρ hρ => induction_on hR b fun σ hσ =>
      induction_on hR c fun τ hτ => mk_eq_mk hR _ _ (by
        refine equivalent_of_equiv (Equiv.sumAssoc _ _ _).symm ?_ ?_ ?_
        · rintro (x | x | x) (y | y | y) <;> simp
        · rintro (x | x | x) <;> simp
        · rintro (x | x | x) <;> simp))
    (fun a => induction_on hR a fun ρ hρ => mk_eq_mk hR _ _ (by
        refine equivalent_of_equiv
          ({ toFun := Sum.inr, invFun := Sum.elim Empty.elim id, left_inv := fun _ => rfl,
             right_inv := by rintro (x | x); exacts [x.elim, rfl] } : ρ.ι ≃ Empty ⊕ ρ.ι)
          ?_ ?_ ?_
        · intro x y
          rfl
        · intro x
          rfl
        · intro x
          rfl))
    (fun a => induction_on hR a fun ρ hρ => (mk_eq_zero_iff hR _).2 (isValueZero_neg_add ρ))
    (fun a b c => induction_on hR a fun ρ hρ => induction_on hR b fun σ hσ =>
      induction_on hR c fun τ hτ => mk_eq_mk hR _ _ (by
        refine equivalent_of_equiv (Equiv.sumAssoc _ _ _).symm ?_ ?_ ?_
        · rintro (x | x | x) (y | y | y) <;> simp
        · rintro (x | x | x) <;> simp
        · rintro (x | x | x) <;> simp))
    (fun a => induction_on hR a fun ρ hρ => mk_eq_mk hR _ _ (by
        refine equivalent_of_mul_eq (fromRows (of fun _ j => ρ.left j) 1) (fromRows 0 1) ?_ ?_ ?_
        · ext (u | i) j <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
        · ext (u | i) <;> simp [mulVec, dotProduct, Matrix.one_apply]
        · ext j
          simp [vecMul, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]))
    (fun a => induction_on hR a fun ρ hρ => mk_eq_mk hR _ _ (by
        refine Equivalent.symm (equivalent_of_mul_eq (fromCols 1 0)
          (fromCols 1 (of fun i _ => ρ.right i)) ?_ ?_ ?_)
        · ext i (j | u) <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
        · ext i
          simp [mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
        · ext (j | u) <;> simp [vecMul, dotProduct, Matrix.one_apply]))
    (fun a b c => induction_on hR a fun ρ hρ => induction_on hR b fun σ hσ =>
      induction_on hR c fun τ hτ => mk_eq_mk hR _ _ (by
        let g : (ρ.ι ⊕ σ.ι) ⊕ (ρ.ι ⊕ τ.ι) → ρ.ι ⊕ (σ.ι ⊕ τ.ι) :=
          Sum.elim (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))
        let P : Matrix (ρ.ι ⊕ (σ.ι ⊕ τ.ι)) ((ρ.ι ⊕ σ.ι) ⊕ (ρ.ι ⊕ τ.ι)) R :=
          of fun x y => if g y = x then 1 else 0
        refine equivalent_of_mul_eq P P ?_ ?_ ?_
        · ext (x | x | x) ((y | y) | (y | y)) <;>
            simp [P, g, Matrix.mul_apply, Fintype.sum_sum_type]
        · ext (x | x | x) <;> simp [P, g, mulVec, dotProduct, Fintype.sum_sum_type]
        · ext ((y | y) | (y | y)) <;> simp [P, g, vecMul, dotProduct, Fintype.sum_sum_type]))
    (fun a b c => induction_on hR a fun ρ hρ => induction_on hR b fun σ hσ =>
      induction_on hR c fun τ hτ => mk_eq_mk hR _ _ (by
        let f : (ρ.ι ⊕ τ.ι) ⊕ (σ.ι ⊕ τ.ι) → (ρ.ι ⊕ σ.ι) ⊕ τ.ι :=
          Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr)
        let P : Matrix ((ρ.ι ⊕ τ.ι) ⊕ (σ.ι ⊕ τ.ι)) ((ρ.ι ⊕ σ.ι) ⊕ τ.ι) R :=
          of fun x y => if f x = y then 1 else 0
        refine Equivalent.symm (equivalent_of_mul_eq P P ?_ ?_ ?_)
        · ext ((x | x) | (x | x)) ((y | y) | y) <;>
            simp [P, f, Matrix.mul_apply, Fintype.sum_sum_type]
        · ext ((x | x) | (x | x)) <;> simp [P, f, mulVec, dotProduct, Fintype.sum_sum_type]
        · ext ((y | y) | y) <;> simp [P, f, vecMul, dotProduct, Fintype.sum_sum_type]))

end FieldOfFractions

end B0192
