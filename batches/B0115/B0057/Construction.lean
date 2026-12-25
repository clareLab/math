module

public import B0057.Equidistribution
public import B0057.Circle.Fractions

@[expose] public section

namespace B0057

open Finset Statements
open scoped BigOperators

noncomputable def reduction (p : ℕ) : ZMod (p ^ 2) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)

section Digits

variable {p : ℕ} [hp : Fact p.Prime]

def secondDigit (p : ℕ) (r : ZMod (p ^ 2)) : ZMod p := ((r.val / p : ℕ) : ZMod p)

theorem secondDigit_natCast (m : ℕ) :
    secondDigit p (m : ZMod (p ^ 2)) = ((m / p : ℕ) : ZMod p) := by
  have hp0 := hp.out.pos
  rw [secondDigit, ZMod.val_natCast]
  have h1 : m / p = p * (m / p ^ 2) + m % p ^ 2 / p := by
    conv_lhs => rw [← Nat.div_add_mod m (p ^ 2)]
    rw [pow_two, mul_assoc, Nat.mul_add_div hp0]
  rw [h1]
  push_cast
  rw [ZMod.natCast_self, zero_mul, zero_add]

theorem secondDigit_add (r : ZMod (p ^ 2)) :
    secondDigit p (r + (p : ZMod (p ^ 2))) = secondDigit p r + 1 := by
  have hp0 := hp.out.pos
  have : r + (p : ZMod (p ^ 2)) = ((r.val + p : ℕ) : ZMod (p ^ 2)) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [this, secondDigit_natCast, Nat.add_div_right _ hp0, secondDigit]
  push_cast
  rfl

theorem toCircle_sq_intCast (m : ℤ) : toCircle (p ^ 2) (m : ZMod (p ^ 2)) = circleDiv p 2 m := by
  have hp0 := hp.out.pos
  rw [toCircle_eq_circleDiv]
  have e : circleDiv (p ^ 2) 1 = circleDiv p 2 := by
    refine AddMonoidHom.ext fun n => ?_
    rw [circleDiv_apply, circleDiv_apply]
    push_cast
    ring_nf
  rw [e, circleDiv_eq_iff hp0]
  have := (ZMod.intCast_eq_intCast_iff_dvd_sub ((m : ZMod (p ^ 2)).val : ℤ) m (p ^ 2)).1
    (by rw [Int.cast_natCast, ZMod.natCast_zmod_val])
  push_cast at this
  rw [← neg_sub, dvd_neg]
  exact this

theorem toCircle_sq_mul (ℓ : ZMod (p ^ 2)) :
    toCircle (p ^ 2) ((p : ZMod (p ^ 2)) * ℓ) =
      toCircle p (reduction p ℓ) := by
  have hp0 := hp.out.pos
  have e : (p : ZMod (p ^ 2)) * ℓ = (((p : ℤ) ^ 1 * ℓ.val : ℤ) : ZMod (p ^ 2)) := by
    push_cast
    rw [ZMod.natCast_zmod_val, pow_one]
  have hc := circleDiv_pow_mul hp0 1 1 (ℓ.val : ℤ)
  rw [show (1 + 1 : ℕ) = 2 from rfl] at hc
  rw [e, toCircle_sq_intCast, hc, circleDiv_one_eq, reduction, ZMod.castHom_apply,
    ZMod.cast_eq_val]
  push_cast
  rfl

theorem toCircle_sq_self :
    toCircle (p ^ 2) (p : ZMod (p ^ 2)) = toCircle p 1 := by
  have := toCircle_sq_mul (p := p) 1
  rwa [mul_one, map_one] at this

end Digits

abbrev ResidueTriple (p : ℕ) : Type := ZMod (p ^ 2) × ZMod p × ZMod (p ^ 2)

instance neZero_sq (p : ℕ) [hp : Fact p.Prime] : NeZero (p ^ 2) :=
  ⟨pow_ne_zero 2 hp.out.ne_zero⟩

noncomputable def phase (p : ℕ) (v : ResidueTriple p) : UnitAddCircle :=
  toCircle (p ^ 2) v.2.2 + toCircle p (secondDigit p v.1 * v.2.1)

noncomputable def expPhase {p q M : ℕ} (w : (Fin M → ZMod q) → ResidueTriple p) :
    (Fin M → ZMod q) → ℂ :=
  fun t => (AddCircle.toCircle (phase p (w t)) : ℂ)

structure AdmissibleFamily (p q a b k : ℕ) [Fact p.Prime] where
  family : AffineInvariantFamily q (ResidueTriple p)
  const_fst_mem : ∀ M, (fun _ => ((1, 0, 0) : ResidueTriple p)) ∈ family.derivSubgroup M a
  const_snd_mem : ∀ M, (fun _ => ((0, 1, 0) : ResidueTriple p)) ∈ family.derivSubgroup M b
  const_thd_mem : ∀ M, (fun _ => ((0, 0, p) : ResidueTriple p)) ∈ family.derivSubgroup M k
  exists_lift : ∀ M (w : (Fin M → ZMod q) → ResidueTriple p), w ∈ family.carrier M →
    ∃ ℓ : (Fin M → ZMod q) → ZMod (p ^ 2),
      (fun t => ((0, 0, ℓ t) : ResidueTriple p)) ∈ family.derivSubgroup M a ∧
      ∀ t, reduction p (ℓ t) = (w t).2.1 - (w 0).2.1
  isNonclassicalPoly : ∀ n (V : (Fin n → ZMod q) → ResidueTriple p), V ∈ family.carrier n →
    IsNonclassicalPoly k (fun x => toCircle (p ^ 2) (V x).1) ∧
      IsNonclassicalPoly k (fun x => toCircle p (V x).2.1) ∧
      IsNonclassicalPoly k (fun x => toCircle (p ^ 2) (V x).2.2)

namespace AdmissibleFamily

variable {p q a b k : ℕ} [hp : Fact p.Prime] (A : AdmissibleFamily p q a b k)

def sndConstSubgroup (M : ℕ) : AddSubgroup ((Fin M → ZMod q) → ResidueTriple p) where
  carrier := {κ | ∀ t, (κ t).2.1 = (κ 0).2.1}
  add_mem' := fun {x y} hx hy t => by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Prod.snd_add, Prod.fst_add] at *
    rw [hx t, hy t]
  zero_mem' := fun t => rfl
  neg_mem' := fun {x} hx t => by
    simp only [Set.mem_ofPred_eq, Pi.neg_apply, Prod.snd_neg, Prod.fst_neg] at *
    rw [hx t]

open Classical in
noncomputable def chosenLift (M : ℕ) (g : (Fin M → ZMod q) → ZMod p) :
    (Fin M → ZMod q) → ZMod (p ^ 2) :=
  if hg : ∃ ℓ : (Fin M → ZMod q) → ZMod (p ^ 2),
      (fun t => ((0, 0, ℓ t) : ResidueTriple p)) ∈ A.family.derivSubgroup M a ∧
      ∀ t, reduction p (ℓ t) = g t
  then hg.choose else 0

noncomputable def shift (M : ℕ) (w : (Fin M → ZMod q) → ResidueTriple p) :
    (Fin M → ZMod q) → ResidueTriple p :=
  fun t => (1, 0, -A.chosenLift M (fun t' => (w t').2.1 - (w 0).2.1) t)

theorem chosenLift_spec (M : ℕ) {w : (Fin M → ZMod q) → ResidueTriple p}
    (hw : w ∈ A.family.carrier M) :
    (fun t => ((0, 0, A.chosenLift M (fun t' => (w t').2.1 - (w 0).2.1) t) : ResidueTriple p)) ∈
        A.family.derivSubgroup M a ∧
      ∀ t, reduction p (A.chosenLift M (fun t' => (w t').2.1 - (w 0).2.1) t) =
        (w t).2.1 - (w 0).2.1 := by
  obtain ⟨ℓ, hℓ, hℓg⟩ := A.exists_lift M w hw
  have hex : ∃ ℓ : (Fin M → ZMod q) → ZMod (p ^ 2),
      (fun t => ((0, 0, ℓ t) : ResidueTriple p)) ∈ A.family.derivSubgroup M a ∧
      ∀ t, reduction p (ℓ t) = (fun t' => (w t').2.1 - (w 0).2.1) t := ⟨ℓ, hℓ, hℓg⟩
  have hc : A.chosenLift M (fun t' => (w t').2.1 - (w 0).2.1) = hex.choose := by
    rw [chosenLift, dite_eq_left hex]
  rw [hc]
  exact hex.choose_spec

theorem shift_mem (M : ℕ) {w : (Fin M → ZMod q) → ResidueTriple p}
    (hw : w ∈ A.family.carrier M) : A.shift M w ∈ A.family.derivSubgroup M a := by
  have e : A.shift M w = (fun _ => ((1, 0, 0) : ResidueTriple p)) -
      (fun t => ((0, 0, A.chosenLift M (fun t' => (w t').2.1 - (w 0).2.1) t) :
        ResidueTriple p)) := by
    funext t
    simp [AdmissibleFamily.shift]
  rw [e]
  exact AddSubgroup.sub_mem _ (A.const_fst_mem M) (A.chosenLift_spec M hw).1

theorem shift_lift (M : ℕ) {w : (Fin M → ZMod q) → ResidueTriple p}
    (hw : w ∈ A.family.carrier M) (t : Fin M → ZMod q) :
    reduction p (A.shift M w t).2.2 = -((w t).2.1 - (w 0).2.1) := by
  show reduction p (-(A.chosenLift M (fun t' => (w t').2.1 - (w 0).2.1) t)) = _
  rw [map_neg, (A.chosenLift_spec M hw).2 t]

theorem shift_mem_sndConstSubgroup (M : ℕ) (w : (Fin M → ZMod q) → ResidueTriple p) :
    A.shift M w ∈ sndConstSubgroup M := fun _ => rfl

theorem shift_add (M : ℕ) (w κ : (Fin M → ZMod q) → ResidueTriple p)
    (hκ : κ ∈ sndConstSubgroup M) : A.shift M (w + κ) = A.shift M w := by
  have e : (fun t' => ((w + κ) t').2.1 - ((w + κ) 0).2.1) = fun t' => (w t').2.1 - (w 0).2.1 := by
    funext t'
    simp only [Pi.add_apply, Prod.snd_add, Prod.fst_add]
    rw [hκ t']
    abel
  unfold AdmissibleFamily.shift
  rw [e]

theorem expPhase_add_const_thd {M : ℕ} (w : (Fin M → ZMod q) → ResidueTriple p) (j : ℕ) :
    expPhase (w + j • fun _ => ((0, 0, p) : ResidueTriple p)) =
      fun t => (AddCircle.toCircle (j • toCircle p 1) : ℂ) * expPhase w t := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  funext t
  simp only [expPhase, Pi.add_apply, Pi.smul_apply]
  rw [← coe_toCircle_add]
  congr 2
  simp only [phase, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero,
    add_zero]
  rw [show toCircle (p ^ 2) ((w t).2.2 + j • (p : ZMod (p ^ 2))) =
      toCircle (p ^ 2) (w t).2.2 + j • toCircle (p ^ 2) (p : ZMod (p ^ 2)) by
    rw [toCircle_add]
    congr 1
    rw [← toCircleHom_apply, map_nsmul, toCircleHom_apply], toCircle_sq_self]
  abel

theorem expPhase_add_shift (M : ℕ) {w : (Fin M → ZMod q) → ResidueTriple p}
    (hw : w ∈ A.family.carrier M) :
    expPhase (w + p • A.shift M w) =
      expPhase (w + (w 0).2.1.val • fun _ => ((0, 0, p) : ResidueTriple p)) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rw [expPhase_add_const_thd]
  funext t
  simp only [expPhase]
  rw [← coe_toCircle_add]
  congr 2
  have hR : (w + p • A.shift M w) t = ((w t).1 + p, (w t).2.1,
      (w t).2.2 + (p : ZMod (p ^ 2)) * (A.shift M w t).2.2) := by
    simp only [Pi.add_apply, Pi.smul_apply, AdmissibleFamily.shift]
    ext <;> simp [nsmul_eq_mul]
  rw [hR]
  simp only [phase]
  have h1 : toCircle (p ^ 2) ((w t).2.2 + (p : ZMod (p ^ 2)) * (A.shift M w t).2.2) =
      toCircle (p ^ 2) (w t).2.2 - (toCircle p (w t).2.1 - toCircle p (w 0).2.1) := by
    rw [toCircle_add, toCircle_sq_mul, A.shift_lift M hw t, toCircle_neg, toCircle_sub]
    abel
  rw [h1, secondDigit_add, add_mul, one_mul, toCircle_add, ← toCircle_mul (w 0).2.1 1, mul_one]
  abel

end AdmissibleFamily

end B0057
