module

public import B0057.Cube.Filtered
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace B0057

open Finset Statements

structure AffineInvariantFamily (q : ℕ) (E : Type) [AddCommGroup E] where
  carrier : (r : ℕ) → AddSubgroup ((Fin r → ZMod q) → E)
  comp_mem : ∀ {r r' : ℕ} (φ : (Fin r → ZMod q) →+ (Fin r' → ZMod q)) (c : Fin r' → ZMod q)
    {Q : (Fin r' → ZMod q) → E}, Q ∈ carrier r' → (fun t => Q (φ t + c)) ∈ carrier r

namespace AffineInvariantFamily

variable {q : ℕ} {E : Type} [AddCommGroup E] (R : AffineInvariantFamily q E)

def projLeft (M j : ℕ) : (Fin (M + j) → ZMod q) →+ (Fin M → ZMod q) where
  toFun w i := w (Fin.castAdd j i)
  map_zero' := rfl
  map_add' _ _ := rfl

def projRight (M j : ℕ) : (Fin (M + j) → ZMod q) →+ (Fin j → ZMod q) where
  toFun w i := w (Fin.natAdd M i)
  map_zero' := rfl
  map_add' _ _ := rfl

def injLeft (M j : ℕ) : (Fin M → ZMod q) →+ (Fin (M + j) → ZMod q) where
  toFun t := Fin.append t 0
  map_zero' := by
    funext l
    refine Fin.addCases (fun i => ?_) (fun i => ?_) l <;> simp
  map_add' t t' := by
    funext l
    refine Fin.addCases (fun i => ?_) (fun i => ?_) l <;> simp

def injRight (M j : ℕ) : (Fin j → ZMod q) →+ (Fin (M + j) → ZMod q) where
  toFun u := Fin.append 0 u
  map_zero' := by
    funext l
    refine Fin.addCases (fun i => ?_) (fun i => ?_) l <;> simp
  map_add' u u' := by
    funext l
    refine Fin.addCases (fun i => ?_) (fun i => ?_) l <;> simp

theorem fin_append_eq_add {M j : ℕ} (t : Fin M → ZMod q) (u : Fin j → ZMod q) :
    Fin.append t u = injLeft M j t + injRight M j u := by
  funext l
  refine Fin.addCases (fun i => ?_) (fun i => ?_) l <;> simp [injLeft, injRight]

def unitDerivative {M j : ℕ} (Q : (Fin (M + j) → ZMod q) → E) (t : Fin M → ZMod q) : E :=
  cubeDiff (fun u : Fin j → ZMod q => Q (Fin.append t u)) (fun i => Pi.single i 1) 0

def unitDerivativeHom (M j : ℕ) :
    ((Fin (M + j) → ZMod q) → E) →+ ((Fin M → ZMod q) → E) where
  toFun Q := unitDerivative Q
  map_zero' := by
    funext t
    simp [unitDerivative, cubeDiff]
  map_add' Q Q' := by
    funext t
    exact cubeDiff_add_fun _ _ _ _

def derivSubgroup (M j : ℕ) : AddSubgroup ((Fin M → ZMod q) → E) :=
  (R.carrier (M + j)).map (unitDerivativeHom M j)

def combination {M n : ℕ} (h : Fin M → Fin n → ZMod q) :
    (Fin M → ZMod q) →+ (Fin n → ZMod q) :=
  (Fintype.linearCombination (ZMod q) h).toAddMonoidHom

theorem combination_apply {M n : ℕ} (h : Fin M → Fin n → ZMod q) (t : Fin M → ZMod q) :
    combination h t = ∑ i, t i • h i :=
  Fintype.linearCombination_apply (ZMod q) h t

theorem combination_single {M n : ℕ} (h : Fin M → Fin n → ZMod q) (i : Fin M) :
    combination h (Pi.single i 1) = h i := by
  rw [combination_apply]
  simp [Pi.single_apply]

theorem mem_derivSubgroup {M n j : ℕ} {V : (Fin n → ZMod q) → E} (hV : V ∈ R.carrier n)
    (φ : (Fin M → ZMod q) →+ (Fin n → ZMod q)) (x : Fin n → ZMod q)
    (d : Fin j → Fin n → ZMod q) :
    (fun t => cubeDiff (fun y => V (y + φ t)) d x) ∈ R.derivSubgroup M j := by
  let ψ : (Fin (M + j) → ZMod q) →+ (Fin n → ZMod q) :=
    (combination d).comp (projRight M j) + φ.comp (projLeft M j)
  refine ⟨fun w => V (ψ w + x), R.comp_mem ψ x hV, ?_⟩
  funext t
  have hψ : ∀ u, ψ (Fin.append t u) + x = combination d u + (φ t + x) := by
    intro u
    have h1 : projRight M j (Fin.append t u) = u := funext fun i => Fin.append_right t u i
    have h2 : projLeft M j (Fin.append t u) = t := funext fun i => Fin.append_left t u i
    simp only [ψ, AddMonoidHom.add_apply, AddMonoidHom.comp_apply, h1, h2]
    abel
  change cubeDiff (fun u => V (ψ (Fin.append t u) + x)) (fun i => Pi.single i 1) 0 = _
  simp only [hψ]
  rw [cubeDiff_comp_add, map_zero, zero_add, cubeDiff_translate, add_comm x]
  simp only [combination_single]

theorem mem_derivSubgroup_cons {M n j : ℕ} {V : (Fin n → ZMod q) → E} (hV : V ∈ R.carrier n)
    (φ : (Fin M → ZMod q) →+ (Fin n → ZMod q)) (x v : Fin n → ZMod q)
    (d : Fin j → Fin n → ZMod q) :
    (fun t => cubeDiff (fun y => V (y + φ t)) (Fin.cons v d) x) ∈ R.derivSubgroup M j := by
  have hV' : (fun z => V (z + v) - V z) ∈ R.carrier n := by
    refine AddSubgroup.sub_mem _ ?_ ?_
    · exact R.comp_mem (AddMonoidHom.id _) v hV
    · simpa using R.comp_mem (AddMonoidHom.id _) 0 hV
  have := R.mem_derivSubgroup hV' φ x d
  convert this using 2 with t
  rw [cubeDiff_cons]
  congr 1
  funext y
  simp only [fwdDiff]
  rw [add_right_comm]

theorem unitDerivative_eq {M j : ℕ} (Q : (Fin (M + j) → ZMod q) → E) (t : Fin M → ZMod q) :
    unitDerivative Q t =
      cubeDiff (fun y => Q (y + injLeft M j t)) (fun i => injRight M j (Pi.single i 1)) 0 := by
  rw [unitDerivative, cubeDiff_translate, zero_add]
  simp only [fin_append_eq_add]
  have := cubeDiff_comp_add (injRight M j) (injLeft M j t) Q (fun i => Pi.single i 1) 0
  rw [map_zero, zero_add] at this
  rw [← this]
  simp only [add_comm]

theorem derivSubgroup_succ_le (M j : ℕ) : R.derivSubgroup M (j + 1) ≤ R.derivSubgroup M j := by
  rintro _ ⟨Q, hQ, rfl⟩
  have h := R.mem_derivSubgroup_cons hQ (injLeft M (j + 1)) 0 (injRight M (j + 1) (Pi.single 0 1))
    (fun i => injRight M (j + 1) (Pi.single i.succ 1))
  convert h using 1
  funext t
  change unitDerivative Q t = _
  rw [unitDerivative_eq]
  congr 1
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp

theorem derivSubgroup_antitone (M : ℕ) : Antitone (R.derivSubgroup M) :=
  antitone_nat_of_succ_le fun j => R.derivSubgroup_succ_le M j

theorem derivSubgroup_le_carrier (M j : ℕ) : R.derivSubgroup M j ≤ R.carrier M := by
  rintro _ ⟨Q, hQ, rfl⟩
  have e : unitDerivativeHom M j Q = ∑ S : Finset (Fin j), ((-1 : ℤ) ^ (j - S.card)) •
      fun t => Q (injLeft M j t + injRight M j (0 + ∑ i ∈ S, Pi.single i 1)) := by
    funext t
    change unitDerivative Q t = _
    simp only [unitDerivative, cubeDiff, Finset.sum_apply, Pi.smul_apply, fin_append_eq_add]
  rw [e]
  exact AddSubgroup.sum_mem _ fun S _ => AddSubgroup.zsmul_mem _ (R.comp_mem _ _ hQ) _

def restriction {M n : ℕ} (h : Fin M → Fin n → ZMod q) (V : (Fin n → ZMod q) → E)
    (x : Fin n → ZMod q) : (Fin M → ZMod q) → E :=
  fun t => V (x + combination h t)

theorem restriction_zero_mem {M n : ℕ} (h : Fin M → Fin n → ZMod q) {V : (Fin n → ZMod q) → E}
    (hV : V ∈ R.carrier n) : restriction h V 0 ∈ R.carrier M := by
  have := R.comp_mem (combination h) 0 hV
  convert this using 2 with t
  simp [restriction]

def mobiusCoefficient {M n s : ℕ} (h : Fin M → Fin n → ZMod q)
    (c : Fin (s + 1) → Fin n → ZMod q) (V : (Fin n → ZMod q) → E) (I : Finset (Fin s)) :
    (Fin M → ZMod q) → E :=
  fun t => mixedDiff (fun y => V (y + combination h t) - V (combination h t))
    (fun i => c i.succ) I (c 0)

theorem restriction_vertex {M n s : ℕ} (h : Fin M → Fin n → ZMod q)
    (c : Fin (s + 1) → Fin n → ZMod q) (V : (Fin n → ZMod q) → E) (S : Finset (Fin s)) :
    restriction h V (c 0 + ∑ i ∈ S, c i.succ) =
      restriction h V 0 + ∑ I ∈ S.powerset, mobiusCoefficient h c V I := by
  funext t
  have := add_sum_eq_sum_mixedDiff (fun y => V (y + combination h t) - V (combination h t))
    (fun i => c i.succ) S (c 0)
  simp only [Pi.add_apply, Finset.sum_apply, restriction, mobiusCoefficient, zero_add]
  rw [← this]
  abel

theorem mobiusCoefficient_mem {M n s : ℕ} (h : Fin M → Fin n → ZMod q)
    (c : Fin (s + 1) → Fin n → ZMod q) {V : (Fin n → ZMod q) → E} (hV : V ∈ R.carrier n)
    (I : Finset (Fin s)) : mobiusCoefficient h c V I ∈ R.derivSubgroup M (max I.card 1) := by
  rcases I.eq_empty_or_nonempty with rfl | hI
  · rw [show max (∅ : Finset (Fin s)).card 1 = 1 by simp]
    have := R.mem_derivSubgroup hV (combination h) 0 (fun _ : Fin 1 => c 0)
    convert this using 2 with t
    rw [cubeDiff_eq_mixedDiff, mixedDiff_single]
    simp [mobiusCoefficient, mixedDiff_empty]
  · have hc : max I.card 1 = I.card := max_eq_left (Nat.one_le_iff_ne_zero.2
      (card_ne_zero.2 hI))
    rw [hc]
    have := R.mem_derivSubgroup hV (combination h) (c 0) (fun i => c (I.orderEmbOfFin rfl i).succ)
    convert this using 2 with t
    simp only [mobiusCoefficient]
    rw [mixedDiff_sub, mixedDiff_const _ _ hI, sub_zero, cubeDiff_eq_mixedDiff]
    have := mixedDiff_map (fun y => V (y + combination h t)) (fun i => c i.succ)
      (I.orderEmbOfFin rfl).toEmbedding univ (c 0)
    rw [map_orderEmbOfFin_univ] at this
    exact this.symm

theorem mobiusCoefficient_add {M n s : ℕ} (h : Fin M → Fin n → ZMod q)
    (c : Fin (s + 1) → Fin n → ZMod q) (V V' : (Fin n → ZMod q) → E) (I : Finset (Fin s)) :
    mobiusCoefficient h c (V + V') I = mobiusCoefficient h c V I + mobiusCoefficient h c V' I := by
  funext t
  simp only [mobiusCoefficient, Pi.add_apply]
  rw [← mixedDiff_add_fun]
  congr 1
  funext y
  abel

end AffineInvariantFamily

end B0057
