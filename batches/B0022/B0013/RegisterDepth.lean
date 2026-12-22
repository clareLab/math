module

public import B0013.RegisterWords
public import B0013.WideBits
public import B0013.BitProgram

@[expose] public section

namespace B0013.Register
open Statements Finset

open B0013.Bits Wide.Uniform

def universalRadius (d k : Nat) := (coefficient d + d + 1)*(k+1)^exponent d

theorem radii_le_universalRadius {d k b : Nat} (wide : 3 ≤ d) (cap : b ≤ k) :
    outerRadius k b d ≤ universalRadius d k ∧ radius b d ≤ universalRadius d k ∧
      k ≤ universalRadius d k := by
  have one : k+1 ≤ (k+1)^exponent d := Nat.le_self_pow (by simp [exponent]) _
  have gap : d-1 ≤ exponent d :=
    (Nat.le_mul_of_pos_right _ (show 0 < d-2 by omega)).trans (Nat.le_succ _)
  have both : (b+1)^(d-1) ≤ (k+1)^exponent d :=
    (Nat.pow_le_pow_left (by omega : b+1 ≤ k+1) _).trans
      (Nat.pow_le_pow_right (by omega) gap)
  exact ⟨(outer_exponent (by omega) cap).trans (Nat.mul_le_mul_right _ (by omega)),
    (count_order b d).trans (Nat.mul_le_mul (by omega) both),
    (Nat.le_succ k).trans (one.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))⟩

def depth (d : Nat) (p : Instance) := universalRadius d (Raw.existCount p) + width p.1.length

theorem depth_spec (d : Nat) (p : Instance) :
    0 < depth d p ∧ 2^universalRadius d (Raw.existCount p)*p.1.length < 2^depth d p := by
  rw [depth, width_nat, pow_add]
  refine ⟨by omega, Nat.mul_lt_mul_of_pos_left ?_ (Nat.pow_pos (by decide))⟩
  exact (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

def takeOne (c x : Raw.QuantTag) : Word := if x = c then [false] else []

private theorem count (c : Raw.QuantTag) (l : List Raw.QuantTag) :
    l.flatMap (takeOne c) = unary (Raw.mark l c).card := by
  induction l using List.reverseRecOn with
  | nil => simp [Raw.mark, tagged, unary]
  | append_singleton l x ih =>
    have eq : Raw.mark (l ++ [x]) c =
        if x = c then insert l.length (Raw.mark l c) else Raw.mark l c := by
      ext i
      by_cases last : i = l.length
      · subst i
        rw [Raw.member]
        by_cases hit : x = c <;> simp [hit, Raw.member]
      by_cases lt : i < l.length
      · simp only [Raw.member, List.getElem?_append_left lt]
        split <;> simp [Raw.member, last]
      have far : (l ++ [x])[i]? = none := List.getElem?_eq_none (by simp; omega)
      have far' : l[i]? = none := List.getElem?_eq_none (by omega)
      rw [Raw.member, far]
      split <;> simp [Raw.member, last, far']
    have fresh : l.length ∉ Raw.mark l c := by simp [Raw.member]
    rw [List.flatMap_append, ih, eq]
    by_cases hit : x = c
    · simp [hit, takeOne, card_insert_of_notMem fresh, unary, List.replicate_add]
    simp [hit, takeOne]

theorem existCount_poly : PolyUnaryFrom (id : Instance → Instance) Raw.existCount := by
  have mark (c : Raw.QuantTag) :
      PolyUnaryFrom (id : Instance → Instance) (fun p => (Raw.mark p.1 c).card) := by
    have emit : Poly (takeOne c) :=
      ((Poly.ident.eq (Poly.const c)).ite (Poly.const [false])
        (Poly.const [])).congr (by simp [takeOne])
    exact ⟨_, emit.flatMap.comp Poly.fst, fun p => count _ p.1⟩
  exact (mark (false, true)).add (mark (true, true))

theorem depth_poly (d : Nat) : Poly (fun p => unary (depth d p)) := by
  have radiusOn :
      PolyUnaryFrom (id : Instance → Instance) (fun p => universalRadius d (Raw.existCount p)) :=
    (PolyUnaryFrom.const _).mul ((existCount_poly.add (.const 1)).pow _)
  have len : Poly (fun p : Instance => Bits.encode p.1.length) :=
    Poly.pack.comp (Poly.length.comp Poly.fst)
  have size : PolyUnaryFrom (id : Instance → Instance) (fun p => width p.1.length) :=
    ⟨_, Poly.copies.comp (len.pair (Poly.const false)), fun _ => rfl⟩
  obtain ⟨_, work, eq⟩ := radiusOn.add size
  exact work.congr eq

end B0013.Register
