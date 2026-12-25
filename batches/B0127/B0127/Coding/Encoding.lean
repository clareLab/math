module

public import B0060.Statements.Main
public import Mathlib.Logic.Encodable.Basic

@[expose] public section

namespace B0127

open B0060.Statements B0060.Statements.BI Encodable

variable {I : ConstraintSystem} (vc : I.V → List ℕ) (cc : I.Con → List ℕ)
  (dc : (x : I.V) → I.D x → ℕ)

def varCode : Var I → List ℕ
  | .var x => [0, encode (vc x)]
  | .row γ => [1, encode (cc γ)]
  | .u => [2]
  | .v => [3]

def valCode : (z : Var I) → z.Val → List ℕ
  | .var x, a => [dc x a]
  | .row γ, t => List.ofFn fun i => dc (I.scope γ i) (t.1 i)
  | .u, b => [b.toNat]
  | .v, b => [b.toNat]

def tableCode : Table I → List ℕ
  | .E z => [0, encode (varCode vc cc z)]
  | .G γ i => [1, encode (cc γ), i]
  | .NOT => [2]
  | .AND => [3]
  | .M => [4]

def constCode : Const I → List ℕ
  | .zero => [0]
  | .one => [1]
  | .col => [2]
  | .val z a => [3, encode (varCode vc cc z), encode (valCode dc z a)]
  | .table T => [4, encode (tableCode vc cc T)]

def baseCode : Base I → List ℕ
  | .var z => [0, encode (varCode vc cc z)]
  | .s => [1]
  | .const κ => [2, encode (constCode vc cc dc κ)]

def tupleCode (l : List (List ℕ)) : ℕ := encode (l.map encode)

def eltCode : Elt I → List ℕ
  | .base o => [0, encode (baseCode vc cc dc o)]
  | .row T t _ =>
    [1, encode (tableCode vc cc T), tupleCode (List.ofFn fun i => baseCode vc cc dc (t i))]

variable {vc cc dc}

theorem varCode_injective (hv : Function.Injective vc) (hc : Function.Injective cc) :
    Function.Injective (varCode (I := I) vc cc) := by
  rintro (x | γ | _ | _) (y | δ | _ | _) h <;> simp [varCode] at h ⊢
  · exact hv h
  · exact hc h

theorem bool_toNat_injective : Function.Injective Bool.toNat := by
  rintro (_ | _) (_ | _) h <;> first | rfl | exact absurd h (by decide)

theorem valCode_injective (hd : ∀ x, Function.Injective (dc x)) (z : Var I) :
    Function.Injective (valCode dc z) := by
  cases z with
  | var x => intro a b h; exact hd x (List.cons.inj h).1
  | row γ =>
    intro t t' h
    refine Subtype.ext (funext fun i => hd _ ?_)
    exact congrFun (List.ofFn_inj.mp h) i
  | u => intro a b h; exact bool_toNat_injective (List.cons.inj h).1
  | v => intro a b h; exact bool_toNat_injective (List.cons.inj h).1

theorem tableCode_injective (hv : Function.Injective vc) (hc : Function.Injective cc) :
    Function.Injective (tableCode (I := I) vc cc) := by
  rintro (z | ⟨γ, i⟩ | _ | _ | _) (z' | ⟨γ', i'⟩ | _ | _ | _) h <;> simp [tableCode] at h ⊢
  · exact varCode_injective hv hc h
  · obtain ⟨h1, h2⟩ := h
    obtain rfl := hc h1
    exact ⟨rfl, heq_of_eq (Fin.ext h2)⟩

theorem constCode_injective (hv : Function.Injective vc) (hc : Function.Injective cc)
    (hd : ∀ x, Function.Injective (dc x)) :
    Function.Injective (constCode (I := I) vc cc dc) := by
  rintro (_ | _ | _ | ⟨z, a⟩ | T) (_ | _ | _ | ⟨z', a'⟩ | T') h <;> simp [constCode] at h ⊢
  · obtain ⟨h1, h2⟩ := h
    obtain rfl := varCode_injective hv hc h1
    exact ⟨rfl, heq_of_eq (valCode_injective hd z h2)⟩
  · exact tableCode_injective hv hc h

theorem baseCode_injective (hv : Function.Injective vc) (hc : Function.Injective cc)
    (hd : ∀ x, Function.Injective (dc x)) :
    Function.Injective (baseCode (I := I) vc cc dc) := by
  rintro (z | _ | κ) (z' | _ | κ') h <;> simp [baseCode] at h ⊢
  · exact varCode_injective hv hc h
  · exact constCode_injective hv hc hd h

theorem tupleCode_injective : Function.Injective tupleCode := fun _ _ h =>
  List.map_injective_iff.mpr encode_injective (encode_injective h)

theorem eltCode_injective (hv : Function.Injective vc) (hc : Function.Injective cc)
    (hd : ∀ x, Function.Injective (dc x)) :
    Function.Injective (eltCode (I := I) vc cc dc) := by
  rintro (o | ⟨T, t, ht⟩) (o' | ⟨T', t', ht'⟩) h <;> simp [eltCode] at h ⊢
  · exact baseCode_injective hv hc hd h
  · obtain ⟨h1, h2⟩ := h
    obtain rfl := tableCode_injective hv hc h1
    have h3 := List.ofFn_inj.mp (tupleCode_injective h2)
    have h4 : t = t' := funext fun i => baseCode_injective hv hc hd (congrFun h3 i)
    exact ⟨rfl, heq_of_eq h4⟩

end B0127
