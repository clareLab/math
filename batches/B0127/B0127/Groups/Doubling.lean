module

public import B0127.Groups.Relators
public import B0127.Groups.Wreath

@[expose] public section

namespace B0127.Groups

open B0060 B0060.Statements

theorem _root_.B0060.CommutingTriple.eq_mul {R : Type*} [Ring R] {a b c : R}
    (h : CommutingTriple a b c 1) (ha : a * a = 1)
    (hb : b * b = 1) : c = a * b := by
  have hab : a * b * (a * b) = 1 := by
    rw [mul_assoc, ← mul_assoc b, ← h.ab.eq, mul_assoc, hb, mul_one, ha]
  calc c = a * b * (a * b) * c := by rw [hab, one_mul]
    _ = a * b * (a * b * c) := by simp only [mul_assoc]
    _ = a * b := by rw [h.prod, mul_one]

abbrev DoubleLetter (V : Type) : Type := V ⊕ V ⊕ V ⊕ V ⊕ (V × V) ⊕ Unit

namespace DoubleLetter

variable {V : Type}

def X (g : V) : DoubleLetter V := .inl g
def Y (g : V) : DoubleLetter V := .inr (.inl g)
def P (g : V) : DoubleLetter V := .inr (.inr (.inl g))
def H (g : V) : DoubleLetter V := .inr (.inr (.inr (.inl g)))
def Z (g h : V) : DoubleLetter V := .inr (.inr (.inr (.inr (.inl (g, h)))))
def S : DoubleLetter V := .inr (.inr (.inr (.inr (.inr ()))))

end DoubleLetter

namespace RelSystem

open DoubleLetter

variable {V : Type} (𝓡 : RelSystem V)

def double (L : List V) : RelSystem (DoubleLetter V) where
  par := 𝓡.par.map (fun t => (X t.1, X t.2.1, X t.2.2.1, t.2.2.2)) ++
    L.map (fun g => (X g, Y g, P g, false)) ++ L.map (fun g => (P g, S, H g, false)) ++
    L.flatMap (fun g => L.map fun h => (X g, Y h, Z g h, false))
  conj := L.map (fun g => (S, X g, Y g, false)) ++
    𝓡.conj.map (fun t => (H t.1, Y t.2.1, X t.2.2.1, t.2.2.2))

theorem holds_of_holds_double {L : List V} (hL : ∀ x, x ∈ L) {R : Type*} [Ring R] [StarRing R]
    {W : DoubleLetter V → R} (h : (𝓡.double L).Holds W) : 𝓡.Holds fun g => W (X g) := by
  refine ⟨fun g => h.sa _, fun g => h.sq _, fun t ht => h.par _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem ht)))),
    fun t ht => ?_⟩
  have hk := h.conj _ (List.mem_append_right _ (List.mem_map_of_mem ht))
  have hS : W (S : DoubleLetter V) * W S = 1 := h.sq _
  have hYj : W (Y t.2.1) = W S * W (X t.2.1) * W S := by
    have e := h.conj _ (List.mem_append_left _ (List.mem_map_of_mem (hL t.2.1)))
    simp only [sgnOf, Bool.false_eq_true, ite_false, one_mul] at e
    exact e.symm
  have hPi : W (P t.1) = W (X t.1) * W (Y t.1) :=
    (h.par _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map_of_mem (hL t.1)))))).eq_mul (h.sq _) (h.sq _)
  have hTH := h.par _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map_of_mem (hL t.1))))
  have hHi : W (H t.1) = W (P t.1) * W S := hTH.eq_mul (h.sq _) hS
  have hHi' : W (H t.1) = W S * W (P t.1) := hHi.trans hTH.ab.eq
  have hc : Commute (W (X t.2.1)) (W (Y t.1)) :=
    (h.par _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨t.2.1, hL _,
      List.mem_map_of_mem (hL t.1)⟩))).ab
  have hPi' : W (P t.1) = W (Y t.1) * W (X t.1) := by
    have e := (h.par _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map_of_mem (hL t.1)))))).ab
    rw [hPi, e.eq]
  refine Eq.trans ?_ hk
  show W (X t.1) * W (X t.2.1) * W (X t.1) = W (H t.1) * W (Y t.2.1) * W (H t.1)
  calc W (X t.1) * W (X t.2.1) * W (X t.1)
      = W (X t.1) * W (X t.2.1) * (W (Y t.1) * W (Y t.1)) * W (X t.1) := by
        rw [h.sq (Y t.1), mul_one]
    _ = W (X t.1) * (W (Y t.1) * W (X t.2.1)) * W (Y t.1) * W (X t.1) := by
        rw [← hc.eq]; simp only [mul_assoc]
    _ = W (P t.1) * W (X t.2.1) * W (P t.1) := by
        rw [show W (X t.1) * (W (Y t.1) * W (X t.2.1)) * W (Y t.1) * W (X t.1) =
          W (X t.1) * W (Y t.1) * W (X t.2.1) * (W (Y t.1) * W (X t.1)) by
            simp only [mul_assoc], ← hPi, ← hPi']
    _ = W (P t.1) * (W S * W S) * W (X t.2.1) * (W S * W S) * W (P t.1) := by
        rw [hS, mul_one, mul_one]
    _ = W (H t.1) * W (Y t.2.1) * W (H t.1) := by
        rw [show W (H t.1) * W (Y t.2.1) * W (H t.1) =
          W (P t.1) * W S * (W S * W (X t.2.1) * W S) * (W S * W (P t.1)) by
            rw [← hHi, ← hYj, ← hHi']]
        simp only [mul_assoc]

end RelSystem

end B0127.Groups
