module

public import B0064.Binary.Construction
public import B0040.Reduction.Orbit

@[expose] public section

namespace B0064

open B0040

open scoped commutatorElement

variable {P : FinPres} {w : Word P.n} {H : Type*} [Group H] {X : BinaryVar P w → H} {j : H}

theorem binary_inv (h : (binarySystem P w).IsSol X j) (v : BinaryVar P w) : (X v)⁻¹ = X v :=
  inv_eq_self_of_sq (h.pow_X v)

theorem binary_chain_rel (h : (binarySystem P w).IsSol X j) (ι : CInst P w) :
    Commute (X (.chain ι.side (chainIndex ι))) (X (.pref ι.fixed)) ∧
    ⁅X (.chain ι.side (chainIndex ι)), X (.pref ι.incoming)⁆ = X (.pref ι.fixed) := by
  refine ⟨binary_pair_comm h (ρ := .fx ι) rfl, ?_⟩
  have e := gadget_commutator h (.chain ι)
  cases ι with
  | left l k => exact e.symm
  | right d k =>
    have e' : X (.pref (CInst.right d k).fixed) =
        ⁅X (.pref (CInst.right d k).incoming), X (.chain .R (chainIndex (.right d k)))⁆ := e
    show ⁅X (.chain .R (chainIndex (.right d k))), X (.pref (CInst.right d k).incoming)⁆ = _
    rw [← commutatorElement_inv, ← e', binary_inv h]

theorem binary_pref_comm (h : (binarySystem P w).IsSol X j) (x y : PrefVar P w) :
    Commute (X (.pref x)) (X (.pref y)) := by
  by_cases hxy : x = y
  · rw [hxy]
  · exact binary_pair_comm h (ρ := .lc ⟨(x, y), hxy⟩) rfl

def binaryChainValue (X : BinaryVar P w → H) (σ : Side) (l : P.Letter) (k : Fin 4) : H :=
  X (.chain σ (l, k))

def binaryLetterOp (X : BinaryVar P w → H) (σ : Side) (l : P.Letter) : H :=
  binaryChainValue X σ l 2 * binaryChainValue X σ l 3 * binaryChainValue X σ l 2 *
    binaryChainValue X σ l 0 * binaryChainValue X σ l 1 * binaryChainValue X σ l 0

theorem cj_binaryLetterOp_left (h : (binarySystem P w).IsSol X j) (l : P.Letter) :
    cj (binaryLetterOp X .L l) (X (.pref ⟨0, 0, P.nilPref w⟩)) =
      X (.pref ⟨0, 0, ⟨[l], P.single_mem_prefixes w l⟩⟩) := by
  obtain ⟨a0, b0⟩ := binary_chain_rel h (.left l 0)
  obtain ⟨-, b1⟩ := binary_chain_rel h (.left l 1)
  obtain ⟨a2, b2⟩ := binary_chain_rel h (.left l 2)
  obtain ⟨a3, b3⟩ := binary_chain_rel h (.left l 3)
  exact cj_prod_six (binary_pref_comm h _ _) (binary_pref_comm h _ _) a0
    (b0.trans (binary_inv h _).symm) b1 a2 b2 a3 (b3.trans (binary_inv h _).symm)

theorem cj_binaryLetterOp_right (h : (binarySystem P w).IsSol X j) (d : P.NPref w) :
    cj (binaryLetterOp X .R (d.1.1.getLast d.2)) (X (.pref ⟨0, 0, (CInst.right d 0).src⟩)) =
      X (.pref ⟨0, 0, d.1⟩) := by
  obtain ⟨a0, b0⟩ := binary_chain_rel h (.right d 0)
  obtain ⟨-, b1⟩ := binary_chain_rel h (.right d 1)
  obtain ⟨a2, b2⟩ := binary_chain_rel h (.right d 2)
  obtain ⟨a3, b3⟩ := binary_chain_rel h (.right d 3)
  exact cj_prod_six (binary_pref_comm h _ _) (binary_pref_comm h _ _) a0
    (b0.trans (binary_inv h _).symm) b1 a2 b2 a3 (b3.trans (binary_inv h _).symm)

theorem binaryLetterOp_left_comm_right (h : (binarySystem P w).IsSol X j) (l l' : P.Letter) :
    Commute (binaryLetterOp X .L l) (binaryLetterOp X .R l') := by
  have hS : ∀ k k' : Fin 4,
      Commute (binaryChainValue X .L l k) (binaryChainValue X .R l' k') := fun k k' =>
    binary_pair_comm h (ρ := .lr (l, k) (l', k')) rfl
  have hL : ∀ k : Fin 4, Commute (binaryChainValue X .L l k) (binaryLetterOp X .R l') :=
    fun k => by
      simp only [binaryLetterOp]
      exact (((((hS k 2).mul_right (hS k 3)).mul_right (hS k 2)).mul_right (hS k 0)).mul_right
        (hS k 1)).mul_right (hS k 0)
  simp only [binaryLetterOp]
  exact (((((hL 2).mul_left (hL 3)).mul_left (hL 2)).mul_left (hL 0)).mul_left (hL 1)).mul_left
    (hL 0)

theorem binary_prefixAction (h : (binarySystem P w).IsSol X j) :
    PrefixAction (binaryLetterOp X .L) (binaryLetterOp X .R) fun u => X (.pref ⟨0, 0, u⟩) where
  comm := binaryLetterOp_left_comm_right h
  left := cj_binaryLetterOp_left h
  right := cj_binaryLetterOp_right h
  rel r hr hr0 := by
    have e := binary_prod h (.rel ⟨⟨r, P.rel_mem_prefixes w hr⟩, hr, hr0⟩)
    simp only [BinaryRow.row, BinaryRow.rhs, ZMod.val_zero, pow_zero, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one, val_one_of le_rfl, pow_one] at e
    rw [mul_eq_one_iff_eq_inv, binary_inv h] at e
    exact e

theorem binary_exists_perm_hom (h : (binarySystem P w).IsSol X j) :
    ∃ (O : Set H) (ψ : P.Grp →* Equiv.Perm O), ψ (P.word w) = 1 → j = 1 := by
  obtain ⟨O, ψ, hψ⟩ := (binary_prefixAction h).exists_perm_hom
  refine ⟨O, ψ, fun hw => ?_⟩
  have e1 := hψ hw
  have hmid : ∀ β : Bool, X (.mid β) = ⁅X (.endv 0), X (.pref ⟨0, 0, P.endPref w β⟩)⁆ :=
    fun β => gadget_commutator h (.endpt β 0)
  have hend : ∀ β : Bool, X (.endpt β) = ⁅X (.mid β), X (.endv 1)⁆ :=
    fun β => gadget_commutator h (.endpt β 1)
  have hm : X (.mid true) = X (.mid false) := by
    rw [hmid true, hmid false]
    exact congrArg (fun y => ⁅X (.endv 0), y⁆) e1
  have he : X (.endpt true) = X (.endpt false) := by
    rw [hend true, hend false, hm]
  have hread := binary_prod h .final
  simp only [BinaryRow.row, BinaryRow.rhs, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, val_one_of le_rfl, pow_one] at hread
  rw [← hread, he, ← sq]
  exact h.pow_X _

theorem binary_J_eq_one_of_word (hw : P.word w = 1) : (binarySystem P w).J = 1 := by
  obtain ⟨O, ψ, hψ⟩ := binary_exists_perm_hom (X := (binarySystem P w).x)
    (binarySystem P w).isSol_canonical
  exact hψ (by rw [hw, map_one])

theorem binary_nontrivialInFiniteQuotient_word_of_J
    (h : NontrivialInFiniteQuotient (binarySystem P w).J) :
    NontrivialInFiniteQuotient (P.word w) := by
  obtain ⟨F, _, _, φ, hφ⟩ := h
  obtain ⟨O, ψ, hψ⟩ := binary_exists_perm_hom (X := φ ∘ (binarySystem P w).x)
    ((binarySystem P w).isSol_canonical.map _ φ)
  have : Finite (Equiv.Perm O) :=
    Finite.of_injective (fun σ : Equiv.Perm O => (σ : O → O)) DFunLike.coe_injective
  exact ⟨Equiv.Perm O, inferInstance, this, ψ, fun h1 => hφ (hψ h1)⟩

end B0064
