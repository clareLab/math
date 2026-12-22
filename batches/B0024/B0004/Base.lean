import B0004.Cycles
import B0004.Gadget

namespace B0004

open Finset Statements

def xorL {α : Type} (f : α → Bool) : List α → Bool
  | [] => false
  | a :: l => f a ^^ xorL f l

lemma xorL_map {α β : Type} (f : β → Bool) (g : α → β) (l : List α) :
    xorL f (l.map g) = xorL (fun a => f (g a)) l := by
  induction l <;> simp [xorL, *]

lemma sgn_xorL {α : Type} (f : α → Bool) (l : List α) :
    sgn (xorL f l) = (l.map (fun a => sgn (f a))).prod := by
  induction l with
  | nil => simp [xorL, sgn]
  | cons a l ih => simp [xorL, sgn_xor, ih]

lemma xorL_append {α : Type} (f : α → Bool) (l l' : List α) :
    xorL f (l ++ l') = (xorL f l ^^ xorL f l') := by
  induction l <;> simp [xorL, *]

section Group

variable {B : Type}

lemma pos_val (ρ : XorCycle B) (j : Fin ρ.len) (i0 : Fin ρ.1.length) (m : Fin 3)
    (h : (j : ℕ) = i0 + ρ.1.length * m) : ρ.pos j = ρ.1.get i0 m := by
  have hq : 0 < ρ.1.length := by have := i0.isLt; omega
  simp only [XorCycle.pos, h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i0.isLt,
    Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt i0.isLt, zero_add]

lemma pfx_len (ρ : XorCycle B) (y : B → Bool) :
    pfx ρ y ρ.len = xorL (fun g : Fin 3 → B => par3 (fun m => y (g m))) ρ.1 := by
  apply sgn_inj
  rw [sgn_pfx, sgn_xorL, ← Fin.prod_univ_eq_prod_range (fun i => sgn (uAt ρ y i)) ρ.len,
    ← Fin.prod_univ_fun_getElem ρ.1 (fun g => sgn (par3 fun m => y (g m)))]
  simp only [uAt_eq]
  refine (Fintype.prod_equiv finProdFinEquiv (fun p => sgn (y (ρ.1.get p.2 p.1))) _
    fun p => by simp only [pos_val ρ (finProdFinEquiv p) p.2 p.1 rfl]).symm.trans ?_
  rw [Fintype.prod_prod_type, prod_comm]
  simp [Fin.prod_univ_three, par3, sgn_xor, mul_assoc]

end Group

section Sys

variable {S : Type}

def lam {G : ℕ} (y : Base S G → Bool) (s : S) : Bool := par3 (fun k => y (.inl (s, k)))

def gz {G : ℕ} (y : Base S G → Bool) (g : Fin G) : Fin 9 → Bool := fun k => y (.inr (g, k))

abbrev GadgetClauses {G : ℕ} (y : Base S G → Bool) : Prop :=
  ∀ (g : Fin G) (j : Fin 3), ClauseOK (gz y g) j

variable (sys : System S)

abbrev EqsOK (l : S → Bool) : Prop := ∀ e ∈ sys.eqs, xorL l e.1 = e.2

abbrev CondOK (l : S → Bool) : Prop := ∀ γ ∈ sys.conds, l γ.cond = true → xorL l γ.rhs = false

lemma cycles_forall (P : XorCycle (Base S sys.conds.length) → Prop) :
    (∀ ρ ∈ sys.cycles, P ρ) ↔ (∀ e ∈ sys.eqs, P (e.1.map symBit, e.2)) ∧
      ∀ g : Fin sys.conds.length,
        (∀ j : Fin 3, P ([condBit g j, symBit (sys.conds.get g).cond], false)) ∧
        P ((fun j => condBit g j 2) :: symBit (sys.conds.get g).cond ::
          (sys.conds.get g).rhs.map symBit, false) := by
  simp only [System.cycles, List.forall_mem_append, List.forall_mem_map, List.forall_mem_flatMap,
    List.mem_finRange, true_implies, List.forall_mem_cons, List.mem_nil_iff, false_implies,
    implies_true, and_true]

lemma cyclePar_iff (y : Base S sys.conds.length → Bool) :
    CyclePar sys.cycles y ↔ EqsOK sys (lam y) ∧ ∀ g : Fin sys.conds.length,
      (∀ j, par3 (gv (gz y g) j) = lam y (sys.conds.get g).cond) ∧
      par3 (fun j => gv (gz y g) j 2) =
        (lam y (sys.conds.get g).cond ^^ xorL (lam y) (sys.conds.get g).rhs) := by
  have : CyclePar sys.cycles y ↔ ∀ ρ ∈ sys.cycles, pfx ρ y ρ.len = ρ.2 :=
    ⟨fun h ρ hρ => by obtain ⟨r, rfl⟩ := List.get_of_mem hρ; exact h r,
      fun h r => h _ (List.get_mem _ r)⟩
  rw [this, cycles_forall]
  simp only [pfx_len, xorL_map, xorL, Bool.xor_false, bne_eq_false_iff_eq]
  rfl

variable [DecidableEq S] [Fintype S]

def BSol : Finset (Base S sys.conds.length → Bool) :=
  univ.filter fun y => CyclePar sys.cycles y ∧ GadgetClauses y

lemma mem_BSol (y : Base S sys.conds.length → Bool) :
    y ∈ BSol sys ↔ EqsOK sys (lam y) ∧ ∀ g : Fin sys.conds.length,
      GadgetOK (gz y g) (lam y (sys.conds.get g).cond) (xorL (lam y) (sys.conds.get g).rhs) := by
  simp only [BSol, mem_filter, mem_univ, true_and, cyclePar_iff, GadgetClauses, GadgetOK,
    forall_and, and_assoc]

end Sys

end B0004
