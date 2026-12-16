import B0004.Rings
import B0004.Gate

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

lemma pos_val (ρ : ParityRing B) (j : Fin ρ.len) (i0 : Fin ρ.1.length) (m : Fin 3)
    (h : (j : ℕ) = i0 + ρ.1.length * m) : ρ.pos j = ρ.1.get i0 m := by
  have hq : 0 < ρ.1.length := by have := i0.isLt; omega
  simp only [ParityRing.pos, h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i0.isLt,
    Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt i0.isLt, zero_add]

lemma pfx_len (ρ : ParityRing B) (y : B → Bool) :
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

abbrev GateCl {G : ℕ} (y : Base S G → Bool) : Prop := ∀ (g : Fin G) (j : Fin 3), ClauseOK (gz y g) j

variable (sys : System S)

abbrev LogOK (l : S → Bool) : Prop := ∀ e ∈ sys.eqs, xorL l e.1 = e.2

abbrev GateOK (l : S → Bool) : Prop := ∀ γ ∈ sys.gates, l γ.act = true → xorL l γ.rhs = false

lemma rings_forall (P : ParityRing (Base S sys.gates.length) → Prop) :
    (∀ ρ ∈ sys.rings, P ρ) ↔ (∀ e ∈ sys.eqs, P (e.1.map master, e.2)) ∧
      ∀ g : Fin sys.gates.length,
        (∀ j : Fin 3, P ([gbit g j, master (sys.gates.get g).act], false)) ∧
        P ((fun j => gbit g j 2) :: master (sys.gates.get g).act ::
          (sys.gates.get g).rhs.map master, false) := by
  simp only [System.rings, List.forall_mem_append, List.forall_mem_map, List.forall_mem_flatMap,
    List.mem_finRange, true_implies, List.forall_mem_cons, List.mem_nil_iff, false_implies,
    implies_true, and_true]

lemma ringPar_iff (y : Base S sys.gates.length → Bool) :
    RingPar sys.rings y ↔ LogOK sys (lam y) ∧ ∀ g : Fin sys.gates.length,
      (∀ j, par3 (gv (gz y g) j) = lam y (sys.gates.get g).act) ∧
      par3 (fun j => gv (gz y g) j 2) =
        (lam y (sys.gates.get g).act ^^ xorL (lam y) (sys.gates.get g).rhs) := by
  have : RingPar sys.rings y ↔ ∀ ρ ∈ sys.rings, pfx ρ y ρ.len = ρ.2 :=
    ⟨fun h ρ hρ => by obtain ⟨r, rfl⟩ := List.get_of_mem hρ; exact h r,
      fun h r => h _ (List.get_mem _ r)⟩
  rw [this, rings_forall]
  simp only [pfx_len, xorL_map, xorL, Bool.xor_false, bne_eq_false_iff_eq]
  rfl

variable [DecidableEq S] [Fintype S]

def BSol : Finset (Base S sys.gates.length → Bool) :=
  univ.filter fun y => RingPar sys.rings y ∧ GateCl y

lemma mem_BSol (y : Base S sys.gates.length → Bool) :
    y ∈ BSol sys ↔ LogOK sys (lam y) ∧ ∀ g : Fin sys.gates.length,
      GateLocal (gz y g) (lam y (sys.gates.get g).act) (xorL (lam y) (sys.gates.get g).rhs) := by
  simp only [BSol, mem_filter, mem_univ, true_and, ringPar_iff, GateCl, GateLocal, forall_and,
    and_assoc]

end Sys

end B0004
