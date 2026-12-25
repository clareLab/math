module

public import B0015.Search.Layout

@[expose] public section

namespace B0015.Search

variable {n d : ℕ} {ι α : Type}

private theorem accepts_flatMap (xs : List α) (f : α → Formula ι) (y : ι → Bool) :
    accepts (xs.flatMap f) y = true ↔ ∀ i ∈ xs, accepts (f i) y = true := by
  simp only [accepts, List.all_flatMap, List.all_eq_true]

theorem guard_iff (p gate z : ι) (lo hi : Bool) (y : ι → Bool) :
    accepts (guard p gate z lo hi) y = true ↔
      (y gate ≠ y p → y z = if y p then hi else lo) := by
  simp only [guard, accepts, List.all_cons, List.all_nil, List.any_cons, List.any_nil, bit]
  cases y p <;> cases y gate <;> cases y z <;> cases lo <;> cases hi <;> decide

def Selected (y : Var n d → Bool) (t : Tag d) : Prop :=
  y polarity = t.2.2 ∧
  (∀ i, y (uEq i) = (t.2.2 ^^ decide (binary d t.1 = i))) ∧
  (∀ i, y (uLe i) = (t.2.2 ^^ decide (binary d t.1 ≤ i))) ∧
  (∀ i, y (vEq i) = (t.2.2 ^^ decide (binary d t.2.1 = i))) ∧
  (∀ i, y (vLe i) = (t.2.2 ^^ decide (binary d t.2.1 ≤ i))) ∧
  ∀ ij, y (selector ij) = (t.2.2 ^^ (decide (t.1 = ij.1) && decide (t.2.1 = ij.2)))

theorem selects_iff (y : Var n d → Bool) :
    accepts (selects n d) y = true ↔ ∃ t, Selected y t := by
  simp only [selects, accepts_append, Bool.and_eq_true, oneHot_iff, accepts_flatMap,
    mem_each, true_implies, both_iff]
  constructor
  · rintro ⟨⟨⟨i, row, rrun⟩, ⟨j, col, crun⟩⟩, cells⟩
    refine ⟨((binary d).symm i, (binary d).symm j, y polarity), rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [Equiv.apply_symm_apply] using row
    · simpa only [Equiv.apply_symm_apply] using rrun
    · simpa only [Equiv.apply_symm_apply] using col
    · simpa only [Equiv.apply_symm_apply] using crun
    · intro ij
      rw [cells, row, col]
      cases y polarity <;> simp [Equiv.symm_apply_eq]
  · rintro ⟨t, h, row, rrun, col, crun, cells⟩
    refine ⟨⟨⟨binary d t.1, ?_, ?_⟩, ⟨binary d t.2.1, ?_, ?_⟩⟩, ?_⟩
    · simpa only [h] using row
    · simpa only [h] using rrun
    · simpa only [h] using col
    · simpa only [h] using crun
    · intro ij
      rw [cells, row, col, h]
      cases t.2.2 <;> simp

variable {y : Var n d → Bool} {t : Tag d}

theorem Selected.active (sel : Selected y t) (ij : Cell d) :
    y (selector ij) ≠ y polarity ↔ ij = (t.1, t.2.1) := by
  obtain ⟨a,b⟩ := ij
  rw [sel.2.2.2.2.2, sel.1]
  cases t.2.2 <;> simp <;> grind

def write (T : Table n d) (k : ℕ) : Formula (Var n d) :=
  (each (cellIndex d)).flatMap fun ij => lines n d ij ++ bind T k ij

theorem write_iff (T : Table n d) (k : ℕ) (sel : Selected y t) :
    accepts (write T k) y = true ↔
      (∀ rs, y (codeVar rs) = codeBit t rs) ∧ matchesAt k (raw y) (T t) := by
  simp only [write, accepts_flatMap, mem_each, true_implies, accepts_append, Bool.and_eq_true,
    lines, bind, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, guard_iff,
    sel.active]
  constructor
  · intro h
    obtain ⟨a,b⟩ := h (t.1,t.2.1)
    constructor
    · intro rs
      rw [a rs rfl, sel.1]
      cases t with | mk i t =>
        obtain ⟨j,p⟩ := t
        cases p <;> rfl
    · intro i hi
      rw [raw, b i hi rfl, sel.1]
      obtain ⟨i,j,p⟩ := t
      cases p <;> rfl
  · rintro ⟨codeVars, bits⟩ ij
    constructor
    · intro rs hit
      subst ij
      rw [codeVars, sel.1]
      obtain ⟨i,j,p⟩ := t
      cases p <;> rfl
    · intro i hi hit
      subst ij
      rw [sel.1, ← show raw y i = y (src i) from rfl, bits i hi]
      obtain ⟨i,j,p⟩ := t
      cases p <;> rfl

theorem padding_ok (x : Vec n) (t : Tag d) :
    accepts (padding n d) (encode x t) = true := by
  have zero : ∀ a : Vec d, parity (fun _ => false) a = false := by
    intro a
    have eq := parity_xor (fun _ => false) (fun _ => false) a
    simpa using eq
  have eq : encode x t (codeVar (zeroCell d)) = encode x t polarity := by
    change codeBit t (zeroCell d) = t.2.2
    simp [codeBit, zeroCell, zero]
  cases hp : encode x t polarity <;> simp [accepts, padding, List.all_map, List.all_eq_true, eq, hp]

theorem selected_code (x : Vec n) (t : Tag d) : Selected (encode x t) t :=
  ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem Selected.eq (sel : Selected y t) (codeVars : ∀ rs, y (codeVar rs) = codeBit t rs) :
    y = encode (raw y) t := by
  obtain ⟨hp,hu,hur,hv,hvr,hq⟩ := sel
  funext w
  rcases w with i | p | i | i | i | i | ij | ij
  · rfl
  · have one : p = 0 := Subsingleton.elim _ _
    subst p
    exact hp
  · exact hu i
  · exact hur i
  · exact hv i
  · exact hvr i
  · exact hq ij
  · exact codeVars ij

theorem lift_eq (d : ℕ) (F : Formula (Fin n)) (y : Var n d → Bool) :
    accepts (lift d F) y = accepts F (raw y) := by
  simp only [lift, accepts, List.all_map, Function.comp_def, List.any_map]
  rfl

theorem compile_iff (F : Formula (Fin n)) (T : Table n d) (k : ℕ) (y : Var n d → Bool) :
    accepts (compile F T k) y = true ↔
      ∃ (t : Tag d) (x : Vec n), accepts F x = true ∧ matchesAt k x (T t) ∧ y = encode x t := by
  change accepts (lift d F ++ padding n d ++ selects n d ++ write T k) y = true ↔ _
  simp only [accepts_append, Bool.and_eq_true, lift_eq, selects_iff]
  constructor
  · rintro ⟨⟨⟨good,_⟩,t,sel⟩,written⟩
    obtain ⟨f,b⟩ := (write_iff T k sel).mp written
    exact ⟨t, raw y, good, b, sel.eq f⟩
  · rintro ⟨t,x,good,b,rfl⟩
    exact ⟨⟨⟨good,padding_ok x t⟩,t,selected_code x t⟩,
      (write_iff T k (selected_code x t)).mpr ⟨fun _ => rfl,b⟩⟩

end B0015.Search
