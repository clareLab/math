module

public import B0151.Reduction.LinearPrimrec
public import B0064.Statements.Main
public import Mathlib.Data.List.GetD

@[expose] public section

namespace B0151

open B0040 B0064

def consVarRaw {r : ℕ} (c : Constraint r) (k : ℕ) : ℕ := c.vars.getD k c.vars.headI

def consRhsRaw {r : ℕ} : Constraint r → ℕ
  | .zero _ => 0
  | .tri _ _ _ b => b.val

section Instance

variable {r : ℕ} (X : Instance r)

theorem length_toLin_cons : X.toLin.cons.length = X.length := by
  simp [Instance.toLin]

theorem toLin_cons_getElem (i : ℕ) (hi : i < X.toLin.cons.length) :
    X.toLin.cons[i] = X.toLinCons (X[i]'(by simpa [length_toLin_cons] using hi))
      (List.getElem_mem _) := by
  simp [Instance.toLin]

theorem consPositions_toLinCons (c : Constraint r) (hc : c ∈ X) :
    (consPositions (X.toLinCons c hc)).map Fin.val = List.range c.vars.length := by
  cases c <;> rfl

theorem consVar_toLinCons (c : Constraint r) (hc : c ∈ X) (k : Fin 3) :
    (consVar (X.toLinCons c hc) k).1 = consVarRaw c k.val := by
  cases c <;> fin_cases k <;> rfl

theorem consVar_getElem (i : ℕ) (hi : i < X.toLin.cons.length) (k : Fin 3) :
    ((consVar X.toLin.cons[i] k : X.vars) : ℕ) =
      consVarRaw (X[i]'(by simpa [length_toLin_cons] using hi)) k.val := by
  rw [toLin_cons_getElem X i hi]
  exact consVar_toLinCons X _ _ k

theorem rhs_toLinCons [NeZero r] {m : ℕ} (c : Constraint r) (hc : c ∈ X) :
    (((X.toLinCons c hc).rhs : ℤ) : ZMod m).val = consRhsRaw c % m := by
  cases c with
  | zero x => simp [Instance.toLinCons, LinCons.rhs, consRhsRaw]
  | tri x y z b =>
    simp only [Instance.toLinCons, LinCons.rhs, consRhsRaw]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt b.2, Int.cast_natCast, ZMod.val_natCast]

theorem mem_vars_iff {x : ℕ} : x ∈ X.vars ↔ x ∈ X.flatMap Constraint.vars := by
  simp [Instance.vars]

end Instance

section Codes

variable {r p : ℕ} {X : Instance r} {S : LinSys p}

def auxCode : Aux X.toLin → ℕ
  | .occ i k => Nat.pair 0 (Nat.pair i k)
  | .var v => Nat.pair 1 v.1
  | .root => Nat.pair 2 0

theorem auxCode_injective : Function.Injective (auxCode (X := X)) := by
  intro a b h
  rcases a with ⟨i, k⟩ | v | _ <;> rcases b with ⟨i', k'⟩ | v' | _ <;>
    simp only [auxCode, Nat.pair_eq_pair, Nat.reduceEqDiff,
      true_and, false_and, reduceCtorEq] at h <;>
    first
      | rfl
      | rw [Subtype.ext h]
      | (obtain ⟨h1, h2⟩ := h
         rw [Fin.ext h1, Fin.ext h2])

def liftVarCode (ev : S.V → ℕ) : LiftVar X.toLin S → ℕ
  | .var v => Nat.pair 0 v.1
  | .occ i k => Nat.pair 1 (Nat.pair i k)
  | .aux d => Nat.pair 2 (auxCode d)
  | .copy d v => Nat.pair 3 (Nat.pair (auxCode d) (ev v))
  | .link d v => Nat.pair 4 (Nat.pair (auxCode d) (ev v))

theorem liftVarCode_injective {ev : S.V → ℕ} (hev : Function.Injective ev) :
    Function.Injective (liftVarCode (X := X) ev) := by
  intro a b h
  rcases a with v | ⟨i, k⟩ | d | ⟨d, v⟩ | ⟨d, v⟩ <;>
  rcases b with v' | ⟨i', k'⟩ | d' | ⟨d', v'⟩ | ⟨d', v'⟩ <;>
  simp only [liftVarCode, Nat.pair_eq_pair, Nat.reduceEqDiff,
    true_and, false_and, reduceCtorEq] at h <;>
  first
    | rw [Subtype.ext h]
    | rw [auxCode_injective h]
    | (obtain ⟨h1, h2⟩ := h
       first
        | rw [Fin.ext h1, Fin.ext h2]
        | rw [auxCode_injective h1, hev h2])

def liftRowCode (ev : S.V → ℕ) (er : S.R → ℕ) : LiftRow X.toLin S → ℕ
  | .cons i => Nat.pair 0 i
  | .occ i k => Nat.pair 1 (Nat.pair i k)
  | .var v => Nat.pair 2 v.1
  | .root => Nat.pair 3 0
  | .copyPow d v => Nat.pair 4 (Nat.pair (auxCode d) (ev v))
  | .auxPow d => Nat.pair 5 (auxCode d)
  | .link d v => Nat.pair 6 (Nat.pair (auxCode d) (ev v))
  | .copyRow d ρ => Nat.pair 7 (Nat.pair (auxCode d) (er ρ))

theorem liftRowCode_injective {ev : S.V → ℕ} (hev : Function.Injective ev) {er : S.R → ℕ}
    (her : Function.Injective er) : Function.Injective (liftRowCode (X := X) ev er) := by
  intro a b h
  rcases a with i | ⟨i, k⟩ | v | _ | ⟨d, v⟩ | d | ⟨d, v⟩ | ⟨d, ρ⟩ <;>
  rcases b with i' | ⟨i', k'⟩ | v' | _ | ⟨d', v'⟩ | d' | ⟨d', v'⟩ | ⟨d', ρ'⟩ <;>
  simp only [liftRowCode, Nat.pair_eq_pair, Nat.reduceEqDiff,
    true_and, false_and, reduceCtorEq] at h <;>
  first
    | rfl
    | rw [Fin.ext h]
    | rw [Subtype.ext h]
    | rw [auxCode_injective h]
    | (obtain ⟨h1, h2⟩ := h
       first
        | rw [Fin.ext h1, Fin.ext h2]
        | rw [auxCode_injective h1, hev h2]
        | rw [auxCode_injective h1, her h2])

end Codes

section Lists

variable (m p : ℕ)

def varList {r : ℕ} (X : Instance r) : List ℕ := X.flatMap Constraint.vars

def occList {r : ℕ} (X : Instance r) : List (ℕ × ℕ) :=
  (List.range X.length).flatMap fun i => (List.range 3).map fun k => (i, k)

def auxList {r : ℕ} (X : Instance r) : List ℕ :=
  (occList X).map (fun ik => Nat.pair 0 (Nat.pair ik.1 ik.2)) ++
    (varList X).map (Nat.pair 1) ++ [Nat.pair 2 0]

def liftVars {r : ℕ} (X : Instance r) (C : SystemCode) : List ℕ :=
  (varList X).map (Nat.pair 0) ++
  (occList X).map (fun ik => Nat.pair 1 (Nat.pair ik.1 ik.2)) ++
  (auxList X).map (Nat.pair 2) ++
  (auxList X).flatMap (fun d => C.1.map fun v => Nat.pair 3 (Nat.pair d v)) ++
  (auxList X).flatMap (fun d => C.1.map fun v => Nat.pair 4 (Nat.pair d v))

def copyRowRaw (d : ℕ) (x : ℕ × List (ℕ × ℕ) × ℕ) : List (ℕ × ℕ) :=
  x.2.1.map (fun e => (Nat.pair 3 (Nat.pair d e.1), e.2 % m)) ++
    if x.2.2 = 0 then [] else [(Nat.pair 2 d, (m - x.2.2 % m) % m)]

def liftRows {r : ℕ} (X : Instance r) (C : SystemCode) : List (ℕ × List (ℕ × ℕ) × ℕ) :=
  (List.range X.length).map (fun i => (Nat.pair 0 i,
    (List.range (X.getD i (.zero 0)).vars.length).map fun k =>
      (Nat.pair 1 (Nat.pair i k), (1 : ZMod m).val), consRhsRaw (X.getD i (.zero 0)) % m)) ++
  (occList X).map (fun ik => (Nat.pair 1 (Nat.pair ik.1 ik.2),
    [(Nat.pair 1 (Nat.pair ik.1 ik.2), (1 : ZMod m).val),
      (Nat.pair 0 (consVarRaw (X.getD ik.1 (.zero 0)) ik.2), (-1 : ZMod m).val),
      (Nat.pair 2 (Nat.pair 0 (Nat.pair ik.1 ik.2)), (-1 : ZMod m).val)], (0 : ZMod m).val)) ++
  (varList X).map (fun v => (Nat.pair 2 v, [(Nat.pair 0 v, (r : ZMod m).val),
    (Nat.pair 2 (Nat.pair 1 v), (-1 : ZMod m).val)], (0 : ZMod m).val)) ++
  [(Nat.pair 3 0, [(Nat.pair 2 (Nat.pair 2 0), (1 : ZMod m).val)], (r : ZMod m).val)] ++
  (auxList X).flatMap (fun d => C.1.map fun v => (Nat.pair 4 (Nat.pair d v),
    [(Nat.pair 3 (Nat.pair d v), (p : ZMod m).val)], (0 : ZMod m).val)) ++
  (auxList X).map (fun d => (Nat.pair 5 d, [(Nat.pair 2 d, (p : ZMod m).val)],
    (0 : ZMod m).val)) ++
  (auxList X).flatMap (fun d => C.1.map fun v => (Nat.pair 6 (Nat.pair d v),
    [(Nat.pair 3 (Nat.pair d v), (1 : ZMod m).val), (Nat.pair 2 d, (1 : ZMod m).val),
      (Nat.pair 4 (Nat.pair d v), (-1 : ZMod m).val)], (0 : ZMod m).val)) ++
  (auxList X).flatMap (fun d => C.2.map fun x => (Nat.pair 7 (Nat.pair d x.1),
    copyRowRaw m d x, (0 : ZMod m).val))

def liftCode {r : ℕ} (X : Instance r) (C : SystemCode) : SystemCode :=
  (liftVars X C, normRowsCode m (liftRows m p X C))

end Lists

section Membership

variable {r : ℕ} {X : Instance r}

theorem mem_occList {ik : ℕ × ℕ} : ik ∈ occList X ↔ ik.1 < X.length ∧ ik.2 < 3 := by
  obtain ⟨i, k⟩ := ik
  simp [occList]

theorem mem_varList {x : ℕ} : x ∈ varList X ↔ x ∈ X.vars := (mem_vars_iff X).symm

theorem mem_auxList {d : ℕ} :
    d ∈ auxList X ↔ ∃ d' : Aux X.toLin, auxCode d' = d := by
  simp only [auxList, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false, mem_occList, mem_varList]
  constructor
  · rintro ((⟨⟨i, k⟩, ⟨hi, hk⟩, rfl⟩ | ⟨x, hx, rfl⟩) | rfl)
    · exact ⟨.occ ⟨i, by rwa [length_toLin_cons]⟩ ⟨k, hk⟩, rfl⟩
    · exact ⟨.var ⟨x, hx⟩, rfl⟩
    · exact ⟨.root, rfl⟩
  · rintro ⟨⟨i, k⟩ | v | _, rfl⟩
    · exact Or.inl (Or.inl ⟨(i.val, k.val), ⟨by simpa [length_toLin_cons] using i.2, k.2⟩, rfl⟩)
    · exact Or.inl (Or.inr ⟨v.1, v.2, rfl⟩)
    · exact Or.inr rfl

variable {p : ℕ} {S : LinSys p} {C : SystemCode} (hC : C.Represents S)

theorem mem_liftVars {z : ℕ} :
    z ∈ liftVars X C ↔ ∃ v : LiftVar X.toLin S, liftVarCode hC.ev v = z := by
  simp only [liftVars, List.mem_append, List.mem_map, List.mem_flatMap, mem_occList,
    mem_varList]
  constructor
  · rintro ((((⟨x, hx, rfl⟩ | ⟨⟨i, k⟩, ⟨hi, hk⟩, rfl⟩) | ⟨d, hd, rfl⟩) | ⟨d, hd, v, hv, rfl⟩) |
      ⟨d, hd, v, hv, rfl⟩)
    · exact ⟨.var ⟨x, hx⟩, rfl⟩
    · exact ⟨.occ ⟨i, by rwa [length_toLin_cons]⟩ ⟨k, hk⟩, rfl⟩
    · obtain ⟨d, rfl⟩ := mem_auxList.mp hd
      exact ⟨.aux d, rfl⟩
    · obtain ⟨d, rfl⟩ := mem_auxList.mp hd
      obtain ⟨v, rfl⟩ := (hC.mem_vars v).mp hv
      exact ⟨.copy d v, rfl⟩
    · obtain ⟨d, rfl⟩ := mem_auxList.mp hd
      obtain ⟨v, rfl⟩ := (hC.mem_vars v).mp hv
      exact ⟨.link d v, rfl⟩
  · rintro ⟨v | ⟨i, k⟩ | d | ⟨d, v⟩ | ⟨d, v⟩, rfl⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨v.1, v.2, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨(i.val, k.val),
        ⟨by simpa [length_toLin_cons] using i.2, k.2⟩, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨_, mem_auxList.mpr ⟨d, rfl⟩, rfl⟩))
    · exact Or.inl (Or.inr ⟨_, mem_auxList.mpr ⟨d, rfl⟩, _, (hC.mem_vars _).mpr ⟨v, rfl⟩,
        rfl⟩)
    · exact Or.inr ⟨_, mem_auxList.mpr ⟨d, rfl⟩, _, (hC.mem_vars _).mpr ⟨v, rfl⟩, rfl⟩

variable (m : ℕ)

def liftRowData (ρ : LiftRow X.toLin S) : ℕ × List (ℕ × ℕ) × ℕ :=
  (liftRowCode hC.ev hC.er ρ, (liftRow m ρ).map fun y => (liftVarCode hC.ev y.1, y.2.val),
    (liftRhs m ρ).val)

theorem getD_eq (i : Fin X.toLin.cons.length) :
    X.getD i (.zero 0) = X[i.val]'(by simpa [length_toLin_cons] using i.2) :=
  List.getD_eq_getElem _ _ _

theorem liftRowData_cons [NeZero r] (i : Fin X.toLin.cons.length) : liftRowData hC m (.cons i) =
    (Nat.pair 0 i, (List.range (X.getD i (.zero 0)).vars.length).map fun k =>
      (Nat.pair 1 (Nat.pair i k), (1 : ZMod m).val), consRhsRaw (X.getD i (.zero 0)) % m) := by
  have e := toLin_cons_getElem X i i.2
  simp only [liftRowData, liftRowCode, liftRow, liftRhs, Fin.getElem_fin, e, getD_eq,
    Prod.mk.injEq, true_and]
  refine ⟨?_, rhs_toLinCons X _ _⟩
  rw [← consPositions_toLinCons X _ (List.getElem_mem _), List.map_map, List.map_map]
  rfl

theorem liftRowData_occ (i : Fin X.toLin.cons.length) (k : Fin 3) :
    liftRowData hC m (.occ i k) = (Nat.pair 1 (Nat.pair i k),
      [(Nat.pair 1 (Nat.pair i k), (1 : ZMod m).val),
        (Nat.pair 0 (consVarRaw (X.getD i (.zero 0)) k), (-1 : ZMod m).val),
        (Nat.pair 2 (Nat.pair 0 (Nat.pair i k)), (-1 : ZMod m).val)], (0 : ZMod m).val) := by
  have e : ((consVar (X.toLin.cons[i.val]'i.2) k).1 : ℕ) = consVarRaw (X.getD i (.zero 0)) k := by
    rw [getD_eq]
    exact consVar_getElem X i.val i.2 k
  simp only [liftRowData, liftRowCode, liftRow, liftRhs, Fin.getElem_fin, e, List.map_cons,
    List.map_nil, liftVarCode, auxCode]

theorem liftRowData_copyRow [NeZero m] (d : Aux X.toLin) (ρ : S.R) :
    liftRowData hC m (.copyRow d ρ) =
    (Nat.pair 7 (Nat.pair (auxCode d) (hC.er ρ)), copyRowRaw m (auxCode d)
      (hC.er ρ, (S.row ρ).map (fun y => (hC.ev y.1, y.2.val)), (S.rhs ρ).val),
      (0 : ZMod m).val) := by
  simp only [liftRowData, liftRowCode, liftRow, liftRhs, copyRowRaw, List.map_append,
    List.map_map, Prod.mk.injEq, true_and, and_true]
  congr 1
  · apply List.map_congr_left
    intro y _
    simp only [Function.comp_apply, liftVarCode, ZMod.val_natCast]
  · by_cases h : S.rhs ρ = 0
    · simp only [h, ZMod.val_zero, ↓reduceIte, List.map_nil]
    · have h' : (S.rhs ρ).val ≠ 0 := fun h'' => h ((ZMod.val_eq_zero _).mp h'')
      simp only [h, h', ↓reduceIte, List.map_cons, List.map_nil, liftVarCode, ZMod.neg_val',
        ZMod.val_natCast]

theorem mem_liftRows [NeZero m] [NeZero r] {z : ℕ × List (ℕ × ℕ) × ℕ} :
    z ∈ liftRows m p X C ↔ ∃ ρ : LiftRow X.toLin S, liftRowData hC m ρ = z := by
  simp only [liftRows, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
    mem_occList, mem_varList, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (((((((⟨i, hi, rfl⟩ | ⟨⟨i, k⟩, ⟨hi, hk⟩, rfl⟩) | ⟨x, hx, rfl⟩) | rfl) |
      ⟨d, hd, v, hv, rfl⟩) | ⟨d, hd, rfl⟩) | ⟨d, hd, v, hv, rfl⟩) | ⟨d, hd, x, hx, rfl⟩)
    · exact ⟨.cons ⟨i, by rwa [length_toLin_cons]⟩, liftRowData_cons hC m _⟩
    · exact ⟨.occ ⟨i, by rwa [length_toLin_cons]⟩ ⟨k, hk⟩, liftRowData_occ hC m _ _⟩
    · exact ⟨.var ⟨x, hx⟩, rfl⟩
    · exact ⟨.root, rfl⟩
    · obtain ⟨d, rfl⟩ := mem_auxList.mp hd
      obtain ⟨v, rfl⟩ := (hC.mem_vars v).mp hv
      exact ⟨.copyPow d v, rfl⟩
    · obtain ⟨d, rfl⟩ := mem_auxList.mp hd
      exact ⟨.auxPow d, rfl⟩
    · obtain ⟨d, rfl⟩ := mem_auxList.mp hd
      obtain ⟨v, rfl⟩ := (hC.mem_vars v).mp hv
      exact ⟨.link d v, rfl⟩
    · obtain ⟨d, rfl⟩ := mem_auxList.mp hd
      obtain ⟨ρ, rfl⟩ := (hC.mem_rows x).mp hx
      exact ⟨.copyRow d ρ, liftRowData_copyRow hC m d ρ⟩
  · rintro ⟨ρ, rfl⟩
    rcases ρ with i | ⟨i, k⟩ | v | _ | ⟨d, v⟩ | d | ⟨d, v⟩ | ⟨d, ρ⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨i.val,
        by simpa [length_toLin_cons] using i.2, (liftRowData_cons hC m i).symm⟩))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨(i.val, k.val),
        ⟨by simpa [length_toLin_cons] using i.2, k.2⟩, (liftRowData_occ hC m i k).symm⟩))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨v.1, v.2, rfl⟩)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨_, mem_auxList.mpr ⟨d, rfl⟩, _,
        (hC.mem_vars _).mpr ⟨v, rfl⟩, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨_, mem_auxList.mpr ⟨d, rfl⟩, rfl⟩))
    · exact Or.inl (Or.inr ⟨_, mem_auxList.mpr ⟨d, rfl⟩, _, (hC.mem_vars _).mpr ⟨v, rfl⟩,
        rfl⟩)
    · exact Or.inr ⟨_, mem_auxList.mpr ⟨d, rfl⟩, _, (hC.mem_rows _).mpr ⟨ρ, rfl⟩,
        (liftRowData_copyRow hC m d ρ).symm⟩

def representsLift [NeZero m] [NeZero r] : (liftCode m p X C).Represents (liftSystem m X.toLin S) :=
  representsOfRaw (LiftVar X.toLin S) (LiftRow X.toLin S) (liftRow m) (liftRhs m)
    (liftVarCode hC.ev) (liftVarCode_injective hC.ev_injective) (liftRowCode hC.ev hC.er)
    (liftRowCode_injective hC.ev_injective hC.er_injective) _ (fun _ => mem_liftVars hC) _
    (fun _ => mem_liftRows hC m)

end Membership

section Primrec

variable {r : ℕ}

theorem primrec_constraint_vars : Primrec (Constraint.vars : Constraint r → List ℕ) := by
  refine (Primrec.sumCasesOn (Primrec.of_equiv (e := Constraint.equivSum r))
    (g := fun (_ : Constraint r) (x : ℕ) => [x])
    (h := fun (_ : Constraint r) (t : ℕ × ℕ × ℕ × Fin r) => [t.1, t.2.1, t.2.2.1])
    (Primrec.list_cons.comp Primrec.snd (Primrec.const []))
    (primrec_list3 (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp (Primrec.snd.comp
      Primrec.snd)) (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
        Primrec.snd))))).of_eq ?_
  rintro (x | ⟨x, y, z, b⟩) <;> rfl

theorem primrec_consRhsRaw : Primrec (consRhsRaw : Constraint r → ℕ) := by
  refine (Primrec.sumCasesOn (Primrec.of_equiv (e := Constraint.equivSum r))
    (g := fun (_ : Constraint r) (_ : ℕ) => 0)
    (h := fun (_ : Constraint r) (t : ℕ × ℕ × ℕ × Fin r) => t.2.2.2.val) (Primrec.const 0)
    (Primrec.fin_val.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      Primrec.snd))))).of_eq ?_
  rintro (x | ⟨x, y, z, b⟩) <;> rfl

theorem primrec_consVarRaw : Primrec₂ (consVarRaw : Constraint r → ℕ → ℕ) := by
  have hv := primrec_constraint_vars.comp (Primrec.fst (α := Constraint r) (β := ℕ))
  refine (Primrec.option_getD.comp (Primrec.list_getElem?.comp hv Primrec.snd)
    (Primrec.list_headI.comp hv)).of_eq ?_
  rintro ⟨c, k⟩
  simp [consVarRaw, List.getD_eq_getElem?_getD]

theorem primrec_varList : Primrec (varList : Instance r → List ℕ) :=
  Primrec.list_flatMap Primrec.id (primrec_constraint_vars.comp Primrec.snd)

theorem primrec_occList : Primrec (occList : Instance r → List (ℕ × ℕ)) :=
  Primrec.list_flatMap (Primrec.list_range.comp Primrec.list_length)
    (Primrec.list_map (Primrec.const (List.range 3))
      (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))

theorem primrec_auxList : Primrec (auxList : Instance r → List ℕ) :=
  Primrec.list_append.comp (Primrec.list_append.comp
    (Primrec.list_map primrec_occList (primrec_pair (Primrec.const 0) (primrec_pair
      (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))))
    (Primrec.list_map primrec_varList (primrec_pair (Primrec.const 1) Primrec.snd)))
    (Primrec.const _)

theorem primrec_liftVars : Primrec₂ (liftVars : Instance r → SystemCode → List ℕ) := by
  have hX : Primrec fun q : Instance r × SystemCode => q.1 := Primrec.fst
  have hC : Primrec fun q : Instance r × SystemCode => q.2 := Primrec.snd
  have hcp : ∀ t : ℕ, Primrec fun q : Instance r × SystemCode =>
      (auxList q.1).flatMap fun d => q.2.1.map fun v => Nat.pair t (Nat.pair d v) := fun t =>
    Primrec.list_flatMap (primrec_auxList.comp hX) (Primrec.list_map
      (Primrec.fst.comp (hC.comp Primrec.fst)) (primrec_pair (Primrec.const t)
        (primrec_pair (Primrec.snd.comp Primrec.fst) Primrec.snd)))
  exact Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp
    (Primrec.list_append.comp (Primrec.list_map (primrec_varList.comp hX)
      (primrec_pair (Primrec.const 0) Primrec.snd))
    (Primrec.list_map (primrec_occList.comp hX) (primrec_pair (Primrec.const 1)
      (primrec_pair (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))))
    (Primrec.list_map (primrec_auxList.comp hX) (primrec_pair (Primrec.const 2)
      Primrec.snd))) (hcp 3)) (hcp 4)

variable (m p : ℕ)

theorem primrec_copyRowRaw : Primrec₂ (copyRowRaw m) := by
  have hd : Primrec fun q : ℕ × ℕ × List (ℕ × ℕ) × ℕ => q.1 := Primrec.fst
  have hx : Primrec fun q : ℕ × ℕ × List (ℕ × ℕ) × ℕ => q.2 := Primrec.snd
  have hrhs := Primrec.snd.comp (Primrec.snd.comp hx)
  exact Primrec.list_append.comp (Primrec.list_map (Primrec.fst.comp (Primrec.snd.comp hx))
    (Primrec.pair (primrec_pair (Primrec.const 3) (primrec_pair (hd.comp Primrec.fst)
      (Primrec.fst.comp Primrec.snd))) (Primrec.nat_mod.comp (Primrec.snd.comp Primrec.snd)
        (Primrec.const m))))
    (Primrec.ite (Primrec.eq.comp hrhs (Primrec.const 0)) (Primrec.const [])
      (Primrec.list_cons.comp (Primrec.pair (primrec_pair (Primrec.const 2) hd)
        (Primrec.nat_mod.comp (Primrec.nat_sub.comp (Primrec.const m)
          (Primrec.nat_mod.comp hrhs (Primrec.const m))) (Primrec.const m)))
        (Primrec.const [])))

theorem primrec_liftRows :
    Primrec₂ (liftRows m p : Instance r → SystemCode → List (ℕ × List (ℕ × ℕ) × ℕ)) := by
  have hX : Primrec fun q : Instance r × SystemCode => q.1 := Primrec.fst
  have hC : Primrec fun q : Instance r × SystemCode => q.2 := Primrec.snd
  have hdl := primrec_auxList.comp hX
  have hget : ∀ {β : Type} [Primcodable β] {f : β → Instance r} {g : β → ℕ}, Primrec f →
      Primrec g → Primrec fun b => (f b).getD (g b) (.zero 0) := fun hf hg =>
    (Primrec.list_getD _).comp hf hg
  have g1 : Primrec fun q : Instance r × SystemCode => (List.range q.1.length).map (fun i =>
      (Nat.pair 0 i, (List.range (q.1.getD i (.zero 0)).vars.length).map fun k =>
        (Nat.pair 1 (Nat.pair i k), (1 : ZMod m).val),
        consRhsRaw (q.1.getD i (.zero 0)) % m)) := by
    have hc := hget (hX.comp Primrec.fst) Primrec.snd
    exact Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp hX))
      (Primrec.pair (primrec_pair (Primrec.const 0) Primrec.snd) (Primrec.pair
        (Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp
          (primrec_constraint_vars.comp hc))) (Primrec.pair (primrec_pair (Primrec.const 1)
            (primrec_pair (Primrec.snd.comp Primrec.fst) Primrec.snd)) (Primrec.const _)))
        (Primrec.nat_mod.comp (primrec_consRhsRaw.comp hc) (Primrec.const m))))
  have g2 : Primrec fun q : Instance r × SystemCode => (occList q.1).map (fun ik =>
      (Nat.pair 1 (Nat.pair ik.1 ik.2), [(Nat.pair 1 (Nat.pair ik.1 ik.2), (1 : ZMod m).val),
        (Nat.pair 0 (consVarRaw (q.1.getD ik.1 (.zero 0)) ik.2), (-1 : ZMod m).val),
        (Nat.pair 2 (Nat.pair 0 (Nat.pair ik.1 ik.2)), (-1 : ZMod m).val)],
        (0 : ZMod m).val)) := by
    have hi : Primrec fun q : (Instance r × SystemCode) × (ℕ × ℕ) => q.2.1 :=
      Primrec.fst.comp Primrec.snd
    have hk : Primrec fun q : (Instance r × SystemCode) × (ℕ × ℕ) => q.2.2 :=
      Primrec.snd.comp Primrec.snd
    have hik := primrec_pair hi hk
    exact Primrec.list_map (primrec_occList.comp hX) (Primrec.pair (primrec_pair
      (Primrec.const 1) hik) (Primrec.pair (primrec_list3 (Primrec.pair (primrec_pair
        (Primrec.const 1) hik) (Primrec.const _)) (Primrec.pair (primrec_pair (Primrec.const 0)
          (primrec_consVarRaw.comp (hget (hX.comp Primrec.fst) hi) hk)) (Primrec.const _))
        (Primrec.pair (primrec_pair (Primrec.const 2) (primrec_pair (Primrec.const 0) hik))
          (Primrec.const _))) (Primrec.const _)))
  have g3 : Primrec fun q : Instance r × SystemCode => (varList q.1).map (fun v =>
      (Nat.pair 2 v, [(Nat.pair 0 v, (r : ZMod m).val),
        (Nat.pair 2 (Nat.pair 1 v), (-1 : ZMod m).val)], (0 : ZMod m).val)) :=
    Primrec.list_map (primrec_varList.comp hX) (Primrec.pair (primrec_pair (Primrec.const 2)
      Primrec.snd) (Primrec.pair (primrec_list2 (Primrec.pair (primrec_pair (Primrec.const 0)
        Primrec.snd) (Primrec.const _)) (Primrec.pair (primrec_pair (Primrec.const 2)
          (primrec_pair (Primrec.const 1) Primrec.snd)) (Primrec.const _))) (Primrec.const _)))
  have g5 : Primrec fun q : Instance r × SystemCode => (auxList q.1).flatMap (fun d =>
      q.2.1.map fun v => (Nat.pair 4 (Nat.pair d v),
        [(Nat.pair 3 (Nat.pair d v), (p : ZMod m).val)], (0 : ZMod m).val)) := by
    have hdv := primrec_pair (Primrec.snd.comp Primrec.fst)
      (Primrec.snd (α := (Instance r × SystemCode) × ℕ) (β := ℕ))
    exact Primrec.list_flatMap hdl (Primrec.list_map (Primrec.fst.comp (hC.comp Primrec.fst))
      (Primrec.pair (primrec_pair (Primrec.const 4) hdv) (Primrec.pair
        (Primrec.list_cons.comp (Primrec.pair (primrec_pair (Primrec.const 3) hdv)
          (Primrec.const _)) (Primrec.const [])) (Primrec.const _))))
  have g6 : Primrec fun q : Instance r × SystemCode => (auxList q.1).map (fun d =>
      (Nat.pair 5 d, [(Nat.pair 2 d, (p : ZMod m).val)], (0 : ZMod m).val)) :=
    Primrec.list_map hdl (Primrec.pair (primrec_pair (Primrec.const 5) Primrec.snd)
      (Primrec.pair (Primrec.list_cons.comp (Primrec.pair (primrec_pair (Primrec.const 2)
        Primrec.snd) (Primrec.const _)) (Primrec.const [])) (Primrec.const _)))
  have g7 : Primrec fun q : Instance r × SystemCode => (auxList q.1).flatMap (fun d =>
      q.2.1.map fun v => (Nat.pair 6 (Nat.pair d v),
        [(Nat.pair 3 (Nat.pair d v), (1 : ZMod m).val), (Nat.pair 2 d, (1 : ZMod m).val),
          (Nat.pair 4 (Nat.pair d v), (-1 : ZMod m).val)], (0 : ZMod m).val)) := by
    have hd : Primrec fun q : ((Instance r × SystemCode) × ℕ) × ℕ => q.1.2 :=
      Primrec.snd.comp Primrec.fst
    have hdv := primrec_pair hd Primrec.snd
    exact Primrec.list_flatMap hdl (Primrec.list_map (Primrec.fst.comp (hC.comp Primrec.fst))
      (Primrec.pair (primrec_pair (Primrec.const 6) hdv) (Primrec.pair (primrec_list3
        (Primrec.pair (primrec_pair (Primrec.const 3) hdv) (Primrec.const _))
        (Primrec.pair (primrec_pair (Primrec.const 2) hd) (Primrec.const _))
        (Primrec.pair (primrec_pair (Primrec.const 4) hdv) (Primrec.const _)))
        (Primrec.const _))))
  have g8 : Primrec fun q : Instance r × SystemCode => (auxList q.1).flatMap (fun d =>
      q.2.2.map fun x => (Nat.pair 7 (Nat.pair d x.1), copyRowRaw m d x, (0 : ZMod m).val)) := by
    have hd : Primrec fun q : ((Instance r × SystemCode) × ℕ) × (ℕ × List (ℕ × ℕ) × ℕ) =>
        q.1.2 := Primrec.snd.comp Primrec.fst
    exact Primrec.list_flatMap hdl (Primrec.list_map (Primrec.snd.comp (hC.comp Primrec.fst))
      (Primrec.pair (primrec_pair (Primrec.const 7) (primrec_pair hd
        (Primrec.fst.comp Primrec.snd))) (Primrec.pair ((primrec_copyRowRaw m).comp hd
          Primrec.snd) (Primrec.const _))))
  exact Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp
    (Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp
      (Primrec.list_append.comp g1 g2) g3) (Primrec.const _)) g5) g6) g7) g8

theorem primrec_liftCode :
    Primrec₂ (liftCode m p : Instance r → SystemCode → SystemCode) :=
  Primrec.pair primrec_liftVars ((primrec_normRowsCode m).comp (primrec_liftRows m p))

end Primrec

end B0151
