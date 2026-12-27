module

public import B0151.Reduction.InstanceRename
public import B0040.Statements.Lin

@[expose] public section

namespace B0151

open B0040

abbrev SystemCode := List ℕ × List (ℕ × List (ℕ × ℕ) × ℕ)

def expandCode (row : List (ℕ × ℕ)) : List ℕ :=
  row.flatMap fun x => List.replicate x.2 x.1

def sigCode (ri len i : ℕ) : ℕ :=
  if 0 < i ∧ i ≤ len then Nat.pair 3 (Nat.pair ri (i - 1)) else Nat.pair 1 0

def sigCode' (q v i : ℕ) : ℕ :=
  if 0 < i ∧ i ≤ q then Nat.pair 5 (Nat.pair v (i - 1)) else Nat.pair 1 0

section Code

variable (m : ℕ) [NeZero m] (q : ℕ)

def zeroRhs : Fin m := ⟨0, NeZero.pos m⟩

def pairConsCode (ri : ℕ) (row : List (ℕ × ℕ)) : List (Constraint m) :=
  (List.range row.length).flatMap fun i => (List.range row.length).filterMap fun i' =>
    if i = i' then none else some (.tri (Nat.pair 0 (row.getD i (0, 0)).1)
      (Nat.pair 0 (row.getD i' (0, 0)).1) (Nat.pair 2 (Nat.pair ri (Nat.pair i i'))) (zeroRhs m))

def chainConsCode (ri : ℕ) (row : List (ℕ × ℕ)) : List (Constraint m) :=
  (List.range (expandCode row).length).flatMap fun i =>
    [.tri (sigCode ri (expandCode row).length i) (Nat.pair 0 ((expandCode row).getD i 0))
      (Nat.pair 4 (Nat.pair ri i)) (zeroRhs m),
     .tri (Nat.pair 4 (Nat.pair ri i)) (Nat.pair 3 (Nat.pair ri i)) (Nat.pair 1 0) (zeroRhs m)]

def rowConsCode (ri : ℕ) (row : List (ℕ × ℕ)) (rhs : ℕ) : List (Constraint m) :=
  pairConsCode m ri row ++ chainConsCode m ri row ++
    [.tri (sigCode ri (expandCode row).length (expandCode row).length) (Nat.pair 1 0)
      (Nat.pair 1 0) ⟨m / q * rhs % m, Nat.mod_lt _ (NeZero.pos m)⟩]

def varConsCode (v : ℕ) : List (Constraint m) :=
  ((List.range q).flatMap fun i =>
    [.tri (sigCode' q v i) (Nat.pair 0 v) (Nat.pair 6 (Nat.pair v i)) (zeroRhs m),
     .tri (Nat.pair 6 (Nat.pair v i)) (Nat.pair 5 (Nat.pair v i)) (Nat.pair 1 0) (zeroRhs m)]) ++
  [.tri (sigCode' q v q) (Nat.pair 1 0) (Nat.pair 1 0) (zeroRhs m)]

def linCode (C : SystemCode) : Instance m :=
  .zero (Nat.pair 1 0) :: (C.2.flatMap (fun x => rowConsCode m q x.1 x.2.1 x.2.2) ++
    C.1.flatMap (varConsCode m q))

end Code

structure SystemCode.Represents {q : ℕ} (C : SystemCode) (S : LinSys q) where
  ev : S.V → ℕ
  ev_injective : Function.Injective ev
  mem_vars : ∀ x, x ∈ C.1 ↔ ∃ v, ev v = x
  er : S.R → ℕ
  er_injective : Function.Injective er
  mem_rows : ∀ x, x ∈ C.2 ↔
    ∃ r, (er r, (S.row r).map (fun y => (ev y.1, y.2.val)), (S.rhs r).val) = x

namespace LinSys

variable {q : ℕ} (S : LinSys q)

def lvarCode (ev : S.V → ℕ) (er : S.R → ℕ) : LVar S → ℕ
  | .base v => Nat.pair 0 (ev v)
  | .o => Nat.pair 1 0
  | .pr x => Nat.pair 2 (Nat.pair (er x.1) (Nat.pair x.2.1.1 x.2.1.2))
  | .sm x => Nat.pair 3 (Nat.pair (er x.1) x.2)
  | .ng x => Nat.pair 4 (Nat.pair (er x.1) x.2)
  | .sm' v i => Nat.pair 5 (Nat.pair (ev v) i)
  | .ng' v i => Nat.pair 6 (Nat.pair (ev v) i)

variable {S}

theorem lvarCode_injective {ev : S.V → ℕ} {er : S.R → ℕ} (hev : Function.Injective ev)
    (her : Function.Injective er) : Function.Injective (lvarCode S ev er) := by
  intro a b h
  rcases a with v | _ | ⟨r, ⟨⟨i, j⟩, hij⟩⟩ | ⟨r, i⟩ | ⟨r, i⟩ | ⟨v, i⟩ | ⟨v, i⟩ <;>
  rcases b with v' | _ | ⟨r', ⟨⟨i', j'⟩, hij'⟩⟩ | ⟨r', i'⟩ | ⟨r', i'⟩ | ⟨v', i'⟩ | ⟨v', i'⟩ <;>
  simp [lvarCode, Nat.pair_eq_pair, hev.eq_iff, her.eq_iff] at h ⊢
  all_goals first
    | exact h
    | exact ⟨h.1, Fin.ext h.2⟩
    | (obtain ⟨rfl, h1, h2⟩ := h
       exact ⟨rfl, heq_of_eq (Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2)))⟩)
    | (obtain ⟨rfl, h1⟩ := h
       exact ⟨rfl, heq_of_eq (Fin.ext h1)⟩)

@[simp] theorem lvarCode_base (ev : S.V → ℕ) (er : S.R → ℕ) (v : S.V) :
    lvarCode S ev er (.base v) = Nat.pair 0 (ev v) := rfl

@[simp] theorem lvarCode_o (ev : S.V → ℕ) (er : S.R → ℕ) : lvarCode S ev er .o = Nat.pair 1 0 := rfl

@[simp] theorem lvarCode_sm (ev : S.V → ℕ) (er : S.R → ℕ) (x : Σ r : S.R, Fin (S.expand r).length) :
    lvarCode S ev er (.sm x) = Nat.pair 3 (Nat.pair (er x.1) x.2) := rfl

@[simp] theorem lvarCode_ng (ev : S.V → ℕ) (er : S.R → ℕ) (x : Σ r : S.R, Fin (S.expand r).length) :
    lvarCode S ev er (.ng x) = Nat.pair 4 (Nat.pair (er x.1) x.2) := rfl

@[simp] theorem lvarCode_sm' (ev : S.V → ℕ) (er : S.R → ℕ) (v : S.V) (i : Fin q) :
    lvarCode S ev er (.sm' v i) = Nat.pair 5 (Nat.pair (ev v) i) := rfl

@[simp] theorem lvarCode_ng' (ev : S.V → ℕ) (er : S.R → ℕ) (v : S.V) (i : Fin q) :
    lvarCode S ev er (.ng' v i) = Nat.pair 6 (Nat.pair (ev v) i) := rfl

theorem lvarCode_sig (ev : S.V → ℕ) (er : S.R → ℕ) (r : S.R) (i : ℕ) :
    lvarCode S ev er (S.sig r i) = sigCode (er r) (S.expand r).length i := by
  unfold LinSys.sig sigCode
  split_ifs <;> rfl

theorem lvarCode_sig' (ev : S.V → ℕ) (er : S.R → ℕ) (v : S.V) (i : ℕ) :
    lvarCode S ev er (S.sig' v i) = sigCode' q (ev v) i := by
  unfold LinSys.sig' sigCode'
  split_ifs <;> rfl

theorem toConstraint_tri {m : ℕ} [NeZero m] (x y z : ℕ) :
    (LinCons.tri x y z (0 : ZMod m)).toConstraint = .tri x y z (zeroRhs m) := by
  show Constraint.tri x y z ⟨(0 : ZMod m).val, _⟩ = _
  congr 1
  exact Fin.ext (ZMod.val_zero)

variable {m : ℕ} [NeZero m] {C : SystemCode} (hC : C.Represents S)

def codeOf : LVar S → ℕ := lvarCode S hC.ev hC.er

def rowCode (r : S.R) : List (ℕ × ℕ) := (S.row r).map fun x => (hC.ev x.1, x.2.val)

theorem getD_rowCode (r : S.R) {i : ℕ} (hi : i < (S.row r).length) :
    (rowCode hC r).getD i (0, 0) = (hC.ev (S.row r)[i].1, (S.row r)[i].2.val) := by
  simp [rowCode, List.getD_eq_getElem?_getD, hi]

theorem expandCode_rowCode (r : S.R) : expandCode (rowCode hC r) = (S.expand r).map hC.ev := by
  simp [expandCode, rowCode, LinSys.expand, List.map_flatMap, List.flatMap_map]

theorem getD_expandCode (r : S.R) {i : ℕ} (hi : i < (S.expand r).length) :
    (expandCode (rowCode hC r)).getD i 0 = hC.ev (S.expand r)[i] := by
  simp [expandCode_rowCode, List.getD_eq_getElem?_getD, hi]

theorem length_rowCode (r : S.R) : (rowCode hC r).length = (S.row r).length := by
  simp [rowCode]

theorem length_expandCode (r : S.R) :
    (expandCode (rowCode hC r)).length = (S.expand r).length := by
  simp [expandCode_rowCode]

theorem mem_pairCons (r : S.R) (c : Constraint m) :
    c ∈ ((Finset.univ : Finset {ii : Fin (S.row r).length × Fin (S.row r).length //
      ii.1 ≠ ii.2}).toList.map fun ii =>
        LinCons.tri (LVar.base (S.row r)[ii.1.1].1) (LVar.base (S.row r)[ii.1.2].1)
          (LVar.pr ⟨r, ii⟩) (0 : ZMod m)).map (fun d => (d.map (codeOf hC)).toConstraint) ↔
      c ∈ pairConsCode m (hC.er r) (rowCode hC r) := by
  simp only [List.map_map, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and,
    pairConsCode, List.mem_flatMap, List.mem_range, List.mem_filterMap, length_rowCode]
  constructor
  · rintro ⟨⟨⟨i, i'⟩, hii⟩, rfl⟩
    refine ⟨i, i.2, i', i'.2, ?_⟩
    have hne : (i : ℕ) ≠ i' := fun h => hii (Fin.ext h)
    rw [ite_eq_right hne, getD_rowCode hC r i.2, getD_rowCode hC r i'.2]
    exact congrArg some (toConstraint_tri _ _ _).symm
  · rintro ⟨i, hi, i', hi', h⟩
    by_cases hne : i = i'
    · rw [ite_eq_left hne] at h
      exact absurd h (by simp)
    rw [ite_eq_right hne, getD_rowCode hC r hi, getD_rowCode hC r hi', Option.some_inj] at h
    refine ⟨⟨(⟨i, hi⟩, ⟨i', hi'⟩), fun e => hne (congrArg Fin.val e)⟩, ?_⟩
    rw [← h]
    exact toConstraint_tri _ _ _

theorem mem_chainCons (r : S.R) (c : Constraint m) :
    c ∈ ((List.finRange (S.expand r).length).flatMap fun i : Fin (S.expand r).length =>
      [LinCons.tri (S.sig r i.val) (LVar.base (S.expand r)[i]) (LVar.ng ⟨r, i⟩) (0 : ZMod m),
        LinCons.tri (LVar.ng ⟨r, i⟩) (LVar.sm ⟨r, i⟩) LVar.o 0]).map
          (fun d => (d.map (codeOf hC)).toConstraint) ↔
      c ∈ chainConsCode m (hC.er r) (rowCode hC r) := by
  simp only [List.map_flatMap, List.map_cons, List.map_nil, chainConsCode, List.mem_flatMap,
    List.mem_finRange, true_and, List.mem_range, length_expandCode]
  constructor
  · rintro ⟨i, hc⟩
    refine ⟨i, i.2, ?_⟩
    rw [getD_expandCode hC r i.2]
    simpa [toConstraint_tri, LinCons.map, codeOf, lvarCode_sig]
      using hc
  · rintro ⟨i, hi, hc⟩
    refine ⟨⟨i, hi⟩, ?_⟩
    rw [getD_expandCode hC r hi] at hc
    simpa [toConstraint_tri, LinCons.map, codeOf, lvarCode_sig]
      using hc

theorem mem_rowCons (r : S.R) (c : Constraint m) :
    c ∈ (S.rowCons m r).map (fun d => (d.map (codeOf hC)).toConstraint) ↔
      c ∈ rowConsCode m q (hC.er r) (rowCode hC r) (S.rhs r).val := by
  simp only [LinSys.rowCons, rowConsCode, List.map_append, List.mem_append]
  refine or_congr (or_congr (mem_pairCons hC r c) (mem_chainCons hC r c)) ?_
  rw [length_expandCode]
  have e : (LinCons.map (codeOf hC) (LinCons.tri (S.sig r (S.expand r).length) LVar.o LVar.o
      ((m / q * (S.rhs r).val : ℕ) : ZMod m))).toConstraint =
      Constraint.tri (sigCode (hC.er r) (S.expand r).length (S.expand r).length) (Nat.pair 1 0)
        (Nat.pair 1 0) ⟨m / q * (S.rhs r).val % m, Nat.mod_lt _ (NeZero.pos m)⟩ := by
    show Constraint.tri (codeOf hC (S.sig r (S.expand r).length)) (Nat.pair 1 0) (Nat.pair 1 0)
      ⟨((m / q * (S.rhs r).val : ℕ) : ZMod m).val, ZMod.val_lt _⟩ = _
    rw [codeOf, lvarCode_sig]
    congr 1
    exact Fin.ext (ZMod.val_natCast _ _)
  simp only [List.map_cons, List.map_nil, List.mem_singleton, e]

theorem mem_varCons (v : S.V) (c : Constraint m) :
    c ∈ (S.varCons m v).map (fun d => (d.map (codeOf hC)).toConstraint) ↔
      c ∈ varConsCode m q (hC.ev v) := by
  simp only [LinSys.varCons, varConsCode, List.map_append, List.mem_append, List.map_flatMap,
    List.map_cons, List.map_nil, List.mem_flatMap, List.mem_finRange, true_and, List.mem_range,
    List.mem_singleton]
  refine or_congr ⟨fun ⟨i, hc⟩ => ⟨i, i.2, ?_⟩, fun ⟨i, hi, hc⟩ => ⟨⟨i, hi⟩, ?_⟩⟩ ?_
  · simpa [toConstraint_tri, LinCons.map, codeOf, lvarCode_sig']
      using hc
  · simpa [toConstraint_tri, LinCons.map, codeOf, lvarCode_sig']
      using hc
  · simp [toConstraint_tri, LinCons.map, codeOf, lvarCode_sig']

theorem mem_linCode (c : Constraint m) :
    c ∈ (linOf m S).cons.map (fun d => (d.map (codeOf hC)).toConstraint) ↔
      c ∈ linCode m q C := by
  simp only [linOf, linCode, List.map_cons, List.mem_cons, List.map_append, List.mem_append,
    List.map_flatMap, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and]
  refine or_congr Iff.rfl (or_congr ⟨fun ⟨r, h⟩ => ⟨_, (hC.mem_rows _).mpr ⟨r, rfl⟩,
    (mem_rowCons hC r c).mp h⟩, fun ⟨x, hx, h⟩ => ?_⟩
    ⟨fun ⟨v, h⟩ => ⟨hC.ev v, (hC.mem_vars _).mpr ⟨v, rfl⟩, (mem_varCons hC v c).mp h⟩,
      fun ⟨x, hx, h⟩ => ?_⟩)
  · obtain ⟨r, rfl⟩ := (hC.mem_rows x).mp hx
    exact ⟨r, (mem_rowCons hC r c).mpr h⟩
  · obtain ⟨v, rfl⟩ := (hC.mem_vars x).mp hx
    exact ⟨v, (mem_varCons hC v c).mpr h⟩

theorem mem_vars_tri {x y z : LVar S} {c : ZMod m}
    (hd : LinCons.tri x y z c ∈ (linOf m S).cons) :
    codeOf hC x ∈ (linCode m q C).vars ∧ codeOf hC y ∈ (linCode m q C).vars ∧
      codeOf hC z ∈ (linCode m q C).vars := by
  have hF := (mem_linCode hC _).mp (List.mem_map.mpr ⟨_, hd, rfl⟩)
  refine ⟨Instance.mem_vars hF ?_, Instance.mem_vars hF ?_, Instance.mem_vars hF ?_⟩ <;>
    simp [LinCons.map, LinCons.toConstraint, Constraint.vars]

omit [NeZero m] in
theorem mem_rowCons_linOf {r : S.R} {d : LinCons (LVar S) m} (hd : d ∈ S.rowCons m r) :
    d ∈ (linOf m S).cons :=
  List.mem_cons_of_mem _ (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨r, Finset.mem_toList.mpr (Finset.mem_univ _), hd⟩))

omit [NeZero m] in
theorem mem_varCons_linOf {v : S.V} {d : LinCons (LVar S) m} (hd : d ∈ S.varCons m v) :
    d ∈ (linOf m S).cons :=
  List.mem_cons_of_mem _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨v, Finset.mem_toList.mpr (Finset.mem_univ _), hd⟩))

theorem codeOf_mem_vars (hq : 0 < q) (v : LVar S) : codeOf hC v ∈ (linCode m q C).vars := by
  rcases v with v | _ | ⟨r, ii⟩ | ⟨r, i⟩ | ⟨r, i⟩ | ⟨v, i⟩ | ⟨v, i⟩
  · exact (mem_vars_tri hC (mem_varCons_linOf (v := v) (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨⟨0, hq⟩, List.mem_finRange _, List.mem_cons_self⟩)))).2.1
  · exact Instance.mem_vars (List.mem_cons_self) (by simp [Constraint.vars, codeOf,
      LinSys.lvarCode])
  · exact (mem_vars_tri hC (mem_rowCons_linOf (r := r) (List.mem_append_left _
      (List.mem_append_left _ (List.mem_map.mpr ⟨ii, Finset.mem_toList.mpr
        (Finset.mem_univ _), rfl⟩))))).2.2
  · exact (mem_vars_tri hC (mem_rowCons_linOf (r := r) (List.mem_append_left _
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange _,
        List.mem_cons_of_mem _ List.mem_cons_self⟩))))).2.1
  · exact (mem_vars_tri hC (mem_rowCons_linOf (r := r) (List.mem_append_left _
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange _,
        List.mem_cons_self⟩))))).2.2
  · exact (mem_vars_tri hC (mem_varCons_linOf (v := v) (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨i, List.mem_finRange _,
        List.mem_cons_of_mem _ List.mem_cons_self⟩)))).2.1
  · exact (mem_vars_tri hC (mem_varCons_linOf (v := v) (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_cons_self⟩)))).2.2

include hC in
theorem hasOpSol_linOf_iff (hq : 0 < q) :
    ((linOf m S).HasOpSol ↔ (linCode m q C).toLin.HasOpSol) ∧
      ((linOf m S).HasFinOpSol ↔ (linCode m q C).toLin.HasFinOpSol) :=
  LinList.hasOpSol_iff_instance (linOf m S) (codeOf hC)
    (lvarCode_injective hC.ev_injective hC.er_injective) _
    (fun c hc => (mem_linCode hC _).mp (List.mem_map.mpr ⟨c, hc, rfl⟩))
    (fun c' hc' => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ((mem_linCode hC c').mpr hc')
      exact ⟨c, hc, rfl⟩)
    (codeOf_mem_vars hC hq)

include hC in
theorem exists_rename_linOf (hq : 0 < q) :
    ∃ e : (linOf m S).V ≃ (linCode m q C).toLin.V,
      (∀ c ∈ (linOf m S).cons, c.map e ∈ (linCode m q C).toLin.cons) ∧
        ∀ c' ∈ (linCode m q C).toLin.cons, ∃ c ∈ (linOf m S).cons, c.map e = c' :=
  LinList.exists_rename_instance (linOf m S) (codeOf hC)
    (lvarCode_injective hC.ev_injective hC.er_injective) _
    (fun c hc => (mem_linCode hC _).mp (List.mem_map.mpr ⟨c, hc, rfl⟩))
    (fun c' hc' => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ((mem_linCode hC c').mpr hc')
      exact ⟨c, hc, rfl⟩)
    (codeOf_mem_vars hC hq)

end LinSys

end B0151
