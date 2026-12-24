module

public import B0015.Gadgets.Parity

@[expose] public section

namespace B0015.Search

variable {ι : Type} {m : ℕ}

def both (p a b z : ι) : Formula ι :=
  [[(a,false),(b,false),(z,true)], [(a,true),(b,true),(z,false)],
   [(a,false),(p,false),(z,true)], [(a,true),(p,true),(z,false)],
   [(b,false),(p,false),(z,true)], [(b,true),(p,true),(z,false)]]

theorem both_iff (p a b z : ι) (y : ι → Bool) :
    accepts (both p a b z) y = true ↔ y z = (y p ^^ ((y a ^^ y p) && (y b ^^ y p))) := by
  simp only [both, accepts, List.all_cons, List.all_nil, List.any_cons, List.any_nil,
    bit_true, bit_false]
  cases y p <;> cases y a <;> cases y b <;> cases y z <;> decide

theorem both_exact {p a b z : ι} (distinct : [p,a,b,z].Nodup) : Exact (both p a b z) := by
  simp [Exact, both] at distinct ⊢
  grind

@[simp] theorem both_length (p a b z : ι) : (both p a b z).length = 6 := rfl

theorem both_occurs (p a b z i : ι) : Occurs (both p a b z) i ↔ i ∈ [p,a,b,z] := by
  simp [Occurs, both]
  grind

def advance (p a b z : ι) : Formula ι :=
  [[(a,false),(b,false),(z,true)], [(a,true),(b,true),(z,false)],
   [(a,false),(p,true),(z,true)], [(a,true),(p,false),(z,false)],
   [(b,false),(p,true),(z,true)], [(b,true),(p,false),(z,false)],
   [(p,true),(a,false),(b,false)], [(p,false),(a,true),(b,true)]]

def finish (p a pad : ι) : Formula ι :=
  [[(a,true),(p,true),(pad,true)], [(a,true),(p,true),(pad,false)],
   [(a,false),(p,false),(pad,true)], [(a,false),(p,false),(pad,false)]]

def leftIndex (j : Fin (m-1)) : Fin m := ⟨j.val, by omega⟩
def rightIndex (j : Fin (m-1)) : Fin m := ⟨j.val+1, by omega⟩

variable (p : ι) (bitAt runAt : Fin m → ι)

def stage (j : Fin (m-1)) : Formula ι :=
  advance p (runAt (leftIndex j)) (bitAt (rightIndex j)) (runAt (rightIndex j))

variable [NeZero m]

def oneHot : Formula ι :=
  stepGate (bitAt 0) p (runAt 0) false ++ (List.finRange (m-1)).flatMap (stage p bitAt runAt) ++
    finish p (runAt (lastIndex m)) (bitAt 0)

@[simp] theorem oneHot_length : (oneHot p bitAt runAt).length = 8*m := by
  have size (j : Fin (m-1)) : (stage p bitAt runAt j).length = 8 := rfl
  simp only [oneHot, List.length_append, stepGate_length, List.length_flatMap, size,
    List.map_const', List.sum_replicate_nat, List.length_finRange]
  change 4 + (m-1)*8 + 4 = _
  have := NeZero.ne m
  omega

private theorem advance_iff (a b z : ι) (y : ι → Bool) :
    accepts (advance p a b z) y = true ↔
      (y z ^^ y p) = ((y a ^^ y p) || (y b ^^ y p)) ∧
        ((y a ^^ y p) = true → (y b ^^ y p) = false) := by
  simp only [advance, accepts, List.all_cons, List.all_nil, List.any_cons, List.any_nil,
    bit_true, bit_false]
  cases y p <;> cases y a <;> cases y b <;> cases y z <;> decide

private theorem finish_iff (a pad : ι) (y : ι → Bool) :
    accepts (finish p a pad) y = true ↔ (y a ^^ y p) = true := by
  simp only [finish, accepts, List.all_cons, List.all_nil, List.any_cons, List.any_nil,
    bit_true, bit_false]
  cases y p <;> cases y a <;> cases y pad <;> decide

private theorem advance_exact {a b z : ι} (distinct : [p,a,b,z].Nodup) :
    Exact (advance p a b z) := by
  simp [Exact, advance] at distinct ⊢
  grind

theorem oneHot_exact (pb : ∀ i, p ≠ bitAt i) (pr : ∀ i, p ≠ runAt i)
    (br : ∀ i j, bitAt i ≠ runAt j) (inj : Function.Injective runAt) :
    Exact (oneHot p bitAt runAt) := by
  refine Exact.append (Exact.append (stepGate_exact _ ?_) ?_) ?_
  · simp [br, pr, (pb 0).symm]
  · unfold Exact
    rw [List.forall_mem_flatMap]
    intro j _
    apply advance_exact
    have ne : leftIndex j ≠ rightIndex j := by simp [leftIndex, rightIndex]
    simp [pb, pr, br, (br (rightIndex j) (leftIndex j)).symm, inj.ne ne]
  · simp [Exact, finish, (pr _).symm, (br _ _).symm, pb]

theorem oneHot_occurs (i : Fin m) : Occurs (oneHot p bitAt runAt) (runAt i) := by
  apply (occurs_append ..).mpr
  left
  apply (occurs_append ..).mpr
  by_cases eq : i = 0
  · left
    rw [stepGate_occurs]
    simp [eq]
  right
  let j : Fin (m-1) := ⟨i.val-1, by omega⟩
  have nz : i.val ≠ 0 := fun h => eq (Fin.ext h)
  have same : rightIndex j = i := Fin.ext (by change i.val - 1 + 1 = i.val; omega)
  have atStep : Occurs (stage p bitAt runAt j) (runAt i) := by
    simp [Occurs, stage, advance, same]
  obtain ⟨l, hl, matchBit⟩ := List.mem_map.mp atStep
  obtain ⟨c, hc, hl⟩ := List.mem_flatten.mp hl
  exact List.mem_map.mpr ⟨l, List.mem_flatten.mpr
    ⟨c, List.mem_flatMap.mpr ⟨j, List.mem_finRange j, hc⟩, hl⟩, matchBit⟩

def Runs (bits seen : Fin m → Bool) : Prop :=
  (seen 0 = bits 0 ∧ ∀ j : Fin (m-1),
    seen (rightIndex j) = (seen (leftIndex j) || bits (rightIndex j)) ∧
    (seen (leftIndex j) = true → bits (rightIndex j) = false)) ∧
  seen (lastIndex m) = true

theorem run_unique (bits seen : Fin m → Bool) (ok : Runs bits seen) :
    ∃ a : Fin m, (∀ i, bits i = decide (a = i)) ∧ ∀ i, seen i = decide (a ≤ i) := by
  have upto (i : Fin m) : seen i = true ↔ ∃ j ≤ i, bits j = true := by
    obtain ⟨i, hi⟩ := i
    induction i with
    | zero =>
      change seen 0 = true ↔ ∃ j ≤ (0 : Fin m), bits j = true
      rw [ok.1.1]
      refine ⟨fun h => ⟨0, Fin.le_refl _, h⟩, ?_⟩
      rintro ⟨j, le, h⟩
      have eq : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero le)
      exact eq ▸ h
    | succ i ih =>
      let k : Fin (m-1) := ⟨i, by omega⟩
      change seen (rightIndex k) = true ↔ ∃ j ≤ rightIndex k, bits j = true
      rw [(ok.1.2 k).1, Bool.or_eq_true]
      have prev : seen (leftIndex k) = true ↔ ∃ j ≤ leftIndex k, bits j = true := ih (by omega)
      rw [prev]
      have lt : leftIndex k < rightIndex k := by simp [leftIndex, rightIndex]
      constructor
      · rintro (⟨j, le, h⟩ | h)
        · exact ⟨j, Fin.le_trans le (Fin.le_of_lt lt), h⟩
        · exact ⟨_, Fin.le_refl _, h⟩
      · rintro ⟨j, le, h⟩
        by_cases eq : j = rightIndex k
        · exact .inr (eq ▸ h)
        · have le' : j.val ≤ k.val + 1 := le
          have ne' : j.val ≠ k.val + 1 := fun e => eq (Fin.ext e)
          exact .inl ⟨j, show j.val ≤ k.val by omega, h⟩
  obtain ⟨a, _, hit⟩ := (upto _).mp ok.2
  have never (i j : Fin m) (lt : i < j) (hi : bits i = true) : bits j = false := by
    let k : Fin (m-1) := ⟨j.val-1, by omega⟩
    have right : rightIndex k = j := by apply Fin.ext; simp [rightIndex, k]; omega
    have left : i ≤ leftIndex k := by change i.val ≤ j.val - 1; omega
    exact right ▸ (ok.1.2 k).2 ((upto _).mpr ⟨i, left, hi⟩)
  have unique (j : Fin m) (hj : bits j = true) : a = j := by
    by_cases h : a < j
    · exact (Bool.false_ne_true ((never a j h hit).symm.trans hj)).elim
    by_cases e : j < a
    · exact (Bool.false_ne_true ((never j a e hj).symm.trans hit)).elim
    omega
  refine ⟨a, fun i => ?_, fun i => ?_⟩
  · rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact ⟨unique i, fun e => e ▸ hit⟩
  · rw [Bool.eq_iff_iff, decide_eq_true_eq, upto]
    exact ⟨fun ⟨j, le, h⟩ => (unique j h).symm ▸ le, fun le => ⟨a, le, hit⟩⟩

theorem run_model (a : Fin m) :
    Runs (fun i => decide (a = i)) (fun i => decide (a ≤ i)) := by
  refine ⟨⟨?_, fun j => ?_⟩, ?_⟩
  · rw [decide_eq_decide]
    exact ⟨fun h => Fin.ext (Nat.eq_zero_of_le_zero h), fun h => h ▸ Fin.le_refl _⟩
  · have next : (rightIndex j).val = (leftIndex j).val + 1 := rfl
    constructor
    · rw [Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
      omega
    · rw [decide_eq_true_eq, decide_eq_false_iff_not]
      omega
  · rw [decide_eq_true_eq]
    change a.val ≤ m - 1
    omega

theorem oneHot_iff (y : ι → Bool) :
    accepts (oneHot p bitAt runAt) y = true ↔ ∃ a : Fin m,
      (∀ i, y (bitAt i) = (y p ^^ decide (a = i))) ∧
        ∀ i, y (runAt i) = (y p ^^ decide (a ≤ i)) := by
  let bits (i : Fin m) := y (bitAt i) ^^ y p
  let seen (i : Fin m) := y (runAt i) ^^ y p
  have batch : accepts ((List.finRange (m-1)).flatMap (stage p bitAt runAt)) y = true ↔
      ∀ j, accepts (stage p bitAt runAt j) y = true := by
    simp only [accepts, List.all_flatMap, List.all_eq_true, List.mem_finRange, forall_const]
  have first : y (runAt 0) = y (bitAt 0) ↔ seen 0 = bits 0 := by simp [seen, bits]
  have calculation : accepts (oneHot p bitAt runAt) y = true ↔ Runs bits seen := by
    simp only [oneHot, accepts_append, Bool.and_eq_true, stepGate_iff, Bool.false_and,
      Bool.xor_false, first, batch, stage, advance_iff, finish_iff, Runs, bits, seen]
  have unflip (x c : Bool) : (x ^^ y p) = c ↔ x = (y p ^^ c) := by
    cases x <;> cases c <;> cases y p <;> decide
  rw [calculation]
  constructor
  · intro h
    obtain ⟨a, flag, run⟩ := run_unique bits seen h
    exact ⟨a, fun i => (unflip ..).mp (flag i), fun i => (unflip ..).mp (run i)⟩
  · rintro ⟨a, flag, run⟩
    have eq1 : bits = fun i => decide (a = i) := funext fun i => (unflip ..).mpr (flag i)
    have eq2 : seen = fun i => decide (a ≤ i) := funext fun i => (unflip ..).mpr (run i)
    rw [eq1, eq2]
    exact run_model a

end B0015.Search
