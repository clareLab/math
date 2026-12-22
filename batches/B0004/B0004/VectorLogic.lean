import B0004.TwoTrue
import B0004.AddressSize

namespace B0004

open Finset Statements

lemma zmod_card (n : ℕ) : (n : ZMod 2) = if Odd n then 1 else 0 := by
  split_ifs with h
  · exact (ZMod.natCast_eq_one_iff_odd).2 h
  · exact (ZMod.natCast_eq_zero_iff_even).2 (Nat.not_odd_iff_even.1 h)

lemma xorL_zmod {α : Type} (f : α → Bool) (l : List α) :
    (if xorL f l then (1 : ZMod 2) else 0) =
      (l.map fun a => if f a then (1 : ZMod 2) else 0).sum := by
  induction l with
  | nil => simp [xorL]
  | cons a l ih =>
    rw [xorL_cons, List.map_cons, List.sum_cons, ← ih]
    cases f a <;> cases xorL f l <;> decide

section VecLogic

variable (I : VecInst) (k : ℕ)

abbrev VS : Type := VSym k (I.cols.length + 1)

def tgtEq (i : Fin I.h) : List (VS I k) × Bool :=
  (.one :: (List.finRange k).flatMap fun a =>
    ((List.finRange I.cols.length).filter fun p => I.cols.get p i).map fun p => .sel a p.succ,
    !I.target i)

lemma veqs_def : (vecSystem I k).eqs = ([.one], true) :: ((List.finRange k).flatMap fun a =>
      (List.finRange (I.cols.length + 1)).map (fun p => (vPrefixEq a p, false)) ++
        [([.pre a (Fin.last _), .one], false)]) ++ (List.finRange I.h).map (tgtEq I k) := rfl

lemma vconds_def : (vecSystem I k).conds = (List.finRange k).flatMap fun a =>
    (List.finRange (I.cols.length + 1)).map (vPrefixCond a) := rfl

lemma vmem_one : ([VSym.one], true) ∈ (vecSystem I k).eqs := by
  rw [veqs_def]
  exact List.mem_append_left _ List.mem_cons_self

lemma vmem_prefix (a : Fin k) (p : Fin (I.cols.length + 1)) :
    (vPrefixEq a p, false) ∈ (vecSystem I k).eqs := by
  rw [veqs_def]
  exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨a,
    List.mem_finRange a, List.mem_append_left _ (List.mem_map.2 ⟨p, List.mem_finRange p, rfl⟩)⟩))

lemma vmem_last (a : Fin k) :
    (([.pre a (Fin.last _), .one], false) : List (VS I k) × Bool) ∈ (vecSystem I k).eqs := by
  rw [veqs_def]
  exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨a,
    List.mem_finRange a, List.mem_append_right _ (List.mem_singleton.2 rfl)⟩))

lemma vmem_tgt (i : Fin I.h) : tgtEq I k i ∈ (vecSystem I k).eqs := by
  rw [veqs_def]
  exact List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)

lemma vmem_cond (a : Fin k) (p : Fin (I.cols.length + 1)) :
    vPrefixCond a p ∈ (vecSystem I k).conds := by
  rw [vconds_def]
  exact List.mem_flatMap.2 ⟨a, List.mem_finRange a, List.mem_map.2 ⟨p, List.mem_finRange p, rfl⟩⟩

lemma veqs_cases (q : List (VS I k) × Bool) (h : q ∈ (vecSystem I k).eqs) :
    q = ([.one], true) ∨ (∃ a p, q = (vPrefixEq a p, false)) ∨
      (∃ a, q = ([.pre a (Fin.last _), .one], false)) ∨ ∃ i, q = tgtEq I k i := by
  rw [veqs_def] at h
  rcases List.mem_append.1 h with h | h
  · rcases List.mem_cons.1 h with h | h
    · exact Or.inl h
    · obtain ⟨a, -, h⟩ := List.mem_flatMap.1 h
      rcases List.mem_append.1 h with h | h
      · obtain ⟨p, -, rfl⟩ := List.mem_map.1 h
        exact Or.inr (Or.inl ⟨a, p, rfl⟩)
      · rw [List.mem_singleton] at h
        exact Or.inr (Or.inr (Or.inl ⟨a, h⟩))
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
    exact Or.inr (Or.inr (Or.inr ⟨i, rfl⟩))

lemma vconds_cases (γ : CondXor (VS I k)) (h : γ ∈ (vecSystem I k).conds) :
    ∃ a p, γ = vPrefixCond a p := by
  rw [vconds_def] at h
  obtain ⟨a, -, h⟩ := List.mem_flatMap.1 h
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 h
  exact ⟨a, p, rfl⟩

lemma sysOK_vec : SysOK (vecSystem I k) := by
  constructor
  · intro q hq
    rcases veqs_cases I k q hq with rfl | ⟨a, p, rfl⟩ | ⟨a, rfl⟩ | ⟨i, rfl⟩
    · simp
    · simp only [vPrefixEq]
      split_ifs with h0
      · simp
      · refine ⟨by simp, ?_⟩
        simp only [List.nodup_cons, List.mem_cons, reduceCtorEq, or_false, not_false_eq_true,
          List.not_mem_nil, List.nodup_nil, and_true, VSym.pre.injEq, true_and]
        intro h
        have := congrArg Fin.val h
        simp [predPos] at this
        omega
    · simp
    · refine ⟨by simp [tgtEq], ?_⟩
      simp only [tgtEq, List.nodup_cons, List.mem_flatMap, List.mem_map, reduceCtorEq, and_false,
        exists_false, not_false_eq_true, true_and]
      rw [List.nodup_flatMap]
      refine ⟨fun a _ => (nodup_filter_fin _).map (fun p p' h => by simpa using h), ?_⟩
      apply List.Pairwise.imp_of_mem _ (List.nodup_finRange k)
      intro a a' _ _ hne
      rw [Function.onFun, List.disjoint_left]
      intro x hx hx'
      obtain ⟨p, _, rfl⟩ := List.mem_map.1 hx
      obtain ⟨p', _, hp'⟩ := List.mem_map.1 hx'
      simp only [VSym.sel.injEq] at hp'
      exact hne hp'.1.symm
  · intro γ hγ
    obtain ⟨a, p, rfl⟩ := vconds_cases I k γ hγ
    simp only [vPrefixCond]
    split_ifs <;> simp

def cval (q : Fin (I.cols.length + 1)) (i : Fin I.h) : Bool :=
  if h : (q : ℕ) = 0 then false else I.cols.get ⟨q - 1, by have := q.isLt; omega⟩ i

lemma xor_sel (A : Fin (I.cols.length + 1)) (i : Fin I.h) :
    xorL (fun p : Fin I.cols.length => decide (p.succ = A))
      ((List.finRange I.cols.length).filter fun p => I.cols.get p i) = cval I A i := by
  by_cases h0 : (A : ℕ) = 0
  · have : (fun p : Fin I.cols.length => decide (p.succ = A)) = fun _ => false := by
      funext p
      apply decide_eq_false
      intro h
      have := congrArg Fin.val h
      simp at this
      omega
    rw [this, xorL_false, cval, dif_pos h0]
  · let p0 : Fin I.cols.length := ⟨A - 1, by have := A.isLt; omega⟩
    have : (fun p : Fin I.cols.length => decide (p.succ = A)) = fun p => decide (p = p0) := by
      funext p
      apply decide_eq_decide.mpr
      constructor
      · intro h
        apply Fin.ext
        have := congrArg Fin.val h
        simp only [Fin.val_succ] at this
        simp only [p0]
        omega
      · intro h
        apply Fin.ext
        rw [h]
        simp only [Fin.val_succ, p0]
        omega
    rw [this, xorL_decide_eq _ _ (nodup_filter_fin _), cval, dif_neg h0]
    simp [p0]

lemma cval_zmod (A : Fin (I.cols.length + 1)) (i : Fin I.h) :
    (if cval I A i then (1 : ZMod 2) else 0) =
      ∑ p : Fin I.cols.length, if A = p.succ ∧ I.cols.get p i = true then 1 else 0 := by
  by_cases h0 : (A : ℕ) = 0
  · rw [cval, dif_pos h0]
    symm
    apply sum_eq_zero
    intro p _
    rw [if_neg]
    rintro ⟨h, -⟩
    have := congrArg Fin.val h
    simp at this
    omega
  · let p0 : Fin I.cols.length := ⟨A - 1, by have := A.isLt; omega⟩
    have hA : A = p0.succ := by
      apply Fin.ext
      simp only [Fin.val_succ, p0]
      omega
    rw [hA]
    have e : ∀ p : Fin I.cols.length, (if p0.succ = p.succ ∧ I.cols.get p i = true then
        (1 : ZMod 2) else 0) = if p = p0 then (if I.cols.get p0 i then 1 else 0) else 0 := by
      intro p
      by_cases hp : p = p0
      · subst hp; simp
      · rw [if_neg hp, if_neg]
        rintro ⟨h, -⟩
        exact hp (Fin.succ_injective _ h).symm
    rw [sum_congr rfl (fun p _ => e p), sum_ite_eq' univ p0, if_pos (mem_univ _)]
    congr 1

end VecLogic

end B0004
