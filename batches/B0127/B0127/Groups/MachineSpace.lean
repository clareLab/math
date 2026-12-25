module

public import B0127.Machines.Counter
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Finsupp.Supported
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Module.BigOperators

@[expose] public section

namespace B0127.Groups

open Machines Function

abbrev ExtConfig (K : ℕ) : Type := ℕ × (Fin K → ℕ) × Finset (Fin K)

section Configurations

variable {K : ℕ}

def incAt (m : Fin K → ℕ) (c : Fin K) : Fin K → ℕ := update m c (m c + 1)

theorem incAt_comm (m : Fin K → ℕ) (c d : Fin K) : incAt (incAt m c) d = incAt (incAt m d) c := by
  funext x
  by_cases hc : x = c
  · subst hc
    by_cases hd : x = d
    · subst hd
      rfl
    · simp [incAt, update_apply, hd]
  · by_cases hd : x = d
    · subst hd
      simp [incAt, update_apply, hc]
    · simp [incAt, update_apply, hc, hd]

theorem incAt_apply_of_ne (m : Fin K → ℕ) {c d : Fin K} (h : d ≠ c) : incAt m c d = m d :=
  update_of_ne h _ _

theorem incAt_apply_self (m : Fin K → ℕ) (c : Fin K) : incAt m c c = m c + 1 := update_self _ _ _

inductive Move (P : Program) : ExtConfig K → ExtConfig K → Prop
  | inc {q j : ℕ} {c : Fin K} (m : Fin K → ℕ) (s : Finset (Fin K)) :
      P[q]? = some (.inc (c : ℕ) j) → Move P (q + 1, m, s) (j, incAt m c, s)
  | decPos {q j l : ℕ} {c : Fin K} (m : Fin K → ℕ) (s : Finset (Fin K)) :
      P[q]? = some (.dec (c : ℕ) j l) → Move P (q + 1, incAt m c, s) (j, m, s)
  | decZero {q j l : ℕ} {c : Fin K} (m : Fin K → ℕ) (s : Finset (Fin K)) :
      P[q]? = some (.dec (c : ℕ) j l) → c ∈ s → m c = 0 → Move P (q + 1, m, s) (l, m, s)

variable {P : Program}

theorem Move.fixedSet_eq {a b : ExtConfig K} (h : Move P a b) : a.2.2 = b.2.2 := by
  cases h <;> rfl

def shiftCfg (c : Fin K) (w : ExtConfig K) : ExtConfig K :=
  if c ∈ w.2.2 then w else (w.1, incAt w.2.1 c, w.2.2)

def shiftW (c : Fin K) (w : ExtConfig K) : ExtConfig K := (w.1, incAt w.2.1 c, w.2.2)

def fixCfg (c : Fin K) (w : ExtConfig K) : ExtConfig K := (w.1, w.2.1, insert c w.2.2)

theorem shiftCfg_of_mem {c : Fin K} {w : ExtConfig K} (h : c ∈ w.2.2) : shiftCfg c w = w :=
  ite_eq_left h

theorem shiftCfg_of_notMem {c : Fin K} {w : ExtConfig K} (h : c ∉ w.2.2) :
    shiftCfg c w = shiftW c w :=
  ite_eq_right h

theorem Move.map_shiftCfg {a b : ExtConfig K} (h : Move P a b) (c : Fin K) :
    Move P (shiftCfg c a) (shiftCfg c b) := by
  cases h with
  | @inc q j d m s hP =>
    by_cases hc : c ∈ s
    · rw [shiftCfg_of_mem hc, shiftCfg_of_mem hc]
      exact Move.inc m s hP
    · rw [shiftCfg_of_notMem hc, shiftCfg_of_notMem hc, shiftW, shiftW]
      dsimp only
      rw [incAt_comm]
      exact Move.inc (incAt m c) s hP
  | @decPos q j l d m s hP =>
    by_cases hc : c ∈ s
    · rw [shiftCfg_of_mem hc, shiftCfg_of_mem hc]
      exact Move.decPos m s hP
    · rw [shiftCfg_of_notMem hc, shiftCfg_of_notMem hc, shiftW, shiftW]
      dsimp only
      rw [incAt_comm]
      exact Move.decPos (incAt m c) s hP
  | @decZero q j l d m s hP hd hm =>
    by_cases hc : c ∈ s
    · rw [shiftCfg_of_mem hc, shiftCfg_of_mem hc]
      exact Move.decZero m s hP hd hm
    · rw [shiftCfg_of_notMem hc, shiftCfg_of_notMem hc, shiftW, shiftW]
      have hdc : d ≠ c := fun e => hc (e ▸ hd)
      exact Move.decZero (incAt m c) s hP hd (by rw [incAt_apply_of_ne _ hdc]; exact hm)

theorem Move.map_fixCfg {a b : ExtConfig K} (h : Move P a b) (c : Fin K) :
    Move P (fixCfg c a) (fixCfg c b) := by
  cases h with
  | inc m s hP => exact Move.inc m _ hP
  | decPos m s hP => exact Move.decPos m _ hP
  | decZero m s hP hd hm => exact Move.decZero m _ hP (Finset.mem_insert_of_mem hd) hm

theorem shiftCfg_comm (c d : Fin K) (w : ExtConfig K) :
    shiftCfg c (shiftCfg d w) = shiftCfg d (shiftCfg c w) := by
  obtain ⟨q, m, s⟩ := w
  by_cases hc : c ∈ s <;> by_cases hd : d ∈ s <;>
    simp [shiftCfg, hc, hd, incAt_comm]

theorem shiftCfg_fixCfg {c d : Fin K} (h : d ≠ c) (w : ExtConfig K) :
    shiftCfg d (fixCfg c w) = fixCfg c (shiftCfg d w) := by
  obtain ⟨q, m, s⟩ := w
  by_cases hd : d ∈ s <;> simp [shiftCfg, fixCfg, hd, h]

def extend (m : Fin K → ℕ) : ℕ → ℕ := fun k => if h : k < K then m ⟨k, h⟩ else 0

theorem extend_apply (m : Fin K → ℕ) (c : Fin K) : extend m c = m c := by
  simp [extend]

theorem extend_incAt (m : Fin K → ℕ) (c : Fin K) :
    extend (incAt m c) = update (extend m) c (extend m c + 1) := by
  funext k
  by_cases hk : k = c
  · subst hk
    rw [update_self, extend_apply, extend_apply, incAt_apply_self]
  · rw [update_of_ne hk]
    unfold extend
    split
    · rw [incAt_apply_of_ne]
      exact fun e => hk (by rw [← e])
    · rfl

theorem Move.halts_iff {a b : ExtConfig K} (h : Move P a b) :
    Halts P (a.1, extend a.2.1) ↔ Halts P (b.1, extend b.2.1) := by
  cases h with
  | @inc q j c m s hP =>
    refine halts_step_iff ?_
    show (P[q]?).map (fun i => i.apply (extend m)) = some (j, extend (incAt m c))
    rw [hP, extend_incAt]
    rfl
  | @decPos q j l c m s hP =>
    refine halts_step_iff ?_
    show (P[q]?).map (fun i => i.apply (extend (incAt m c))) = some (j, extend m)
    rw [hP]
    show some (if extend (incAt m c) c = 0 then (l, extend (incAt m c)) else
      (j, update (extend (incAt m c)) c (extend (incAt m c) c - 1))) = some (j, extend m)
    rw [extend_apply, incAt_apply_self, ite_eq_right (Nat.add_one_ne_zero _), extend_incAt,
      update_idem,
      Nat.add_sub_cancel, ← extend_apply m c, update_eq_self]
  | @decZero q j l c m s hP hc hm =>
    refine halts_step_iff ?_
    show (P[q]?).map (fun i => i.apply (extend m)) = some (l, extend m)
    rw [hP]
    show some (if extend m c = 0 then (l, extend m) else
      (j, update (extend m) c (extend m c - 1))) = some (l, extend m)
    rw [extend_apply, ite_eq_left hm]

def HaltsFull (P : Program) (w : ExtConfig K) : Prop :=
  w.2.2 = Finset.univ → Halts P (w.1, extend w.2.1)

theorem Move.haltsFull_iff {a b : ExtConfig K} (h : Move P a b) :
    HaltsFull P a ↔ HaltsFull P b := by
  unfold HaltsFull
  rw [h.fixedSet_eq, h.halts_iff]

end Configurations

abbrev ConfigClass (K : ℕ) (P : Program) : Type := Quot (Move (K := K) P)

abbrev ConfigPoint (K : ℕ) (P : Program) : Type := ExtConfig K ⊕ ConfigClass K P

section Points

variable {K : ℕ} {P : Program}

def shiftClass (c : Fin K) : ConfigClass K P → ConfigClass K P :=
  Quot.map (shiftCfg c) fun _ _ h => h.map_shiftCfg c

def fixClass (c : Fin K) : ConfigClass K P → ConfigClass K P :=
  Quot.map (fixCfg c) fun _ _ h => h.map_fixCfg c

def fixedSetClass : ConfigClass K P → Finset (Fin K) :=
  Quot.lift (fun w => w.2.2) fun _ _ h => h.fixedSet_eq

def haltsClass : ConfigClass K P → Prop :=
  Quot.lift (HaltsFull P) fun _ _ h => propext h.haltsFull_iff

def shift (c : Fin K) : ConfigPoint K P → ConfigPoint K P := Sum.map (shiftW c) (shiftClass c)

def fixPoint (c : Fin K) : ConfigPoint K P → ConfigPoint K P :=
  Sum.map (fixCfg c) (fixClass c)

def toClass : ConfigPoint K P → ConfigPoint K P := Sum.elim (fun w => .inr (Quot.mk _ w)) .inr

def fixedSet : ConfigPoint K P → Finset (Fin K) := Sum.elim (fun w => w.2.2) fixedSetClass

def IsHalted : ConfigPoint K P → Prop := fun ω => ∃ m s, ω = .inr (Quot.mk _ (0, m, s))

theorem fixedSet_shift (c : Fin K) (ω : ConfigPoint K P) : fixedSet (shift c ω) = fixedSet ω := by
  rcases ω with w | x
  · rfl
  · induction x using Quot.ind with
    | mk w =>
      show (shiftCfg c w).2.2 = w.2.2
      unfold shiftCfg
      split <;> rfl

theorem fixedSet_fix (c : Fin K) (ω : ConfigPoint K P) :
    fixedSet (fixPoint c ω) = insert c (fixedSet ω) := by
  rcases ω with w | x
  · rfl
  · induction x using Quot.ind with
    | mk w => rfl

theorem fixedSet_toClass (ω : ConfigPoint K P) : fixedSet (toClass ω) = fixedSet ω := by
  rcases ω with w | x <;> rfl

theorem isLeft_shift (c : Fin K) (ω : ConfigPoint K P) : (shift c ω).isLeft = ω.isLeft := by
  rcases ω with w | x <;> rfl

theorem isLeft_fix (c : Fin K) (ω : ConfigPoint K P) : (fixPoint c ω).isLeft = ω.isLeft := by
  rcases ω with w | x <;> rfl

theorem isLeft_toClass (ω : ConfigPoint K P) : (toClass ω).isLeft = false := by
  rcases ω with w | x <;> rfl

theorem shift_comm (c d : Fin K) (ω : ConfigPoint K P) :
    shift c (shift d ω) = shift d (shift c ω) := by
  rcases ω with w | x
  · show Sum.inl (shiftW c (shiftW d w)) = Sum.inl (shiftW d (shiftW c w))
    simp only [shiftW, incAt_comm]
  · induction x using Quot.ind with
    | mk w =>
      show Sum.inr (Quot.mk _ (shiftCfg c (shiftCfg d w))) =
        Sum.inr (Quot.mk _ (shiftCfg d (shiftCfg c w)))
      rw [shiftCfg_comm]

theorem fix_comm (c d : Fin K) (ω : ConfigPoint K P) :
    fixPoint c (fixPoint d ω) = fixPoint d (fixPoint c ω) := by
  rcases ω with w | x
  · show Sum.inl (fixCfg c (fixCfg d w)) = Sum.inl (fixCfg d (fixCfg c w))
    simp only [fixCfg, Finset.insert_comm]
  · induction x using Quot.ind with
    | mk w =>
      show Sum.inr (Quot.mk _ (fixCfg c (fixCfg d w))) =
        Sum.inr (Quot.mk _ (fixCfg d (fixCfg c w)))
      simp only [fixCfg, Finset.insert_comm]

theorem shift_fix_of_isLeft (c d : Fin K) {ω : ConfigPoint K P} (h : ω.isLeft) :
    shift d (fixPoint c ω) = fixPoint c (shift d ω) := by
  rcases ω with w | x
  · rfl
  · exact absurd h (by simp)

theorem shift_fix_of_ne {c d : Fin K} (h : d ≠ c) (ω : ConfigPoint K P) :
    shift d (fixPoint c ω) = fixPoint c (shift d ω) := by
  rcases ω with w | x
  · rfl
  · induction x using Quot.ind with
    | mk w =>
      show Sum.inr (Quot.mk _ (shiftCfg d (fixCfg c w))) =
        Sum.inr (Quot.mk _ (fixCfg c (shiftCfg d w)))
      rw [shiftCfg_fixCfg h]

theorem shift_toClass {d : Fin K} {ω : ConfigPoint K P} (h : d ∉ fixedSet ω) :
    shift d (toClass ω) = toClass (shift d ω) := by
  rcases ω with w | x
  · show Sum.inr (Quot.mk _ (shiftCfg d w)) = Sum.inr (Quot.mk _ (shiftW d w))
    rw [shiftCfg_of_notMem h]
  · rfl

theorem fix_toClass (c : Fin K) (ω : ConfigPoint K P) :
    fixPoint c (toClass ω) = toClass (fixPoint c ω) := by
  rcases ω with w | x <;> rfl

theorem toClass_toClass (ω : ConfigPoint K P) : toClass (toClass ω) = toClass ω := by
  rcases ω with w | x <;> rfl

theorem isHalted_shift {ω : ConfigPoint K P} (h : IsHalted ω) (c : Fin K) :
    IsHalted (shift c ω) := by
  obtain ⟨m, s, rfl⟩ := h
  show IsHalted (Sum.inr (Quot.mk _ (shiftCfg c (0, m, s))))
  unfold shiftCfg
  split
  · exact ⟨m, s, rfl⟩
  · exact ⟨_, s, rfl⟩

theorem isHalted_fix {ω : ConfigPoint K P} (h : IsHalted ω) (c : Fin K) :
    IsHalted (fixPoint c ω) := by
  obtain ⟨m, s, rfl⟩ := h
  exact ⟨m, insert c s, rfl⟩

theorem isHalted_toClass {ω : ConfigPoint K P} (h : IsHalted ω) : IsHalted (toClass ω) := by
  obtain ⟨m, s, rfl⟩ := h
  exact ⟨m, s, rfl⟩

theorem isLeft_of_isHalted {ω : ConfigPoint K P} (h : IsHalted ω) : ω.isLeft = false := by
  obtain ⟨m, s, rfl⟩ := h
  rfl

theorem halts_of_isHalted {q : ℕ} {m : Fin K → ℕ}
    (h : IsHalted (Sum.inr (Quot.mk (Move P) (q, m, Finset.univ)) : ConfigPoint K P)) :
    Halts P (q, extend m) := by
  obtain ⟨m', s, e⟩ := h
  have e' : Quot.mk (Move P) (q, m, Finset.univ) = Quot.mk (Move P) (0, m', s) :=
    Sum.inr_injective e
  have k : haltsClass (Quot.mk (Move P) (0, m', s)) := fun _ =>
    halts_of_step_eq_none (step_zero P _)
  rw [← e'] at k
  exact (show HaltsFull P (q, m, Finset.univ) from k) rfl

end Points

abbrev BasisIndex (K : ℕ) (P : Program) : Type := (Fin K → Fin 3) × ConfigPoint K P

abbrev ModelSpace (K : ℕ) (P : Program) : Type := BasisIndex K P →₀ ZMod 2

section Operators

variable {K : ℕ} {P : Program}

noncomputable def basisVec (i : BasisIndex K P) : ModelSpace K P := Finsupp.single i 1

noncomputable def coordAction (c : Fin K) (M : Matrix (Fin 3) (Fin 3) (ZMod 2)) :
    Module.End (ZMod 2) (ModelSpace K P) :=
  Finsupp.linearCombination (ZMod 2) fun i =>
    ∑ j : Fin 3, M j (i.1 c) • basisVec (update i.1 c j, i.2)

noncomputable def pointAction (ψ : ConfigPoint K P → ConfigPoint K P) :
    Module.End (ZMod 2) (ModelSpace K P) :=
  Finsupp.lmapDomain (ZMod 2) (ZMod 2) (Prod.map id ψ)

open Classical in
noncomputable def supportProj (p : ConfigPoint K P → Prop) :
    Module.End (ZMod 2) (ModelSpace K P) :=
  Finsupp.linearCombination (ZMod 2) fun i => if p i.2 then basisVec i else 0

theorem endo_ext {f g : Module.End (ZMod 2) (ModelSpace K P)}
    (h : ∀ i, f (basisVec i) = g (basisVec i)) : f = g :=
  Finsupp.lhom_ext' fun i => LinearMap.ext_ring (h i)

theorem coordAction_basisVec (c : Fin K) (M : Matrix (Fin 3) (Fin 3) (ZMod 2))
    (i : BasisIndex K P) :
    coordAction c M (basisVec i) = ∑ j : Fin 3, M j (i.1 c) • basisVec (update i.1 c j, i.2) := by
  simp [coordAction, basisVec]

theorem pointAction_basisVec (ψ : ConfigPoint K P → ConfigPoint K P) (i : BasisIndex K P) :
    pointAction ψ (basisVec i) = basisVec (i.1, ψ i.2) := by
  show Finsupp.mapDomain _ (Finsupp.single i 1) = _
  rw [Finsupp.mapDomain_single]
  rfl

open Classical in
theorem supportProj_basisVec (p : ConfigPoint K P → Prop) (i : BasisIndex K P) :
    supportProj p (basisVec i) = if p i.2 then basisVec i else 0 := by
  simp [supportProj, basisVec]

theorem supportProj_basisVec_of_pos {p : ConfigPoint K P → Prop} {i : BasisIndex K P}
    (h : p i.2) : supportProj p (basisVec i) = basisVec i := by
  classical
  rw [supportProj_basisVec, ite_eq_left h]

theorem supportProj_basisVec_of_neg {p : ConfigPoint K P → Prop} {i : BasisIndex K P}
    (h : ¬ p i.2) : supportProj p (basisVec i) = 0 := by
  classical
  rw [supportProj_basisVec, ite_eq_right h]

theorem coordAction_mul (c : Fin K) (M N : Matrix (Fin 3) (Fin 3) (ZMod 2)) :
    coordAction (P := P) c (M * N) = coordAction c M * coordAction c N := by
  refine endo_ext fun i => ?_
  rw [mul_apply_eq_comp, coordAction_basisVec, coordAction_basisVec, map_sum]
  simp only [map_smul, coordAction_basisVec, update_self, update_idem, Finset.smul_sum, smul_smul,
    Matrix.mul_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by rw [mul_comm]

theorem coordAction_one (c : Fin K) : coordAction (P := P) c 1 = 1 := by
  refine endo_ext fun i => ?_
  rw [coordAction_basisVec, one_apply_eq_self]
  simp [Matrix.one_apply]

theorem coordAction_add (c : Fin K) (M N : Matrix (Fin 3) (Fin 3) (ZMod 2)) :
    coordAction (P := P) c (M + N) = coordAction c M + coordAction c N := by
  refine endo_ext fun i => ?_
  rw [LinearMap.add_apply, coordAction_basisVec, coordAction_basisVec, coordAction_basisVec,
    ← Finset.sum_add_distrib]
  simp only [Matrix.add_apply, add_smul]

theorem coordAction_comm {c d : Fin K} (h : c ≠ d) (M N : Matrix (Fin 3) (Fin 3) (ZMod 2)) :
    coordAction (P := P) c M * coordAction d N = coordAction d N * coordAction c M := by
  refine endo_ext fun i => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, coordAction_basisVec, coordAction_basisVec,
    map_sum, map_sum]
  simp only [map_smul, coordAction_basisVec, update_of_ne h, update_of_ne h.symm,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm, update_comm h]

theorem coordAction_pointAction (c : Fin K) (M : Matrix (Fin 3) (Fin 3) (ZMod 2))
    (ψ : ConfigPoint K P → ConfigPoint K P) :
    coordAction c M * pointAction ψ = pointAction ψ * coordAction c M := by
  refine endo_ext fun i => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, pointAction_basisVec, coordAction_basisVec,
    coordAction_basisVec, map_sum]
  simp only [map_smul, pointAction_basisVec]

theorem coordAction_supportProj (c : Fin K) (M : Matrix (Fin 3) (Fin 3) (ZMod 2))
    (p : ConfigPoint K P → Prop) :
    coordAction c M * supportProj p = supportProj p * coordAction c M := by
  classical
  refine endo_ext fun i => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, coordAction_basisVec, map_sum]
  by_cases hp : p i.2
  · rw [supportProj_basisVec_of_pos hp, coordAction_basisVec]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_smul, supportProj_basisVec_of_pos (i := (update i.1 c j, i.2)) hp]
  · rw [supportProj_basisVec_of_neg hp, map_zero]
    exact (Finset.sum_eq_zero fun j _ => by
      rw [map_smul, supportProj_basisVec_of_neg (i := (update i.1 c j, i.2)) hp,
        smul_zero]).symm

theorem pointAction_mul (ψ χ : ConfigPoint K P → ConfigPoint K P) :
    pointAction ψ * pointAction χ = pointAction (ψ ∘ χ) := by
  refine endo_ext fun i => ?_
  rw [mul_apply_eq_comp, pointAction_basisVec, pointAction_basisVec, pointAction_basisVec]
  rfl

theorem pointAction_id : pointAction (P := P) (K := K) id = 1 := by
  refine endo_ext fun i => ?_
  rw [pointAction_basisVec]
  rfl

theorem supportProj_mul (p q : ConfigPoint K P → Prop) :
    supportProj p * supportProj q = supportProj fun ω => p ω ∧ q ω := by
  refine endo_ext fun i => ?_
  rw [mul_apply_eq_comp]
  by_cases hq : q i.2
  · rw [supportProj_basisVec_of_pos hq]
    by_cases hp : p i.2
    · rw [supportProj_basisVec_of_pos hp, supportProj_basisVec_of_pos (p := fun ω => p ω ∧ q ω)
        ⟨hp, hq⟩]
    · rw [supportProj_basisVec_of_neg hp, supportProj_basisVec_of_neg (p := fun ω => p ω ∧ q ω)
        fun h => hp h.1]
  · rw [supportProj_basisVec_of_neg hq, map_zero, supportProj_basisVec_of_neg
      (p := fun ω => p ω ∧ q ω) fun h => hq h.2]

theorem supportProj_pointAction (p : ConfigPoint K P → Prop)
    (ψ : ConfigPoint K P → ConfigPoint K P) :
    supportProj p * pointAction ψ = pointAction ψ * supportProj fun ω => p (ψ ω) := by
  refine endo_ext fun i => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, pointAction_basisVec]
  by_cases hp : p (ψ i.2)
  · rw [supportProj_basisVec_of_pos (i := (i.1, ψ i.2)) hp,
      supportProj_basisVec_of_pos (p := fun ω => p (ψ ω)) hp, pointAction_basisVec]
  · rw [supportProj_basisVec_of_neg (i := (i.1, ψ i.2)) hp,
      supportProj_basisVec_of_neg (p := fun ω => p (ψ ω)) hp, map_zero]

theorem supportProj_add_not (p : ConfigPoint K P → Prop) :
    supportProj p + supportProj (fun ω => ¬ p ω) = 1 := by
  refine endo_ext fun i => ?_
  rw [LinearMap.add_apply, one_apply_eq_self]
  by_cases hp : p i.2
  · rw [supportProj_basisVec_of_pos hp, supportProj_basisVec_of_neg (p := fun ω => ¬ p ω)
      (not_not.mpr hp), add_zero]
  · rw [supportProj_basisVec_of_neg hp, supportProj_basisVec_of_pos (p := fun ω => ¬ p ω) hp,
      zero_add]

theorem supportProj_congr {p q : ConfigPoint K P → Prop} (h : ∀ ω, p ω ↔ q ω) :
    supportProj p = supportProj q := by
  have : p = q := funext fun ω => propext (h ω)
  rw [this]

theorem supportProj_true : supportProj (fun _ : ConfigPoint K P => True) = 1 := by
  refine endo_ext fun i => ?_
  rw [supportProj_basisVec_of_pos trivial]
  rfl

theorem supportProj_false : supportProj (fun _ : ConfigPoint K P => False) = 0 := by
  refine endo_ext fun i => ?_
  rw [supportProj_basisVec_of_neg (fun h => h)]
  rfl

theorem pointAction_supportProj_congr {p : ConfigPoint K P → Prop}
    {ψ χ : ConfigPoint K P → ConfigPoint K P} (h : ∀ ω, p ω → ψ ω = χ ω) :
    pointAction ψ * supportProj p = pointAction χ * supportProj p := by
  refine endo_ext fun i => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  by_cases hp : p i.2
  · rw [supportProj_basisVec_of_pos hp, pointAction_basisVec, pointAction_basisVec, h _ hp]
  · rw [supportProj_basisVec_of_neg hp, map_zero, map_zero]

end Operators

end B0127.Groups
