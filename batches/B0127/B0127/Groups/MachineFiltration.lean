module

public import B0127.Groups.MachineOperators
public import B0127.Groups.FiltrationSolvable

@[expose] public section

namespace B0127.Groups

open Machines Function

variable {K : ℕ} {P : Program}

local notation "End" => Module.End (ZMod 2) (ModelSpace K P)

def pointRank (ω : ConfigPoint K P) : ℕ := (if ω.isLeft then 0 else K + 1) + (fixedSet ω).card

theorem pointRank_le (ω : ConfigPoint K P) : pointRank ω ≤ 2 * K + 1 := by
  have h : (fixedSet ω).card ≤ K := by simpa using Finset.card_le_univ (fixedSet ω)
  unfold pointRank
  split <;> omega

noncomputable def level (r : ℕ) : Submodule (ZMod 2) (ModelSpace K P) :=
  Finsupp.supported (ZMod 2) (ZMod 2) {i : BasisIndex K P | r ≤ pointRank i.2}

theorem level_antitone {r s : ℕ} (h : r ≤ s) : level (K := K) (P := P) s ≤ level r :=
  Finsupp.supported_mono fun _ hi => le_trans h hi

theorem basisVec_mem_level {i : BasisIndex K P} {r : ℕ} (h : r ≤ pointRank i.2) :
    basisVec i ∈ level r :=
  Finsupp.single_mem_supported _ _ h

theorem mem_level_zero (v : ModelSpace K P) : v ∈ level 0 :=
  (Finsupp.mem_supported _ _).mpr fun _ _ => Nat.zero_le _

theorem level_eq_bot : level (K := K) (P := P) (2 * K + 2) = ⊥ := by
  have e : {i : BasisIndex K P | 2 * K + 2 ≤ pointRank i.2} = ∅ := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    have := pointRank_le i.2
    omega
  rw [level, e, Finsupp.supported_empty]

def filtrationPart (k : ℕ) : AddSubgroup End where
  carrier := {f | ∀ r, ∀ v ∈ level (K := K) (P := P) r, f v ∈ level (r + k)}
  add_mem' {f g} hf hg r v hv := by
    rw [LinearMap.add_apply]
    exact add_mem (hf r v hv) (hg r v hv)
  zero_mem' r v hv := zero_mem _
  neg_mem' {f} hf r v hv := by
    rw [LinearMap.neg_apply]
    exact neg_mem (hf r v hv)

theorem mem_filtrationPart_iff {f : End} {k : ℕ} :
    f ∈ filtrationPart k ↔ ∀ r, ∀ v ∈ level (K := K) (P := P) r, f v ∈ level (r + k) :=
  Iff.rfl

noncomputable def modelFiltration : RingFiltration End where
  part := filtrationPart
  mul_mem {i j f g} hf hg r v hv := by
    rw [mul_apply_eq_comp, show r + (i + j) = r + j + i by omega]
    exact hf _ _ (hg r v hv)
  succ_le i f hf r v hv := level_antitone (by omega) (hf r v hv)
  one_mem r v hv := by
    rw [one_apply_eq_self]
    exact hv
  length := 2 * K + 2
  part_length := by
    refine (AddSubgroup.eq_bot_iff_forall _).mpr fun f hf => LinearMap.ext fun v => ?_
    have h := hf 0 v (mem_level_zero v)
    rw [Nat.zero_add, level_eq_bot, Submodule.mem_bot] at h
    exact h

theorem mem_part_of_basis {f : End} {k : ℕ}
    (h : ∀ i : BasisIndex K P, f (basisVec i) ∈ level (pointRank i.2 + k)) :
    f ∈ (modelFiltration (K := K) (P := P)).part k := by
  show ∀ r, ∀ v ∈ level r, f v ∈ level (r + k)
  intro r v hv
  rw [level, Finsupp.supported_eq_span_single] at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact level_antitone (by have : r ≤ pointRank i.2 := hi; omega) (h i)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

theorem coordAction_mem_part (c : Fin K) (M : Matrix (Fin 3) (Fin 3) (ZMod 2)) :
    coordAction (P := P) c M ∈ (modelFiltration (K := K) (P := P)).part 0 :=
  mem_part_of_basis fun i => by
    rw [coordAction_basisVec]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (basisVec_mem_level le_rfl)

theorem pointAction_mem_part {ψ : ConfigPoint K P → ConfigPoint K P} {k : ℕ}
    (h : ∀ ω, pointRank ω + k ≤ pointRank (ψ ω)) :
    pointAction ψ ∈ (modelFiltration (K := K) (P := P)).part k :=
  mem_part_of_basis fun i => by
    rw [pointAction_basisVec]
    exact basisVec_mem_level (h i.2)

theorem supportProj_mem_part (p : ConfigPoint K P → Prop) :
    supportProj p ∈ (modelFiltration (K := K) (P := P)).part 0 :=
  mem_part_of_basis fun i => by
    classical
    rw [supportProj_basisVec]
    split
    · exact basisVec_mem_level le_rfl
    · exact zero_mem _

theorem pointRank_shift (c : Fin K) (ω : ConfigPoint K P) :
    pointRank (shift c ω) = pointRank ω := by
  simp only [pointRank, fixedSet_shift, isLeft_shift]

theorem blockOp_mem_part (c : Fin K) (A B : Matrix (Fin 3) (Fin 3) (ZMod 2)) :
    blockOp (P := P) c A B ∈ (modelFiltration (K := K) (P := P)).part 0 :=
  add_mem (coordAction_mem_part c A) (by
    simpa using (modelFiltration (K := K) (P := P)).mul_mem
      (pointAction_mem_part (k := 0) fun ω => by rw [pointRank_shift, Nat.add_zero])
      (coordAction_mem_part c B))

theorem piecewiseOp_mem_part (p : ConfigPoint K P → Prop) {X : End}
    (hX : X ∈ (modelFiltration (K := K) (P := P)).part 0) :
    piecewiseOp p X ∈ (modelFiltration (K := K) (P := P)).part 0 :=
  add_mem (by simpa using (modelFiltration (K := K) (P := P)).mul_mem (supportProj_mem_part p) hX)
    (supportProj_mem_part _)

noncomputable def fixOp (c : Fin K) : End := pointAction (fixPoint c) * supportProj (Unfixed c)

noncomputable def classOp : End := pointAction (P := P) (K := K) toClass * supportProj IsWord

open Classical in
theorem fixOp_basisVec (c : Fin K) (i : BasisIndex K P) :
    fixOp c (basisVec i) = if c ∉ fixedSet i.2 then basisVec (i.1, fixPoint c i.2) else 0 := by
  rw [fixOp, mul_apply_eq_comp]
  by_cases h : c ∉ fixedSet i.2
  · rw [supportProj_basisVec_of_pos (p := Unfixed c) h, pointAction_basisVec, ite_eq_left h]
  · rw [supportProj_basisVec_of_neg (p := Unfixed c) h, map_zero, ite_eq_right h]

open Classical in
theorem classOp_basisVec (i : BasisIndex K P) :
    classOp (basisVec i) = if i.2.isLeft = true then basisVec (i.1, toClass i.2) else 0 := by
  rw [classOp, mul_apply_eq_comp]
  by_cases h : i.2.isLeft = true
  · rw [supportProj_basisVec_of_pos (p := IsWord) h, pointAction_basisVec, ite_eq_left h]
  · rw [supportProj_basisVec_of_neg (p := IsWord) h, map_zero, ite_eq_right h]

theorem fixOp_mem_part (c : Fin K) :
    fixOp (P := P) c ∈ (modelFiltration (K := K) (P := P)).part 1 :=
  mem_part_of_basis fun i => by
    classical
    rw [fixOp_basisVec]
    split
    · next h =>
      refine basisVec_mem_level ?_
      show pointRank i.2 + 1 ≤ pointRank (fixPoint c i.2)
      unfold pointRank
      rw [fixedSet_fix, isLeft_fix, Finset.card_insert_of_notMem h]
      omega
    · exact zero_mem _

theorem classOp_mem_part :
    classOp (K := K) (P := P) ∈ (modelFiltration (K := K) (P := P)).part 1 :=
  mem_part_of_basis fun i => by
    classical
    rw [classOp_basisVec]
    split
    · next h =>
      refine basisVec_mem_level ?_
      show pointRank i.2 + 1 ≤ pointRank (toClass i.2)
      unfold pointRank
      rw [fixedSet_toClass, isLeft_toClass, h, ite_eq_left rfl, ite_eq_right Bool.false_ne_true]
      omega
    · exact zero_mem _

noncomputable def haltedSpace : Submodule (ZMod 2) (ModelSpace K P) :=
  Finsupp.supported (ZMod 2) (ZMod 2) {i : BasisIndex K P | IsHalted i.2}

def PreservesHalted (f : End) : Prop :=
  ∀ v ∈ haltedSpace (K := K) (P := P), f v ∈ haltedSpace (K := K) (P := P)

theorem preservesHalted_of_basis {f : End}
    (h : ∀ i : BasisIndex K P, IsHalted i.2 → f (basisVec i) ∈ haltedSpace) :
    PreservesHalted f := by
  intro v hv
  rw [haltedSpace, Finsupp.supported_eq_span_single] at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact h i hi
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

theorem PreservesHalted.add {f g : End} (hf : PreservesHalted f) (hg : PreservesHalted g) :
    PreservesHalted (f + g) := fun v hv => by
  rw [LinearMap.add_apply]
  exact add_mem (hf v hv) (hg v hv)

theorem PreservesHalted.sub {f g : End} (hf : PreservesHalted f) (hg : PreservesHalted g) :
    PreservesHalted (f - g) := fun v hv => by
  rw [LinearMap.sub_apply]
  exact sub_mem (hf v hv) (hg v hv)

theorem PreservesHalted.mul {f g : End} (hf : PreservesHalted f) (hg : PreservesHalted g) :
    PreservesHalted (f * g) := fun v hv => by
  rw [mul_apply_eq_comp]
  exact hf _ (hg v hv)

theorem preservesHalted_one : PreservesHalted (1 : End) := fun v hv => by
  rw [one_apply_eq_self]
  exact hv

theorem basisVec_mem_haltedSpace {i : BasisIndex K P} (h : IsHalted i.2) :
    basisVec i ∈ haltedSpace :=
  Finsupp.single_mem_supported _ _ h

theorem isHalted_of_basisVec_mem {i : BasisIndex K P} (h : basisVec i ∈ haltedSpace) :
    IsHalted i.2 := by
  have h' := (Finsupp.mem_supported _ _).mp h
  have hi : i ∈ (basisVec i).support := by
    simp [basisVec]
  exact h' hi

theorem preservesHalted_coordAction (c : Fin K) (M : Matrix (Fin 3) (Fin 3) (ZMod 2)) :
    PreservesHalted (coordAction (P := P) c M) :=
  preservesHalted_of_basis fun i hi => by
    rw [coordAction_basisVec]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (basisVec_mem_haltedSpace hi)

theorem preservesHalted_pointAction {ψ : ConfigPoint K P → ConfigPoint K P}
    (h : ∀ ω, IsHalted ω → IsHalted (ψ ω)) : PreservesHalted (pointAction ψ) :=
  preservesHalted_of_basis fun i hi => by
    rw [pointAction_basisVec]
    exact basisVec_mem_haltedSpace (h _ hi)

theorem preservesHalted_supportProj (p : ConfigPoint K P → Prop) :
    PreservesHalted (supportProj p) :=
  preservesHalted_of_basis fun i hi => by
    classical
    rw [supportProj_basisVec]
    split
    · exact basisVec_mem_haltedSpace hi
    · exact zero_mem _

theorem preservesHalted_blockOp (c : Fin K) (A B : Matrix (Fin 3) (Fin 3) (ZMod 2)) :
    PreservesHalted (blockOp (P := P) c A B) :=
  (preservesHalted_coordAction c A).add
    ((preservesHalted_pointAction fun _ h => isHalted_shift h c).mul
      (preservesHalted_coordAction c B))

theorem preservesHalted_piecewiseOp (p : ConfigPoint K P → Prop) {X : End}
    (hX : PreservesHalted X) : PreservesHalted (piecewiseOp p X) :=
  ((preservesHalted_supportProj p).mul hX).add (preservesHalted_supportProj _)

theorem preservesHalted_fixOp (c : Fin K) : PreservesHalted (fixOp (P := P) c) :=
  (preservesHalted_pointAction fun _ h => isHalted_fix h c).mul (preservesHalted_supportProj _)

theorem preservesHalted_classOp : PreservesHalted (classOp (K := K) (P := P)) :=
  (preservesHalted_pointAction fun _ h => isHalted_toClass h).mul (preservesHalted_supportProj _)

end B0127.Groups
