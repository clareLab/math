module

public import B0127.Groups.MachineModelGroup
public import B0127.Groups.MachineDerivation

@[expose] public section

namespace B0127.Groups

open Machines Function

variable {K : ℕ} {P : Program}

local notation "End" => Module.End (ZMod 2) (ModelSpace K P)

section Commutation

theorem commute_pointAction_supportProj_supportProj {ψ : ConfigPoint K P → ConfigPoint K P}
    {p q : ConfigPoint K P → Prop} (hq : ∀ ω, q (ψ ω) ↔ q ω) :
    Commute (pointAction ψ * supportProj p) (supportProj q) := by
  show _ * _ = _ * _
  rw [mul_assoc, (supportProj_commute p q).eq, ← mul_assoc, ← mul_assoc,
    supportProj_pointAction, supportProj_congr hq]

theorem commute_pointAction_supportProj_pointAction {ψ χ : ConfigPoint K P → ConfigPoint K P}
    {p : ConfigPoint K P → Prop} (hp : ∀ ω, p (χ ω) ↔ p ω)
    (h : ∀ ω, p ω → ψ (χ ω) = χ (ψ ω)) :
    Commute (pointAction ψ * supportProj p) (pointAction χ) := by
  show _ * _ = _ * _
  rw [mul_assoc, supportProj_pointAction, supportProj_congr hp, ← mul_assoc, pointAction_mul,
    ← mul_assoc, pointAction_mul]
  exact pointAction_supportProj_congr h

theorem commute_pointAction_supportProj_coordAction (ψ : ConfigPoint K P → ConfigPoint K P)
    (p : ConfigPoint K P → Prop) (c : Fin K) (M : Matrix (Fin 3) (Fin 3) (ZMod 2)) :
    Commute (pointAction ψ * supportProj p) (coordAction c M) :=
  Commute.mul_left (coordAction_commute_pointAction c M ψ).symm
    (coordAction_commute_supportProj c M p).symm

theorem commute_pointAction_supportProj_blockOp {ψ : ConfigPoint K P → ConfigPoint K P}
    {p : ConfigPoint K P → Prop} (c : Fin K) (hp : ∀ ω, p (shift c ω) ↔ p ω)
    (h : ∀ ω, p ω → ψ (shift c ω) = shift c (ψ ω)) (A B : Matrix (Fin 3) (Fin 3) (ZMod 2)) :
    Commute (pointAction ψ * supportProj p) (blockOp c A B) :=
  Commute.add_right (commute_pointAction_supportProj_coordAction ψ p c A)
    (Commute.mul_right (commute_pointAction_supportProj_pointAction hp h)
      (commute_pointAction_supportProj_coordAction ψ p c B))

theorem commute_pointAction_supportProj_genVal {ψ : ConfigPoint K P → ConfigPoint K P}
    {p : ConfigPoint K P → Prop} (c : Fin K) (hp : ∀ ω, p (shift c ω) ↔ p ω)
    (h : ∀ ω, p ω → ψ (shift c ω) = shift c (ψ ω)) (s : Bool) :
    Commute (pointAction ψ * supportProj p) (genVal c s) := by
  cases s
  · exact commute_pointAction_supportProj_blockOp c hp h _ _
  · exact (commute_pointAction_supportProj_blockOp c hp h _ _).add_right (Commute.one_right _)

theorem commute_piecewiseOp_of {E X : End} {p : ConfigPoint K P → Prop}
    (h₁ : Commute E (supportProj p)) (h₂ : Commute (E * supportProj p) X)
    (h₃ : Commute X (supportProj p)) : Commute E (piecewiseOp p X) := by
  refine Commute.add_right ?_ (commute_supportProj_not h₁)
  show E * (supportProj p * X) = supportProj p * X * E
  rw [← mul_assoc, h₂.eq, h₁.eq, ← mul_assoc, h₃.eq]

theorem commute_pointAction_supportProj_pair {ψ χ : ConfigPoint K P → ConfigPoint K P}
    {p q : ConfigPoint K P → Prop} (h₁ : ∀ ω, (p (χ ω) ∧ q ω) ↔ (q (ψ ω) ∧ p ω))
    (h₂ : ∀ ω, p (χ ω) ∧ q ω → ψ (χ ω) = χ (ψ ω)) :
    Commute (pointAction ψ * supportProj p) (pointAction χ * supportProj q) := by
  show _ * _ = _ * _
  have e₁ : pointAction ψ * supportProj p * (pointAction χ * supportProj q) =
      pointAction (ψ ∘ χ) * supportProj fun ω => p (χ ω) ∧ q ω := by
    rw [mul_assoc, ← mul_assoc (supportProj p), supportProj_pointAction, mul_assoc,
      supportProj_mul, ← mul_assoc, pointAction_mul]
  have e₂ : pointAction χ * supportProj q * (pointAction ψ * supportProj p) =
      pointAction (χ ∘ ψ) * supportProj fun ω => q (ψ ω) ∧ p ω := by
    rw [mul_assoc, ← mul_assoc (supportProj q), supportProj_pointAction, mul_assoc,
      supportProj_mul, ← mul_assoc, pointAction_mul]
  rw [e₁, e₂, supportProj_congr h₁]
  exact pointAction_supportProj_congr fun ω hω => h₂ ω ((h₁ ω).mpr hω)

end Commutation

section Facts

theorem fixOp_commute_unfixed {c d : Fin K} (h : d ≠ c) :
    Commute (fixOp (P := P) c) (supportProj (Unfixed d)) :=
  commute_pointAction_supportProj_supportProj fun ω => by
    simp only [Unfixed, fixedSet_fix, Finset.mem_insert, h, false_or]

theorem fixOp_commute_isWord (c : Fin K) :
    Commute (fixOp (P := P) c) (supportProj IsWord) :=
  commute_pointAction_supportProj_supportProj fun ω => by simp only [IsWord, isLeft_fix]

theorem classOp_commute_unfixed (d : Fin K) :
    Commute (classOp (K := K) (P := P)) (supportProj (Unfixed d)) :=
  commute_pointAction_supportProj_supportProj fun ω => by simp only [Unfixed, fixedSet_toClass]

theorem fixOp_commute_genVal {c d : Fin K} (h : d ≠ c) (s : Bool) :
    Commute (fixOp (P := P) c) (genVal d s) :=
  commute_pointAction_supportProj_genVal d (fun ω => by simp only [Unfixed, fixedSet_shift])
    (fun ω _ => (shift_fix_of_ne h ω).symm) s

theorem fixOp_isWord_commute_genVal (c d : Fin K) (s : Bool) :
    Commute (fixOp (P := P) c * supportProj IsWord) (genVal d s) := by
  have e : fixOp (P := P) c * supportProj IsWord =
      pointAction (fixPoint c) * supportProj fun ω => Unfixed c ω ∧ IsWord ω := by
    rw [fixOp, mul_assoc, supportProj_mul]
  rw [e]
  exact commute_pointAction_supportProj_genVal d
    (fun ω => by simp only [Unfixed, IsWord, fixedSet_shift, isLeft_shift])
    (fun ω hω => (shift_fix_of_isLeft c d hω.2).symm) s

theorem classOp_unfixed_commute_genVal (d : Fin K) (s : Bool) :
    Commute (classOp (K := K) (P := P) * supportProj (Unfixed d)) (genVal d s) := by
  have e : classOp (K := K) (P := P) * supportProj (Unfixed d) =
      pointAction toClass * supportProj fun ω => IsWord ω ∧ Unfixed d ω := by
    rw [classOp, mul_assoc, supportProj_mul]
  rw [e]
  exact commute_pointAction_supportProj_genVal d
    (fun ω => by simp only [Unfixed, IsWord, fixedSet_shift, isLeft_shift])
    (fun ω hω => (shift_toClass hω.2).symm) s

theorem fixOpFor_commute (μ ν : Option (Fin K)) :
    Commute (fixOpFor (P := P) μ) (fixOpFor ν) := by
  cases μ with
  | none =>
    cases ν with
    | none => exact Commute.refl _
    | some d =>
      exact commute_pointAction_supportProj_pair
        (fun ω => by simp only [IsWord, Unfixed, isLeft_fix, fixedSet_toClass, and_comm])
        (fun ω _ => (fix_toClass d ω).symm)
  | some c =>
    cases ν with
    | none =>
      exact commute_pointAction_supportProj_pair
        (fun ω => by simp only [IsWord, Unfixed, isLeft_fix, fixedSet_toClass, and_comm])
        (fun ω _ => fix_toClass c ω)
    | some d =>
      refine commute_pointAction_supportProj_pair (fun ω => ?_) (fun ω _ => fix_comm c d ω)
      simp only [Unfixed, fixedSet_fix, Finset.mem_insert, not_or]
      constructor
      · rintro ⟨⟨h₁, h₂⟩, h₃⟩
        exact ⟨⟨fun e => h₁ e.symm, h₃⟩, h₂⟩
      · rintro ⟨⟨h₁, h₂⟩, h₃⟩
        exact ⟨⟨fun e => h₁ e.symm, h₃⟩, h₂⟩

end Facts

section Points

def fixedSetOf (u : Finset (Option (Fin K))) : Finset (Fin K) :=
  Finset.univ.filter fun c => some c ∈ u

theorem mem_fixedSetOf {u : Finset (Option (Fin K))} {c : Fin K} :
    c ∈ fixedSetOf u ↔ some c ∈ u := by
  simp [fixedSetOf]

def pointOf (q : ℕ) (u : Finset (Option (Fin K))) : ConfigPoint K P :=
  if none ∈ u then .inr (Quot.mk _ (q, 0, fixedSetOf u)) else .inl (q, 0, fixedSetOf u)

theorem fixedSet_pointOf (q : ℕ) (u : Finset (Option (Fin K))) :
    fixedSet (pointOf (P := P) q u) = fixedSetOf u := by
  unfold pointOf
  split <;> rfl

theorem isLeft_pointOf (q : ℕ) (u : Finset (Option (Fin K))) :
    (pointOf (P := P) q u).isLeft = true ↔ none ∉ u := by
  unfold pointOf
  by_cases h : none ∈ u
  · rw [ite_eq_left h]
    simp [h]
  · rw [ite_eq_right h]
    simp [h]

theorem unfixed_pointOf (q : ℕ) (u : Finset (Option (Fin K))) (c : Fin K) :
    Unfixed c (pointOf (P := P) q u) ↔ some c ∉ u := by
  rw [Unfixed, fixedSet_pointOf, mem_fixedSetOf]

theorem fixPoint_pointOf (q : ℕ) {u : Finset (Option (Fin K))} (c : Fin K) :
    fixPoint c (pointOf (P := P) q u) = pointOf q (insert (some c) u) := by
  have hl : fixedSetOf (insert (some c) u) = insert c (fixedSetOf u) := by
    ext d
    simp [fixedSetOf]
  have hn : none ∈ insert (some c) u ↔ none ∈ u := by simp
  unfold pointOf
  by_cases h : none ∈ u
  · rw [ite_eq_left h, ite_eq_left (hn.mpr h), hl]
    rfl
  · rw [ite_eq_right h, ite_eq_right (mt hn.mp h), hl]
    rfl

theorem toClass_pointOf (q : ℕ) {u : Finset (Option (Fin K))} (h : none ∉ u) :
    toClass (pointOf (P := P) q u) = pointOf q (insert none u) := by
  have hl : fixedSetOf (insert none u) = fixedSetOf u := by
    ext d
    simp [fixedSetOf]
  unfold pointOf
  rw [ite_eq_right h, ite_eq_left (Finset.mem_insert_self _ _), hl]
  rfl

noncomputable def xVec (q : ℕ) (u : Finset (Option (Fin K))) : ModelSpace K P :=
  basisVec (fun _ => 0, pointOf q u)

theorem fixOpFor_xVec_of_notMem (q : ℕ) {u : Finset (Option (Fin K))} {μ : Option (Fin K)}
    (h : μ ∉ u) : fixOpFor μ (xVec (P := P) q u) = xVec q (insert μ u) := by
  cases μ with
  | none =>
    show classOp (basisVec _) = _
    rw [classOp_basisVec, ite_eq_left ((isLeft_pointOf q u).mpr h)]
    exact congrArg (fun ω => basisVec (fun _ => (0 : Fin 3), ω)) (toClass_pointOf q h)
  | some c =>
    show fixOp c (basisVec _) = _
    rw [fixOp_basisVec,
      ite_eq_left (show c ∉ fixedSet (pointOf (P := P) q u) from (unfixed_pointOf q u c).mpr h)]
    exact congrArg (fun ω => basisVec (fun _ => (0 : Fin 3), ω)) (fixPoint_pointOf q c)

theorem fixOpFor_xVec_of_mem (q : ℕ) {u : Finset (Option (Fin K))} {μ : Option (Fin K)}
    (h : μ ∈ u) : fixOpFor μ (xVec (P := P) q u) = 0 := by
  cases μ with
  | none =>
    show classOp (basisVec _) = _
    rw [classOp_basisVec, ite_eq_right]
    exact fun k => ((isLeft_pointOf q u).mp k) h
  | some c =>
    show fixOp c (basisVec _) = _
    rw [fixOp_basisVec, ite_eq_right]
    exact fun k => ((unfixed_pointOf q u c).mp k) h

end Points

section Elements

def coordPred : Fin K ⊕ Fin K → ConfigPoint K P → Prop := Sum.elim Unfixed fun _ => IsWord

def coordOf : Fin K ⊕ Fin K → Fin K := Sum.elim id id

theorem shiftInvariant_coordPred (c : Fin K ⊕ Fin K) : ShiftInvariant (coordPred (P := P) c) := by
  cases c with
  | inl c => exact shiftInvariant_unfixed c
  | inr c => exact shiftInvariant_isWord

theorem h2Unit_val (c : Fin K ⊕ Fin K) (s : Bool) :
    ((h2Unit (P := P) (c, s) : Endˣ) : End) = piecewiseOp (coordPred c) (genVal (coordOf c) s) := by
  cases c with
  | inl c => exact genUnit_val _ (shiftInvariant_unfixed c) c s
  | inr c => exact genUnit_val _ shiftInvariant_isWord c s

theorem h2Unit_inv_val (c : Fin K ⊕ Fin K) (s : Bool) :
    (((h2Unit (P := P) (c, s))⁻¹ : Endˣ) : End) = piecewiseOp (coordPred c)
      (if s then genBlockInv' (coordOf c) else genBlockInv (coordOf c)) := by
  cases c with
  | inl c => exact genUnit_inv_val _ (shiftInvariant_unfixed c) c s
  | inr c => exact genUnit_inv_val _ shiftInvariant_isWord c s

theorem coordPred_pointOf (c : Fin K ⊕ Fin K) (q : ℕ) (u : Finset (Option (Fin K))) :
    coordPred c (pointOf (P := P) q u) ↔ MachineElements.coordClass c ∉ u := by
  cases c with
  | inl c => exact unfixed_pointOf q u c
  | inr c => exact isLeft_pointOf q u

theorem supportProj_xVec_of_pos {p : ConfigPoint K P → Prop} {q : ℕ}
    {u : Finset (Option (Fin K))} (h : p (pointOf q u)) : supportProj p (xVec q u) = xVec q u :=
  supportProj_basisVec_of_pos (i := (fun _ => 0, pointOf q u)) h

theorem supportProj_xVec_of_neg {p : ConfigPoint K P → Prop} {q : ℕ}
    {u : Finset (Option (Fin K))} (h : ¬ p (pointOf q u)) : supportProj p (xVec q u) = 0 :=
  supportProj_basisVec_of_neg (i := (fun _ => 0, pointOf q u)) h

noncomputable def gUnit (x : (Fin K ⊕ Fin K) × Bool) : operatorGroup (K := K) (P := P) :=
  ⟨h2Unit x, h2Unit_mem x⟩

noncomputable def sUnit (μ : Option (Fin K)) : operatorGroup (K := K) (P := P) :=
  ⟨fixUnit μ, fixUnit_mem μ⟩

noncomputable def modelElements : MachineElements K (ModelGroup K P) where
  x q u := vecElt (xVec q u)
  A μ := SemidirectProduct.inr (sUnit μ)
  a c := SemidirectProduct.inr (gUnit (.inl c, false))
  a' c := SemidirectProduct.inr (gUnit (.inl c, true))
  b c := SemidirectProduct.inr (gUnit (.inr c, false))
  b' c := SemidirectProduct.inr (gUnit (.inr c, true))

theorem modelElements_gen (c : Fin K ⊕ Fin K) :
    (modelElements (P := P)).gen c = SemidirectProduct.inr (gUnit (c, false)) := by
  cases c <;> rfl

theorem modelElements_gen' (c : Fin K ⊕ Fin K) :
    (modelElements (P := P)).gen' c = SemidirectProduct.inr (gUnit (c, true)) := by
  cases c <;> rfl

theorem gUnit_commute (x y : (Fin K ⊕ Fin K) × Bool) :
    Commute (SemidirectProduct.inr (gUnit (P := P) x) : ModelGroup K P)
      (SemidirectProduct.inr (gUnit y)) := by
  show _ * _ = _ * _
  rw [← map_mul, ← map_mul]
  exact congrArg _ (Subtype.ext (h2Unit_commute x y))

theorem sUnit_commute (μ ν : Option (Fin K)) :
    Commute (SemidirectProduct.inr (sUnit (P := P) μ) : ModelGroup K P)
      (SemidirectProduct.inr (sUnit ν)) := by
  show _ * _ = _ * _
  rw [← map_mul, ← map_mul]
  refine congrArg _ (Subtype.ext (Units.ext ?_))
  show (1 + fixOpFor μ) * (1 + fixOpFor ν) = (1 + fixOpFor ν) * (1 + fixOpFor μ)
  exact ((Commute.one_left _).add_left ((Commute.one_right _).add_right (fixOpFor_commute μ ν))).eq

theorem fixOpFor_commute_h2Unit {μ : Option (Fin K)} {c : Fin K ⊕ Fin K}
    (h : MachineElements.coordClass c ≠ μ) (s : Bool) :
    Commute (fixOpFor (P := P) μ) ((h2Unit (P := P) (c, s) : Endˣ) : End) := by
  rw [h2Unit_val]
  cases c with
  | inl d =>
    cases μ with
    | none =>
      exact commute_piecewiseOp_of (classOp_commute_unfixed d)
        (classOp_unfixed_commute_genVal d s)
        (genVal_commute_supportProj (shiftInvariant_unfixed d) d s)
    | some c =>
      have hdc : d ≠ c := fun e => h (by rw [e]; rfl)
      exact commute_piecewiseOp_of (fixOp_commute_unfixed hdc)
        (Commute.mul_left (fixOp_commute_genVal hdc s)
          (genVal_commute_supportProj (shiftInvariant_unfixed d) d s).symm)
        (genVal_commute_supportProj (shiftInvariant_unfixed d) d s)
  | inr d =>
    cases μ with
    | none => exact absurd rfl h
    | some c =>
      exact commute_piecewiseOp_of (fixOp_commute_isWord c) (fixOp_isWord_commute_genVal c d s)
        (genVal_commute_supportProj shiftInvariant_isWord d s)

theorem sUnit_commute_gUnit {μ : Option (Fin K)} {c : Fin K ⊕ Fin K}
    (h : MachineElements.coordClass c ≠ μ) (s : Bool) :
    Commute (SemidirectProduct.inr (sUnit (P := P) μ) : ModelGroup K P)
      (SemidirectProduct.inr (gUnit (c, s))) := by
  show _ * _ = _ * _
  rw [← map_mul, ← map_mul]
  refine congrArg _ (Subtype.ext (Units.ext ?_))
  show (1 + fixOpFor μ) * ((h2Unit (c, s) : Endˣ) : End) =
    ((h2Unit (c, s) : Endˣ) : End) * (1 + fixOpFor μ)
  exact ((Commute.one_left _).add_left (fixOpFor_commute_h2Unit h s)).eq

theorem conj_gUnit_xVec (c : Fin K ⊕ Fin K) (s : Bool) (q : ℕ) (u : Finset (Option (Fin K))) :
    MulAut.conj (SemidirectProduct.inr (gUnit (P := P) (c, s)) : ModelGroup K P)
      (vecElt (xVec q u)) =
        vecElt (piecewiseOp (coordPred c) (genVal (coordOf c) s) (xVec q u)) := by
  rw [conj_inr_vecElt]
  show vecElt (((h2Unit (c, s) : Endˣ) : End) _) = _
  rw [h2Unit_val]

theorem conj_sUnit_xVec (μ : Option (Fin K)) (q : ℕ) (u : Finset (Option (Fin K))) :
    MulAut.conj (SemidirectProduct.inr (sUnit (P := P) μ) : ModelGroup K P)
      (vecElt (xVec q u)) = vecElt (xVec q u + fixOpFor μ (xVec q u)) := by
  rw [conj_inr_vecElt]
  rfl

end Elements

end B0127.Groups
