module

public import B0127.Groups.MachineSpace
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.NoncommRing

@[expose] public section

namespace B0127.Groups

open Machines Function

variable {K : ℕ} {P : Program}

local notation "End" => Module.End (ZMod 2) (ModelSpace K P)

theorem two_eq_zero_zmod : (2 : ZMod 2) = 0 := by decide

theorem endo_add_self (f : End) : f + f = 0 := by
  rw [← two_smul (ZMod 2) f, two_eq_zero_zmod, zero_smul]

theorem vec_add_self (v : ModelSpace K P) : v + v = 0 := by
  rw [← two_smul (ZMod 2) v, two_eq_zero_zmod, zero_smul]

theorem coordAction_zero (c : Fin K) : coordAction (P := P) c 0 = 0 := by
  refine endo_ext fun i => ?_
  rw [coordAction_basisVec]
  simp

theorem coordAction_commute_pointAction (c : Fin K) (M : Matrix (Fin 3) (Fin 3) (ZMod 2))
    (ψ : ConfigPoint K P → ConfigPoint K P) : Commute (coordAction c M) (pointAction ψ) :=
  coordAction_pointAction c M ψ

theorem coordAction_commute_supportProj (c : Fin K) (M : Matrix (Fin 3) (Fin 3) (ZMod 2))
    (p : ConfigPoint K P → Prop) : Commute (coordAction c M) (supportProj p) :=
  coordAction_supportProj c M p

noncomputable def blockOp (c : Fin K) (A B : Matrix (Fin 3) (Fin 3) (ZMod 2)) : End :=
  coordAction c A + pointAction (shift c) * coordAction c B

theorem blockOp_mul (c : Fin K) (A B C D : Matrix (Fin 3) (Fin 3) (ZMod 2)) :
    blockOp (P := P) c A B * blockOp c C D = coordAction c (A * C) +
      pointAction (shift c) * coordAction c (B * C + A * D) +
      pointAction (shift c) * pointAction (shift c) * coordAction c (B * D) := by
  have hA := (coordAction_commute_pointAction (P := P) c A (shift c)).eq
  have hB := (coordAction_commute_pointAction (P := P) c B (shift c)).eq
  unfold blockOp
  rw [coordAction_add, coordAction_mul c A C, coordAction_mul c B C, coordAction_mul c A D,
    coordAction_mul c B D]
  set T := pointAction (P := P) (shift c)
  set a := coordAction (P := P) c A
  set b := coordAction (P := P) c B
  set x := coordAction (P := P) c C
  set y := coordAction (P := P) c D
  calc (a + T * b) * (x + T * y) = a * x + (a * T) * y + T * b * x + T * (b * T) * y := by
        noncomm_ring
    _ = a * x + T * (b * x + a * y) + T * T * (b * y) := by
        rw [hA, hB]
        noncomm_ring

theorem blockOp_mul_of_eq_zero (c : Fin K) {A B C D : Matrix (Fin 3) (Fin 3) (ZMod 2)}
    (h : B * D = 0) :
    blockOp (P := P) c A B * blockOp c C D = blockOp c (A * C) (B * C + A * D) := by
  rw [blockOp_mul, h, coordAction_zero, mul_zero, add_zero, blockOp]

theorem blockOp_comm_of_eq (c : Fin K) {A B C D : Matrix (Fin 3) (Fin 3) (ZMod 2)}
    (h₁ : A * C = C * A) (h₂ : B * C + A * D = D * A + C * B) (h₃ : B * D = D * B) :
    Commute (blockOp (P := P) c A B) (blockOp c C D) := by
  show _ * _ = _ * _
  rw [blockOp_mul, blockOp_mul, h₁, h₂, h₃, add_comm (D * A)]

theorem blockOp_one (c : Fin K) : blockOp (P := P) c 1 0 = 1 := by
  rw [blockOp, coordAction_zero, mul_zero, add_zero, coordAction_one]

theorem blockOp_add (c : Fin K) (A B C D : Matrix (Fin 3) (Fin 3) (ZMod 2)) :
    blockOp (P := P) c A B + blockOp c C D = blockOp c (A + C) (B + D) := by
  simp only [blockOp, coordAction_add, mul_add]
  abel

theorem commute_pointAction_shift (c d : Fin K) :
    Commute (pointAction (P := P) (shift c)) (pointAction (shift d)) := by
  show _ * _ = _ * _
  rw [pointAction_mul, pointAction_mul]
  exact congrArg pointAction (funext fun ω => shift_comm c d ω)

theorem blockOp_comm_of_ne {c d : Fin K} (h : c ≠ d) (A B C D : Matrix (Fin 3) (Fin 3) (ZMod 2)) :
    Commute (blockOp (P := P) c A B) (blockOp d C D) := by
  have e₁ : ∀ M N, Commute (coordAction (P := P) c M) (coordAction d N) :=
    fun M N => coordAction_comm h M N
  have e₂ : ∀ (e f : Fin K) M, Commute (coordAction (P := P) e M) (pointAction (shift f)) :=
    fun e f M => coordAction_commute_pointAction e M _
  unfold blockOp
  exact Commute.add_left (Commute.add_right (e₁ A C) ((e₂ c d A).mul_right (e₁ A D)))
    (Commute.add_right (((e₂ d c C).symm).mul_left (e₁ B C))
      (Commute.mul_left ((commute_pointAction_shift c d).mul_right (e₂ d c D).symm)
        ((e₂ c d B).mul_right (e₁ B D))))

def Unfixed (c : Fin K) : ConfigPoint K P → Prop := fun ω => c ∉ fixedSet ω

def IsWord : ConfigPoint K P → Prop := fun ω => ω.isLeft = true

theorem supportProj_commute_pointAction {p : ConfigPoint K P → Prop}
    {ψ : ConfigPoint K P → ConfigPoint K P} (h : ∀ ω, p (ψ ω) ↔ p ω) :
    Commute (supportProj p) (pointAction ψ) := by
  show _ * _ = _ * _
  rw [supportProj_pointAction, supportProj_congr h]

theorem supportProj_unfixed_shift (c d : Fin K) :
    Commute (supportProj (Unfixed d)) (pointAction (shift (P := P) c)) :=
  supportProj_commute_pointAction fun ω => by simp only [Unfixed, fixedSet_shift]

theorem supportProj_isWord_shift (c : Fin K) :
    Commute (supportProj IsWord) (pointAction (shift (P := P) c)) :=
  supportProj_commute_pointAction fun ω => by simp only [IsWord, isLeft_shift]

theorem blockOp_commute_supportProj (c : Fin K) (A B : Matrix (Fin 3) (Fin 3) (ZMod 2))
    {p : ConfigPoint K P → Prop} (hp : Commute (supportProj p) (pointAction (shift (P := P) c))) :
    Commute (blockOp c A B) (supportProj p) :=
  Commute.add_left (coordAction_commute_supportProj c A p)
    (Commute.mul_left hp.symm (coordAction_commute_supportProj c B p))

theorem supportProj_idem (p : ConfigPoint K P → Prop) :
    supportProj p * supportProj p = supportProj p := by
  rw [supportProj_mul]
  exact supportProj_congr fun ω => and_self_iff

theorem supportProj_commute (p q : ConfigPoint K P → Prop) :
    Commute (supportProj p) (supportProj q) := by
  show _ * _ = _ * _
  rw [supportProj_mul, supportProj_mul]
  exact supportProj_congr fun ω => and_comm

theorem supportProj_mul_not (p : ConfigPoint K P → Prop) :
    supportProj p * supportProj (fun ω => ¬ p ω) = 0 := by
  rw [supportProj_mul, ← supportProj_false]
  exact supportProj_congr fun ω => ⟨fun h => h.2 h.1, fun h => h.elim⟩

theorem supportProj_not_mul (p : ConfigPoint K P → Prop) :
    supportProj (fun ω => ¬ p ω) * supportProj p = 0 := by
  rw [← (supportProj_commute p _).eq, supportProj_mul_not]

theorem commute_supportProj_not {X : End} {p : ConfigPoint K P → Prop}
    (h : Commute X (supportProj p)) : Commute X (supportProj fun ω => ¬ p ω) := by
  have e : supportProj (fun ω => ¬ p ω) = 1 + supportProj p := by
    rw [← supportProj_add_not p, add_comm (supportProj p), add_assoc, endo_add_self,
      add_zero]
  rw [e]
  exact Commute.add_right (Commute.one_right X) h

noncomputable def piecewiseOp (p : ConfigPoint K P → Prop) (X : End) : End :=
  supportProj p * X + supportProj fun ω => ¬ p ω

theorem piecewiseOp_mul {p : ConfigPoint K P → Prop} {X : End}
    (hX : Commute X (supportProj p)) (Y : End) :
    piecewiseOp p X * piecewiseOp p Y = piecewiseOp p (X * Y) := by
  have hX' := commute_supportProj_not hX
  have e₁ : supportProj p * X * (supportProj p * Y) = supportProj p * (X * Y) := by
    rw [mul_assoc, ← mul_assoc X, hX.eq, ← mul_assoc, ← mul_assoc, supportProj_idem, mul_assoc]
  have e₂ : supportProj p * X * supportProj (fun ω => ¬ p ω) = 0 := by
    rw [mul_assoc, hX'.eq, ← mul_assoc, supportProj_mul_not, zero_mul]
  have e₃ : supportProj (fun ω => ¬ p ω) * (supportProj p * Y) = 0 := by
    rw [← mul_assoc, supportProj_not_mul, zero_mul]
  simp only [piecewiseOp, mul_add, add_mul]
  rw [e₁, e₂, e₃, supportProj_idem, add_zero, zero_add]

theorem piecewiseOp_one (p : ConfigPoint K P → Prop) : piecewiseOp p 1 = 1 := by
  rw [piecewiseOp, mul_one, supportProj_add_not]

theorem piecewiseOp_commute {p q : ConfigPoint K P → Prop} {X Y : End}
    (hXY : Commute X Y) (hXq : Commute X (supportProj q)) (hYp : Commute Y (supportProj p)) :
    Commute (piecewiseOp p X) (piecewiseOp q Y) := by
  have hXq' := commute_supportProj_not hXq
  have hYp' := commute_supportProj_not hYp
  unfold piecewiseOp
  refine Commute.add_left (Commute.add_right ?_ ?_) (Commute.add_right ?_ ?_)
  · exact Commute.mul_left (Commute.mul_right (supportProj_commute p q) hYp.symm)
      (Commute.mul_right hXq hXY)
  · exact Commute.mul_left (supportProj_commute _ _) (commute_supportProj_not hXq)
  · exact Commute.mul_right (supportProj_commute _ _) hYp'.symm
  · exact supportProj_commute _ _

theorem piecewiseOp_apply_of_pos {p : ConfigPoint K P → Prop} {X : End}
    (hX : Commute X (supportProj p)) {v : ModelSpace K P}
    (hv : supportProj p v = v) : piecewiseOp p X v = X v := by
  have k₁ : supportProj p (X v) = X v := by
    rw [← mul_apply_eq_comp, ← hX.eq, mul_apply_eq_comp, hv]
  have k₂ : supportProj (fun ω => ¬ p ω) v = 0 := by
    rw [← hv, ← mul_apply_eq_comp, supportProj_not_mul, LinearMap.zero_apply]
  rw [piecewiseOp, LinearMap.add_apply, mul_apply_eq_comp, k₁, k₂, add_zero]

theorem piecewiseOp_apply_of_neg {p : ConfigPoint K P → Prop} {X : End}
    (hX : Commute X (supportProj p)) {v : ModelSpace K P}
    (hv : supportProj p v = 0) : piecewiseOp p X v = v := by
  have k₁ : supportProj p (X v) = 0 := by
    rw [← mul_apply_eq_comp, ← hX.eq, mul_apply_eq_comp, hv, map_zero]
  have k₂ : supportProj (fun ω => ¬ p ω) v = v := by
    have h := congrArg (fun f : End => f v) (supportProj_add_not p)
    simp only [LinearMap.add_apply, hv, zero_add, one_apply_eq_self] at h
    exact h
  rw [piecewiseOp, LinearMap.add_apply, mul_apply_eq_comp, k₁, k₂, zero_add]

def matA : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![1, 1, 1; 1, 1, 0; 1, 0, 0]

def matT : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![1, 0, 0; 0, 0, 0; 0, 0, 0]

def matAInv : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![0, 0, 1; 0, 1, 1; 1, 1, 0]

def matAInvT : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![0, 0, 0; 0, 0, 0; 0, 0, 1]

def matBInv : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![0, 1, 0; 1, 1, 1; 0, 1, 1]

def matBInvT : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![0, 0, 0; 0, 1, 0; 0, 0, 0]

theorem matA_mul_matAInv : matA * matAInv = 1 := by decide

theorem matAInv_mul_matA : matAInv * matA = 1 := by decide

theorem matA_cross : matT * matAInv + matA * matAInvT = 0 := by decide

theorem matAInv_cross : matAInvT * matA + matAInv * matT = 0 := by decide

theorem matT_mul_matAInvT : matT * matAInvT = 0 := by decide

theorem matAInvT_mul_matT : matAInvT * matT = 0 := by decide

theorem matB_mul_matBInv : (matA + 1) * matBInv = 1 := by decide

theorem matBInv_mul_matB : matBInv * (matA + 1) = 1 := by decide

theorem matB_cross : matT * matBInv + (matA + 1) * matBInvT = 0 := by decide

theorem matBInv_cross : matBInvT * (matA + 1) + matBInv * matT = 0 := by decide

theorem matT_mul_matBInvT : matT * matBInvT = 0 := by decide

theorem matBInvT_mul_matT : matBInvT * matT = 0 := by decide

theorem matA_comm_matB : matA * (matA + 1) = (matA + 1) * matA := by decide

theorem matA_cross_comm :
    matT * (matA + 1) + matA * matT = matT * matA + (matA + 1) * matT := by
  decide

theorem star_const_col (j : Fin 3) : (1 + matA + matAInv + matBInv) j 0 = 0 := by
  revert j
  decide

theorem star_shift_sum : matT + matAInvT + matBInvT = 1 := by decide

noncomputable def genBlock (c : Fin K) : End := blockOp (P := P) c matA matT

noncomputable def genBlockInv (c : Fin K) : End := blockOp (P := P) c matAInv matAInvT

noncomputable def genBlockInv' (c : Fin K) : End := blockOp (P := P) c matBInv matBInvT

theorem genBlock_mul_inv (c : Fin K) : genBlock (P := P) c * genBlockInv c = 1 := by
  rw [genBlock, genBlockInv, blockOp_mul_of_eq_zero c matT_mul_matAInvT, matA_mul_matAInv,
    matA_cross, blockOp_one]

theorem genBlockInv_mul (c : Fin K) : genBlockInv (P := P) c * genBlock c = 1 := by
  rw [genBlock, genBlockInv, blockOp_mul_of_eq_zero c matAInvT_mul_matT, matAInv_mul_matA,
    matAInv_cross, blockOp_one]

theorem genBlock'_eq (c : Fin K) :
    genBlock (P := P) c + 1 = blockOp c (matA + 1) matT := by
  rw [genBlock, ← blockOp_one (P := P) c, blockOp_add, add_zero]

theorem genBlock'_mul_inv (c : Fin K) : (genBlock (P := P) c + 1) * genBlockInv' c = 1 := by
  rw [genBlock'_eq, genBlockInv', blockOp_mul_of_eq_zero c matT_mul_matBInvT, matB_mul_matBInv,
    matB_cross, blockOp_one]

theorem genBlockInv'_mul (c : Fin K) : genBlockInv' (P := P) c * (genBlock c + 1) = 1 := by
  rw [genBlock'_eq, genBlockInv', blockOp_mul_of_eq_zero c matBInvT_mul_matT, matBInv_mul_matB,
    matBInv_cross, blockOp_one]

end B0127.Groups
