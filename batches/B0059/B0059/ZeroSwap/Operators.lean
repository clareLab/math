module

public import B0059.Basic.ColumnMonomial
public import B0059.Basic.Chars

@[expose] public section

namespace B0059

open Matrix

noncomputable section

structure Anc (d : ℕ) where
  f : ZMod 2
  m : ZMod d
  p : ZMod d
  a1 : ZMod 2
  a2 : ZMod 2
  t : ZMod d
deriving DecidableEq

def ancEquiv (d : ℕ) : Anc d ≃ ZMod 2 × ZMod d × ZMod d × ZMod 2 × ZMod 2 × ZMod d where
  toFun a := (a.f, a.m, a.p, a.a1, a.a2, a.t)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (d : ℕ) [NeZero d] : Fintype (Anc d) := Fintype.ofEquiv _ (ancEquiv d).symm

abbrev Loc (d : ℕ) : Type := Fin (d + 1) × Anc d

abbrev Res (d : ℕ) : Type := ZMod 2 × ZMod 2 × ZMod d

abbrev Bell (d : ℕ) : Type := ZMod d × ZMod d

abbrev Outcome (d : ℕ) : Type := ZMod 2 × ZMod 2 × Bell d × (Bell d × ZMod 2) × ZMod 2

def resAnc {d : ℕ} (u : Res d) : Anc d := ⟨0, 0, 0, u.1, u.2.1, u.2.2⟩

def zeroAnc (d : ℕ) : Anc d := ⟨0, 0, 0, 0, 0, 0⟩

theorem resAnc_injective (d : ℕ) : Function.Injective (resAnc (d := d)) := by
  rintro ⟨u1, u2, k⟩ ⟨v1, v2, l⟩ h
  simp only [resAnc, Anc.mk.injEq] at h
  obtain ⟨-, -, -, h1, h2, h3⟩ := h
  rw [h1, h2, h3]

def flag {d : ℕ} (s : Fin (d + 1)) : ZMod 2 := if s = 0 then 0 else 1

def msg {d : ℕ} (s : Fin (d + 1)) : ZMod d := ((s : ℕ) - 1 : ℕ)

def unmsg {d : ℕ} [NeZero d] (μ : ZMod d) : Fin (d + 1) :=
  ⟨μ.val + 1, Nat.succ_lt_succ (ZMod.val_lt μ)⟩

theorem flag_zero {d : ℕ} : flag (0 : Fin (d + 1)) = 0 := by simp [flag]

theorem flag_of_ne {d : ℕ} {s : Fin (d + 1)} (h : s ≠ 0) : flag s = 1 := by simp [flag, h]

theorem msg_zero {d : ℕ} : msg (0 : Fin (d + 1)) = 0 := by simp [msg]

theorem unmsg_ne_zero {d : ℕ} [NeZero d] (μ : ZMod d) : unmsg μ ≠ 0 :=
  fun h => Nat.succ_ne_zero _ (congrArg Fin.val h)

theorem msg_unmsg {d : ℕ} [NeZero d] (μ : ZMod d) : msg (unmsg μ) = μ := by
  simp [msg, unmsg]

theorem unmsg_msg {d : ℕ} [NeZero d] (s : Fin (d + 1)) (hs : s ≠ 0) : unmsg (msg s) = s := by
  have h1 : 1 ≤ (s : ℕ) := Nat.one_le_iff_ne_zero.mpr fun h => hs (Fin.ext h)
  have h3 := s.isLt
  have h2 : (s : ℕ) - 1 < d := by omega
  apply Fin.ext
  simp only [unmsg, msg, ZMod.val_natCast, Nat.mod_eq_of_lt h2]
  omega

variable {d : ℕ} [NeZero d]

def encodeFlagMap (x : Fin (d + 1) × ZMod 2 × ZMod d) : Fin (d + 1) × ZMod 2 × ZMod d :=
  if x.1 ≠ 0 ∧ x.2.1 = 0 ∧ x.2.2 = 0 then (0, 1, msg x.1)
  else if x.1 = 0 ∧ x.2.1 = 1 then (unmsg x.2.2, 0, 0) else x

theorem zmod2_one_ne_zero : (1 : ZMod 2) ≠ 0 := by decide

theorem zmod2_zero_ne_one : (0 : ZMod 2) ≠ 1 := by decide

theorem encodeFlagMap_input (s : Fin (d + 1)) : encodeFlagMap (s, 0, 0) = (0, flag s, msg s) := by
  by_cases h : s = 0
  · subst h
    simp [encodeFlagMap, flag_zero, msg_zero]
  · simp [encodeFlagMap, h, flag_of_ne h]

theorem encodeFlagMap_decode (μ : ZMod d) :
    encodeFlagMap ((0 : Fin (d + 1)), (1 : ZMod 2), μ) = (unmsg μ, 0, 0) := by
  simp [encodeFlagMap]

theorem encodeFlagMap_involutive : Function.Involutive (encodeFlagMap (d := d)) := by
  rintro ⟨s, f, m⟩
  by_cases h1 : s ≠ 0 ∧ f = 0 ∧ m = 0
  · obtain ⟨hs, rfl, rfl⟩ := h1
    rw [encodeFlagMap_input, flag_of_ne hs, encodeFlagMap_decode, unmsg_msg s hs]
  · by_cases h2 : s = 0 ∧ f = 1
    · obtain ⟨rfl, rfl⟩ := h2
      rw [encodeFlagMap_decode, encodeFlagMap_input, flag_of_ne (unmsg_ne_zero m), msg_unmsg]
    · have e : encodeFlagMap (s, f, m) = (s, f, m) := by
        simp only [encodeFlagMap]
        rw [ite_eq_right h1, ite_eq_right h2]
      rw [e, e]

def encodeFlag : ColumnMonomial (Loc d) (Loc d) :=
  ⟨fun ξ => ((encodeFlagMap (ξ.1, ξ.2.f, ξ.2.m)).1,
    { ξ.2 with
      f := (encodeFlagMap (ξ.1, ξ.2.f, ξ.2.m)).2.1, m := (encodeFlagMap (ξ.1, ξ.2.f, ξ.2.m)).2.2 }),
    fun _ => 1⟩

def parityA (r : ZMod 2) : ColumnMonomial (Loc d) (Loc d) :=
  ⟨fun ξ => (ξ.1, { ξ.2 with a1 := 0 }), fun ξ => if ξ.2.a1 + ξ.2.f = r then 1 else 0⟩

def xorCopyA (r : ZMod 2) : ColumnMonomial (Loc d) (Loc d) :=
  ⟨fun ξ => (ξ.1, { ξ.2 with a2 := ξ.2.a2 + r }), fun _ => 1⟩

def loadMsgA : ColumnMonomial (Loc d) (Loc d) :=
  ⟨fun ξ => if ξ.2.f = 1 ∧ ξ.2.a2 = 0 then (ξ.1, { ξ.2 with m := ξ.2.p, p := ξ.2.m }) else ξ,
    fun _ => 1⟩

def bellMeasureA (x : Bell d) : ColumnMonomial (Loc d) (Loc d) :=
  ⟨fun ξ => if ξ.2.f = 0 ∧ ξ.2.a2 = 1 then ξ else (ξ.1, { ξ.2 with p := 0, t := 0 }),
    fun ξ => if ξ.2.f = 0 ∧ ξ.2.a2 = 1 then (d : ℂ)⁻¹ else bellAmp d x ξ.2.p ξ.2.t⟩

def pauliCorrectA (y : Bell d) : ColumnMonomial (Loc d) (Loc d) :=
  ⟨fun ξ => if ξ.2.f = 0 ∧ ξ.2.a2 = 1 then (ξ.1, { ξ.2 with t := ξ.2.t + y.1 }) else ξ,
    fun ξ => if ξ.2.f = 0 ∧ ξ.2.a2 = 1 then ZMod.stdAddChar (y.2 * ξ.2.t) else 1⟩

def retrieveMsgA : ColumnMonomial (Loc d) (Loc d) :=
  ⟨fun ξ => if ξ.2.f = 0 ∧ ξ.2.a2 = 1 then (ξ.1, { ξ.2 with t := ξ.2.m, m := ξ.2.t }) else ξ,
    fun _ => 1⟩

def hadamardErase (c : ZMod 2) : ColumnMonomial (Loc d) (Loc d) :=
  ⟨fun ξ => (ξ.1, { ξ.2 with f := 0 }), fun ξ => hadAmp c ξ.2.f⟩

def phaseFixA (c : ZMod 2) : ColumnMonomial (Loc d) (Loc d) :=
  ⟨id, fun ξ => ZMod.stdAddChar (c * ξ.2.a2)⟩

def swapFlagA : ColumnMonomial (Loc d) (Loc d) :=
  ⟨fun ξ => (ξ.1, { ξ.2 with f := ξ.2.a2, a2 := ξ.2.f }), fun _ => 1⟩

def xorCopyB (r : ZMod 2) : ColumnMonomial (Loc d) (Loc d) :=
  ⟨fun ξ => (ξ.1, { ξ.2 with a1 := ξ.2.a1 + r }), fun _ => 1⟩

def parityB (r : ZMod 2) : ColumnMonomial (Loc d) (Loc d) :=
  ⟨fun ξ => (ξ.1, { ξ.2 with a2 := 0 }), fun ξ => if ξ.2.a2 + ξ.2.f = r then 1 else 0⟩

def loadMsgB : ColumnMonomial (Loc d) (Loc d) :=
  ⟨fun ξ => if ξ.2.a1 = 0 ∧ ξ.2.f = 1 then (ξ.1, { ξ.2 with m := ξ.2.p, p := ξ.2.m }) else ξ,
    fun _ => 1⟩

def bellMeasureB (y : Bell d) : ColumnMonomial (Loc d) (Loc d) :=
  ⟨fun ξ => if ξ.2.a1 = 0 ∧ ξ.2.f = 1 then (ξ.1, { ξ.2 with p := 0, t := 0 }) else ξ,
    fun ξ => if ξ.2.a1 = 0 ∧ ξ.2.f = 1 then bellAmp d y ξ.2.p ξ.2.t else (d : ℂ)⁻¹⟩

def pauliCorrectB (x : Bell d) : ColumnMonomial (Loc d) (Loc d) :=
  ⟨fun ξ => if ξ.2.a1 = 0 ∧ ξ.2.f = 1 then ξ else (ξ.1, { ξ.2 with t := ξ.2.t + x.1 }),
    fun ξ => if ξ.2.a1 = 0 ∧ ξ.2.f = 1 then 1 else ZMod.stdAddChar (x.2 * ξ.2.t)⟩

def retrieveMsgB : ColumnMonomial (Loc d) (Loc d) :=
  ⟨fun ξ => if ξ.2.a1 = 1 ∧ ξ.2.f = 0 then (ξ.1, { ξ.2 with t := ξ.2.m, m := ξ.2.t }) else ξ,
    fun _ => 1⟩

def phaseFixB (c : ZMod 2) : ColumnMonomial (Loc d) (Loc d) :=
  ⟨id, fun ξ => ZMod.stdAddChar (c * ξ.2.a1)⟩

def swapFlagB : ColumnMonomial (Loc d) (Loc d) :=
  ⟨fun ξ => (ξ.1, { ξ.2 with f := ξ.2.a1, a1 := ξ.2.f }), fun _ => 1⟩

def round1 (r1 : ZMod 2) : ColumnMonomial (Loc d) (Loc d) := (parityA r1).comp encodeFlag

def round2 (r1 r2 : ZMod 2) : ColumnMonomial (Loc d) (Loc d) :=
  (parityB r2).comp ((xorCopyB r1).comp encodeFlag)

def round3 (r2 : ZMod 2) (x : Bell d) : ColumnMonomial (Loc d) (Loc d) :=
  (bellMeasureA x).comp (loadMsgA.comp (xorCopyA r2))

def round4 (x : Bell d) (yc : Bell d × ZMod 2) : ColumnMonomial (Loc d) (Loc d) :=
  (hadamardErase yc.2).comp
    (retrieveMsgB.comp ((pauliCorrectB x).comp ((bellMeasureB yc.1).comp loadMsgB)))

def round5 (yc : Bell d × ZMod 2) (c : ZMod 2) : ColumnMonomial (Loc d) (Loc d) :=
  (encodeFlag.comp swapFlagA).comp
    ((phaseFixA yc.2).comp ((hadamardErase c).comp (retrieveMsgA.comp (pauliCorrectA yc.1))))

def round6 (c : ZMod 2) : ColumnMonomial (Loc d) (Loc d) :=
  (encodeFlag.comp swapFlagB).comp (phaseFixB c)

def krausA (ρ : Outcome d) : ColumnMonomial (Loc d) (Loc d) :=
  (round5 ρ.2.2.2.1 ρ.2.2.2.2).comp ((round3 ρ.2.1 ρ.2.2.1).comp (round1 ρ.1))

def krausB (ρ : Outcome d) : ColumnMonomial (Loc d) (Loc d) :=
  (round6 ρ.2.2.2.2).comp ((round4 ρ.2.2.1 ρ.2.2.2.1).comp (round2 ρ.1 ρ.2.1))

end

end B0059
