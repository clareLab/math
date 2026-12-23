module

public import B0047.Quantum.States
public import B0067.Realisation.Data
public import Mathlib.Algebra.Module.ZMod

@[expose] public section

namespace B0067

open Matrix B0047

def outerCode (j : Fin 9) (y : Fin 4 → ZMod 3) : Prop := (j = 0 → ghzCode y) ∧ (j ≠ 0 → mdsCode y)

instance decOuterCode (j : Fin 9) : DecidablePred (outerCode j) := fun y =>
  haveI := decGhz (n := 4) (q := 3) y
  haveI := decMds y
  inferInstanceAs (Decidable ((j = 0 → ghzCode y) ∧ (j ≠ 0 → mdsCode y)))

theorem outerCode_zero (j : Fin 9) : outerCode j 0 :=
  ⟨fun _ => ghzCode_zero, fun _ => mdsCode_zero⟩

theorem outerCode_sub (j : Fin 9) {y z : Fin 4 → ZMod 3} (hy : outerCode j y)
    (hz : outerCode j z) : outerCode j (y - z) :=
  ⟨fun h => ghzCode_sub (hy.1 h) (hz.1 h), fun h => mdsCode_sub_all _ _ (hy.2 h) (hz.2 h)⟩

abbrev BlockRegister (E : Type) : Type := (Fin 9 × Fin 4) ⊕ ((Fin 10 × Fin 3) ⊕ E)

abbrev Register : Type := (Fin 9 × BlockRegister Empty) ⊕ BlockRegister Party5

instance decEqRegister : DecidableEq Register :=
  @instDecidableEqSum _ _ inferInstance inferInstance

def blockPlace {E : Type} (e₀ : E → Party5) : BlockRegister E → Party5 :=
  Sum.elim (fun r => outerParty r.1 r.2) (innerPlace e₀)

def place : Register → Party5 :=
  Sum.elim (fun r => blockPlace Empty.elim r.2) (blockPlace id)

def BlockCode {E : Type} [Fintype E] {k : ℕ} (G : Matrix (Fin k) (Fin 10 ⊕ E) (ZMod 3))
    (y : BlockRegister E → ZMod 3) : Prop :=
  (∀ j, outerCode j fun s => y (.inl (j, s))) ∧ PreimageCode (IsCodeword G) fun c => y (.inr c)

instance decBlockCode {E : Type} [Fintype E] [DecidableEq E] {k : ℕ}
    (G : Matrix (Fin k) (Fin 10 ⊕ E) (ZMod 3)) : DecidablePred (BlockCode G) := fun y =>
  inferInstanceAs (Decidable
    ((∀ j, outerCode j fun s => y (.inl (j, s))) ∧ PreimageCode (IsCodeword G) fun c => y (.inr c)))

theorem blockCode_zero {E : Type} [Fintype E] {k : ℕ} (G : Matrix (Fin k) (Fin 10 ⊕ E) (ZMod 3)) :
    BlockCode G 0 :=
  ⟨fun j => outerCode_zero j, preimageCode_zero (isCodeword_zero G)⟩

theorem blockCode_sub {E : Type} [Fintype E] {k : ℕ} (G : Matrix (Fin k) (Fin 10 ⊕ E) (ZMod 3))
    {y z : BlockRegister E → ZMod 3} (hy : BlockCode G y) (hz : BlockCode G z) :
    BlockCode G (y - z) :=
  ⟨fun j => outerCode_sub j (hy.1 j) (hz.1 j),
    preimageCode_sub (fun _ _ => isCodeword_sub G) hy.2 hz.2⟩

def RegisterCode (x : Register → ZMod 3) : Prop :=
  (∀ c, BlockCode generatorBlock fun y => x (.inl (c, y))) ∧
    BlockCode generatorLast fun y => x (.inr y)

instance decRegisterCode : DecidablePred RegisterCode := fun x =>
  inferInstanceAs (Decidable
    ((∀ c, BlockCode generatorBlock fun y => x (.inl (c, y))) ∧
      BlockCode generatorLast fun y => x (.inr y)))

theorem registerCode_zero : RegisterCode 0 :=
  ⟨fun _ => blockCode_zero generatorBlock, blockCode_zero generatorLast⟩

theorem registerCode_sub (x y : Register → ZMod 3) (hx : RegisterCode x) (hy : RegisterCode y) :
    RegisterCode (x - y) :=
  ⟨fun c => blockCode_sub generatorBlock (hx.1 c) (hy.1 c),
    blockCode_sub generatorLast hx.2 hy.2⟩

def codeSubgroup : AddSubgroup (Register → ZMod 3) where
  carrier := {x | RegisterCode x}
  add_mem' {a b} ha hb := by
    have h := registerCode_sub a (0 - b) ha (registerCode_sub 0 b registerCode_zero hb)
    simpa using h
  zero_mem' := registerCode_zero
  neg_mem' {a} ha := by
    have h := registerCode_sub 0 a registerCode_zero ha
    simpa using h

def code : Submodule (ZMod 3) (Register → ZMod 3) := AddSubgroup.toZModSubmodule 3 codeSubgroup

theorem card_register : Fintype.card Register = 666 := by
  simp only [Register, BlockRegister, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_empty]
  rfl

end B0067
