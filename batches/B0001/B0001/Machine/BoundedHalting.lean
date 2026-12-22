import Mathlib
import B0001.Statements.LevinReduction
import B0001.Machine.StackEq

namespace B0001.BoundedHalting

open B0001.Statements.PNP B0001.Statements.LevinReduction

def bhInst (p x : Word) (t : ℕ) : Word :=
  tagWord t (tagWord p.length (p ++ x))

open B0001.Statements.Stack in
noncomputable def bhVerify (zw : Word × Word) : Bool := by
  classical
  exact decide (zw.2.length ≤ zw.1.length ∧ ∃ (p x : Word) (t : ℕ), zw.1 = bhInst p x t ∧
    HaltsWithin (ofWord p) (pairCode x zw.2) t [bitCode true])

theorem bh_decide_iff {p : Prop} (inst : Decidable p) : @decide p inst = true ↔ p :=
  ⟨of_decide_eq_true, decide_eq_true⟩

theorem bh_tagWord_eq (n : ℕ) (y : Word) : tagWord n y = B0001.Univ.wNum n ++ y := by
  simp [tagWord, B0001.Univ.wNum]

theorem bh_rNum_tagWord (n : ℕ) (y : Word) : B0001.Univ.rNum (tagWord n y) = (n, y) := by
  rw [bh_tagWord_eq, B0001.Univ.rNum_wNum]

theorem bh_tagWord_inj {n m : ℕ} {y y' : Word} (h : tagWord n y = tagWord m y') :
    n = m ∧ y = y' := by
  have h' := congrArg B0001.Univ.rNum h
  rw [bh_rNum_tagWord, bh_rNum_tagWord] at h'
  exact ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩

theorem bh_progInst_inj {p x p' x' : Word} {t t' : ℕ} (h : bhInst p x t = bhInst p' x' t') :
    p = p' ∧ x = x' ∧ t = t' := by
  unfold bhInst at h
  obtain ⟨ht, h1⟩ := bh_tagWord_inj h
  obtain ⟨hl, h2⟩ := bh_tagWord_inj h1
  exact ⟨List.append_inj_left h2 hl, List.append_inj_right h2 hl, ht⟩

theorem bh_progInst_length (p x : Word) (t : ℕ) :
    (bhInst p x t).length = t + p.length + p.length + x.length + 2 := by
  simp only [bhInst, tagWord, List.length_append, List.length_replicate, List.length_cons]
  omega

theorem bh_progVerify_iff (z w : Word) :
    bhVerify (z, w) = true ↔ w.length ≤ z.length ∧ ∃ (p x : Word) (t : ℕ),
      z = bhInst p x t ∧
        B0001.Statements.Stack.HaltsWithin (B0001.Statements.Stack.ofWord p) (pairCode x w) t
          [B0001.Statements.Stack.bitCode true] := by
  unfold bhVerify
  exact bh_decide_iff _

theorem bh_progVerify_inst (p x w : Word) (t : ℕ) :
    bhVerify (bhInst p x t, w) = true ↔ w.length ≤ (bhInst p x t).length ∧
      B0001.Statements.Stack.HaltsWithin (B0001.Statements.Stack.ofWord p) (pairCode x w) t
        [B0001.Statements.Stack.bitCode true] := by
  rw [bh_progVerify_iff]
  constructor
  · rintro ⟨hl, p', x', t', he, hh⟩
    obtain ⟨rfl, rfl, rfl⟩ := bh_progInst_inj he
    exact ⟨hl, hh⟩
  grind

theorem bh_halts_mono {p : Word} {e : List ℕ} {f g : ℕ} {o : List ℕ}
    (h : B0001.Statements.Stack.HaltsWithin (B0001.Statements.Stack.ofWord p) e f o) (hfg : f ≤ g) :
    B0001.Statements.Stack.HaltsWithin (B0001.Statements.Stack.ofWord p) e g o :=
  (B0001.Univ.haltsWithin_iff p e g o).2 (((B0001.Univ.haltsWithin_iff p e f o).1 h).mono hfg)

theorem bh_halts_unique {p : Word} {e : List ℕ} {f g : ℕ} {o o' : List ℕ}
    (h : Statements.Stack.HaltsWithin (Statements.Stack.ofWord p) e f o)
    (h' : Statements.Stack.HaltsWithin (Statements.Stack.ofWord p) e g o') : o = o' := by
  have h1 := (B0001.Univ.haltsWithin_iff p e (max f g) o).1 (bh_halts_mono h (le_max_left f g))
  have h2 := (B0001.Univ.haltsWithin_iff p e (max f g) o').1 (bh_halts_mono h' (le_max_right f g))
  exact h1.2.symm.trans h2.2

theorem bh_bits_one : ∀ y : Word,
    y.map B0001.Statements.Stack.bitCode = [B0001.Statements.Stack.bitCode true] → y = [true]
  | [], h => by simp at h
  | [false], h => by simp [B0001.Statements.Stack.bitCode] at h
  | [true], _ => rfl
  | _ :: _ :: _, h => by simp at h

end B0001.BoundedHalting
