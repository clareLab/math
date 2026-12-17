module

public import B0013.RegisterBits
import Mathlib.Data.List.OfFn
import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section

namespace B0013.Register
open Statements Finset

def window (p : Nat → ZMod 2) (s n : Nat) : Word :=
  List.ofFn fun i : Fin s => bit (p (n+i.val))

theorem follows {s : Nat} (pos : 0 < s) (c : Fin s → ZMod 2) (p : Nat → ZMod 2)
    (law : ∀ n, p (n+s) = ∑ i, c i * p (n+i.val)) :
    ∀ n, read (List.ofFn fun i => bit (c i)) (window p s 0) n = bit (p n) := by
  cases s with
  | zero => omega
  | succ k =>
    let taps := List.ofFn fun i => bit (c i)
    have next (n) : advance taps (window p (k+1) n) = window p (k+1) (n+1) := by
      unfold advance taps window
      rw [dot_eq c (fun i => p (n+i.val)), ← law, List.ofFn_succ, List.tail_cons,
        List.ofFn_succ', List.concat_eq_append]
      simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last]
      simp [Nat.add_comm, Nat.add_left_comm]
    have state (n) : (advance taps)^[n] (window p (k+1) 0) = window p (k+1) n := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih, next]
    intro n
    change ((advance taps)^[n] (window p (k+1) 0)).headD false = _
    rw [state, window, List.ofFn_succ]
    simp

theorem generated {F : Type} [Field F] [Algebra (ZMod 2) F] [Fintype F]
    {s : Nat} (pos : 0 < s) (card : Fintype.card F = 2^s)
    (a : F) (probe : F →ₗ[ZMod 2] ZMod 2) :
    ∃ c v : Word, c.length = s ∧ v.length = s ∧
      ∀ n, read c v n = bit (probe (a^n)) := by
  obtain ⟨c, eq⟩ := recurrence a s card
  let p (i : Nat) := probe (a^i)
  refine ⟨List.ofFn (fun i => bit (c i)), window p s 0, by simp, by simp [window],
    follows pos c p ?_⟩
  intro n
  unfold p
  rw [pow_add, eq, mix, mul_sum, map_sum]
  apply sum_congr rfl
  intro i _
  rw [pow_add, mul_smul_comm, map_smul, smul_eq_mul]

theorem realize {s N R : Nat} (pos : 0 < s) (big : 2^R*N < 2^s)
    (I : Finset Nat) (idx : ∀ i ∈ I, i < N) (few : I.card ≤ R) (a : Assignment) :
    ∃ c v : Word, c.length = s ∧ v.length = s ∧ ∀ i ∈ I, read c v i = a i := by
  classical
  let F := GaloisField 2 s
  let : Fintype F := Fintype.ofFinite F
  let := ZMod.algebra F 2
  have card : Fintype.card F = 2^s :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 s pos.ne')
  obtain ⟨z, good⟩ := Powers.exists_independent (F := F) I idx few (big.trans_eq card.symm)
  obtain ⟨probe, values⟩ := Powers.interpolate good (fun i => if a i then 1 else 0)
  obtain ⟨c, v, lc, lv, reads⟩ := generated pos card z probe
  refine ⟨c, v, lc, lv, fun i hi => ?_⟩
  rw [reads, values ⟨i, hi⟩]
  cases a i <;> simp [bit]

end B0013.Register
