import Mathlib
import B0001.Statements.Diagonal
import B0001.Machine.Compile
import B0001.Machine.Decide
import B0001.Machine.BoundedHalting

namespace B0001.Diagonal

open Turing Computability B0001.Statements.PNP B0001.Statements.Diagonal B0001.Univ

theorem dg_prog {f : Word → Bool}
    (M : TM2ComputableInPolyTime (encodingList Bool).encode encodingBoolBool.encode f) :
    ∃ (P : Prog) (q : Polynomial ℕ), ∀ x : Word,
      HaltsWithin P (x.map bitCode) (q.eval x.length) [bitCode (f x)] := by
  obtain ⟨P, cF, -, hP⟩ := compileSpec M.tm Bool Bool bitCode bitCode bitCode_injective
    bitCode_injective M.inputAlphabet M.outputAlphabet
  refine ⟨P, Polynomial.C cF * (M.time + Polynomial.X + 1), fun x => ?_⟩
  have h1 := hP x [f x] (M.time.eval x.length) ⟨M.outputsFun x⟩
  simp_all

theorem dg_getD_halts : ∀ j n : ℕ, (List.replicate j Instr.halt).getD n Instr.halt = Instr.halt
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | j + 1, n + 1 => dg_getD_halts j n

theorem dg_getD_pad : ∀ (P : Prog) (j n : ℕ),
    (P ++ List.replicate j Instr.halt).getD n Instr.halt = P.getD n Instr.halt
  | [], j, n => dg_getD_halts j n
  | _ :: _, _, 0 => rfl
  | _ :: P, j, n + 1 => dg_getD_pad P j n

theorem dg_step_pad (P : Prog) (j : ℕ) : step (P ++ List.replicate j Instr.halt) = step P := by
  funext c
  unfold step
  simp only [dg_getD_pad]

theorem dg_runFor_pad (P : Prog) (j : ℕ) (e : List ℕ) (f : ℕ) :
    runFor (P ++ List.replicate j Instr.halt) e f = runFor P e f := by
  unfold runFor
  rw [dg_step_pad]

theorem dg_halts_pad (P : Prog) (j : ℕ) (e : List ℕ) (f : ℕ) (o : List ℕ) :
    HaltsWithin (P ++ List.replicate j Instr.halt) e f o ↔ HaltsWithin P e f o := by
  unfold HaltsWithin
  rw [dg_runFor_pad]

theorem dg_toWord_pad (P : Prog) (j : ℕ) :
    (toWord (P ++ List.replicate j Instr.halt)).length = (toWord P).length + j := by
  have e : toWord (P ++ List.replicate j Instr.halt) =
      toWord P ++ toWord (List.replicate j Instr.halt) := by
    simp only [toWord, List.flatMap_append]
  rw [e, List.length_append, uc_toWord_replicate]

theorem dg_codes {f : Word → Bool}
    (M : TM2ComputableInPolyTime (encodingList Bool).encode encodingBoolBool.encode f) :
    ∃ (q : Polynomial ℕ) (L : ℕ), ∀ n : ℕ, L ≤ n →
      ∃ c : Word, c.length = n ∧ B0001.Statements.LevinReduction.Runs1 c q (fun x => [f x]) := by
  obtain ⟨P, q, hP⟩ := dg_prog M
  refine ⟨q, (toWord P).length, fun n hn =>
    ⟨toWord (P ++ List.replicate (n - (toWord P).length) Instr.halt), ?_, fun x => ?_⟩⟩
  · rw [dg_toWord_pad]
    omega
  · have h : HaltsWithin
        (ofWord (toWord (P ++ List.replicate (n - (toWord P).length) Instr.halt)))
        (x.map bitCode) (q.eval x.length) [bitCode (f x)] := by
      rw [ofWord_toWord]
      exact (dg_halts_pad P _ _ _ _).2 (hP x)
    exact (haltsWithin_iff _ _ _ _).2 h

theorem dg_exists_le_two_pow (A K N : ℕ) : ∃ n : ℕ, N ≤ n ∧ A * (n + 1) ^ K ≤ 2 ^ n := by
  obtain ⟨t, ht⟩ : ∃ t, t = A + 2 * K + N := ⟨_, rfl⟩
  have h1 : t + 1 ≤ 2 ^ t := Nat.lt_two_pow_self
  have h2 : (t + 1) * (t + 1) ≤ 2 ^ (2 * t) := by
    rw [two_mul, pow_add]
    exact Nat.mul_le_mul h1 h1
  have h3 : t * (2 * K) ≤ t * t := Nat.mul_le_mul_left t (by omega)
  have h4 : (t + 1) * (t + 1) = t * t + 2 * t + 1 := by ring
  have h5 : 2 * t * K = t * (2 * K) := by ring
  refine ⟨2 ^ (2 * t) - 1, by omega, ?_⟩
  have h6 : 2 ^ (2 * t) - 1 + 1 = 2 ^ (2 * t) := by omega
  rw [h6, ← pow_mul]
  calc A * 2 ^ (2 * t * K) ≤ 2 ^ A * 2 ^ (2 * t * K) :=
        Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ = 2 ^ (A + 2 * t * K) := (pow_add 2 A (2 * t * K)).symm
    _ ≤ 2 ^ (2 ^ (2 * t) - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem dg_diag {c : Word} {q : Polynomial ℕ} {f : Word → Bool}
    (hc : B0001.Statements.LevinReduction.Runs1 c q (fun x => [f x]))
    (hq : q.eval c.length ≤ 2 ^ c.length) : SelfAccepts c ↔ f c = true := by
  have h1 : Statements.Stack.HaltsWithin (Statements.Stack.ofWord c)
      (c.map Statements.Stack.bitCode) (2 ^ c.length) [Statements.Stack.bitCode (f c)] :=
    B0001.BoundedHalting.bh_halts_mono (hc c) hq
  constructor
  · intro h
    exact (List.cons.inj (B0001.BoundedHalting.bh_bits_one [f c]
      (B0001.BoundedHalting.bh_halts_unique h1 h))).1
  aesop

theorem dg_wrong {c : Word} {q : Polynomial ℕ} {f : Word → Bool}
    (hc : B0001.Statements.LevinReduction.Runs1 c q (fun x => [f x]))
    (hq : q.eval c.length ≤ 2 ^ c.length) : ¬ (f c = true ↔ diagLang c) := by
  intro h
  have h1 : SelfAccepts c ↔ ¬ SelfAccepts c := (dg_diag hc hq).trans h
  exact iff_not_self h1

theorem diagErrsInfinitelyOften : B0001.Statements.Diagonal.DiagErrsInfinitelyOften := by
  rintro f ⟨M⟩ N
  obtain ⟨q, L, hc⟩ := dg_codes M
  obtain ⟨n, hn, hq⟩ := dg_exists_le_two_pow (q.eval 1) q.natDegree (N + L)
  obtain ⟨c, hcl, hcd⟩ := hc n (by omega)
  refine ⟨c, by omega, dg_wrong hcd ?_⟩
  rw [hcl]
  exact (ud_poly_le q n).trans hq

theorem diagLangNotInP : B0001.Statements.Diagonal.DiagLangNotInP := by
  rintro ⟨f, hf, hdec⟩
  obtain ⟨p, -, hp⟩ := diagErrsInfinitelyOften f hf 0
  exact hp (hdec p)

end B0001.Diagonal
