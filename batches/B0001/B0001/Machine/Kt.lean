import B0001.Machine.Spec
import B0001.Statements.Levin
import B0001.Statements.Kt
import B0001.Machine.Decide
import B0001.Search.ToDecision
import B0001.Machine.Compile

noncomputable section

namespace B0001.Univ

open Turing B0001.FragLib

def ProgComplete (U : B0001.Statements.Levin.BinTM) : Prop :=
  ∃ c d : ℕ, ∀ (p x : List Bool) (f : ℕ) (o : List ℕ),
    HaltsWithin (ofWord p) (x.map bitCode) f o →
    B0001.Statements.Levin.satVerify (x, decodeBits o) = true →
    ∃ (y : List Bool) (T : ℕ), T ≤ c * 2 ^ (d * p.length) * (f + x.length + 1) ^ d ∧
      U.Outputs x y T

theorem uz_two_pow_log (n : ℕ) : 2 ^ (Nat.log 2 n + 1) ≤ 2 * n + 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have := Nat.pow_log_le_self 2 (Nat.pos_iff_ne_zero.1 hn)
    omega

theorem uz_succ_le_two_pow_log (n : ℕ) : n + 1 ≤ 2 ^ (Nat.log 2 n + 1) :=
  Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) n)

theorem uz_pow_le (n c k : ℕ) (hk : k ≤ c * (Nat.log 2 n + 1)) :
    2 ^ k ≤ (2 * n + 2) ^ c := by
  calc 2 ^ k ≤ 2 ^ (c * (Nat.log 2 n + 1)) := Nat.pow_le_pow_right (by norm_num) hk
    _ = (2 ^ (Nat.log 2 n + 1)) ^ c := by rw [← pow_mul, mul_comm]
    _ ≤ (2 * n + 2) ^ c := Nat.pow_le_pow_left (uz_two_pow_log n) c

theorem uz_time_le (c₀ d₀ c n lp s : ℕ) (h : lp + s ≤ c * (Nat.log 2 n + 1)) :
    c₀ * 2 ^ (d₀ * lp) * (2 ^ s + n + 1) ^ d₀ ≤
      c₀ * (2 * n + 2) ^ (c * d₀ + (c + 2) * d₀) := by
  have h1 : 2 ^ (d₀ * lp) ≤ (2 * n + 2) ^ (c * d₀) := by
    have : 2 ^ lp ≤ (2 * n + 2) ^ c := uz_pow_le n c lp (by omega)
    calc 2 ^ (d₀ * lp) = (2 ^ lp) ^ d₀ := by rw [← pow_mul, mul_comm]
      _ ≤ ((2 * n + 2) ^ c) ^ d₀ := Nat.pow_le_pow_left this d₀
      _ = (2 * n + 2) ^ (c * d₀) := by rw [← pow_mul]
  have h2 : 2 ^ s ≤ (2 * n + 2) ^ c := uz_pow_le n c s (by omega)
  have h3 : 2 ^ s + n + 1 ≤ (2 * n + 2) ^ (c + 2) := by
    have hm1 : 1 ≤ 2 * n + 2 := by omega
    have e1 : (2 * n + 2) ^ c ≤ (2 * n + 2) ^ (c + 1) := Nat.pow_le_pow_right hm1 (by omega)
    have e2 : 2 * n + 2 ≤ (2 * n + 2) ^ (c + 1) := by
      calc 2 * n + 2 = (2 * n + 2) ^ 1 := (pow_one _).symm
        _ ≤ (2 * n + 2) ^ (c + 1) := Nat.pow_le_pow_right hm1 (by omega)
    grind
  have h4 : (2 ^ s + n + 1) ^ d₀ ≤ (2 * n + 2) ^ ((c + 2) * d₀) := by
    calc (2 ^ s + n + 1) ^ d₀ ≤ ((2 * n + 2) ^ (c + 2)) ^ d₀ := Nat.pow_le_pow_left h3 d₀
      _ = (2 * n + 2) ^ ((c + 2) * d₀) := by rw [← pow_mul]
  calc c₀ * 2 ^ (d₀ * lp) * (2 ^ s + n + 1) ^ d₀
      ≤ c₀ * (2 * n + 2) ^ (c * d₀) * (2 * n + 2) ^ ((c + 2) * d₀) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h4
    _ = c₀ * (2 * n + 2) ^ (c * d₀ + (c + 2) * d₀) := by rw [pow_add, mul_assoc]

theorem uz_poly_le_two_pow (A K n : ℕ) :
    A * (n + 1) ^ K ≤ 2 ^ ((A + K) * (Nat.log 2 n + 1)) := by
  have h1 : A ≤ 2 ^ (A * (Nat.log 2 n + 1)) := by
    have hA : A < 2 ^ A := Nat.lt_two_pow_self
    have hle : A ≤ A * (Nat.log 2 n + 1) := by grind
    exact hA.le.trans (Nat.pow_le_pow_right (by norm_num) hle)
  have h2 : (n + 1) ^ K ≤ 2 ^ (K * (Nat.log 2 n + 1)) := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (uz_succ_le_two_pow_log n) K
  calc A * (n + 1) ^ K ≤ 2 ^ (A * (Nat.log 2 n + 1)) * 2 ^ (K * (Nat.log 2 n + 1)) :=
        Nat.mul_le_mul h1 h2
    _ = 2 ^ ((A + K) * (Nat.log 2 n + 1)) := by rw [← pow_add, add_mul]

theorem uz_budget_le (q : Polynomial ℕ) (cF n : ℕ) :
    cF * (q.eval n + n + 1) ≤
      2 ^ ((cF * (q.eval 1 + 1) + (q.natDegree + 1)) * (Nat.log 2 n + 1)) :=
  (ud_time_bound q cF n).trans (uz_poly_le_two_pow _ _ n)

theorem uz_len_le (lp B L : ℕ) : lp + B * (L + 1) ≤ (lp + B) * (L + 1) := by grind

theorem uz_polyOnSat (U : B0001.Statements.Levin.BinTM) (hPC : ProgComplete U)
    (hB : ∀ (p : List Bool) (e : List ℕ) (f : ℕ) (o : List ℕ),
      B0001.Statements.Stack.HaltsWithin (B0001.Statements.Stack.ofWord p) e f o ↔
        HaltsWithin (ofWord p) e f o)
    (hLF : B0001.Statements.Levin.LogKtWitnesses) :
    B0001.Statements.Levin.PolyOnSat U := by
  obtain ⟨c₀, d₀, hPC⟩ := hPC
  obtain ⟨c, hc⟩ := hLF
  refine ⟨Polynomial.C c₀ * (Polynomial.C 2 * Polynomial.X + Polynomial.C 2) ^
    (c * d₀ + (c + 2) * d₀), fun x hx => ?_⟩
  obtain ⟨w, hw, p, s, o, hlen, hhalt, hdec⟩ := hc x hx
  have h1 : HaltsWithin (ofWord p) (x.map bitCode) (2 ^ s) o := (hB p _ _ _).1 hhalt
  have h2 : B0001.Statements.Levin.satVerify (x, decodeBits o) = true := by aesop
  obtain ⟨y, T, hT, hy⟩ := hPC p x (2 ^ s) o h1 h2
  refine ⟨y, T, ?_, hy⟩
  have h3 := uz_time_le c₀ d₀ c x.length p.length s hlen
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X]
  exact hT.trans h3

theorem uz_logKt_of_eq
    (hB : ∀ (p : List Bool) (e : List ℕ) (f : ℕ) (o : List ℕ),
      B0001.Statements.Stack.HaltsWithin (B0001.Statements.Stack.ofWord p) e f o ↔
        HaltsWithin (ofWord p) e f o)
    (hEq : B0001.Statements.PNP.PEqNP) : B0001.Statements.Levin.LogKtWitnesses := by
  obtain ⟨F, ⟨MF⟩, hF, -⟩ :=
    B0001.searchToDecision hEq B0001.Statements.Levin.satVerify Polynomial.X satVerify_poly
  obtain ⟨P, cF, -, hP⟩ := compileSpec MF.tm Bool Bool bitCode bitCode bitCode_injective
    bitCode_injective MF.inputAlphabet MF.outputAlphabet
  refine ⟨(toWord P).length + (cF * (MF.time.eval 1 + 1) + (MF.time.natDegree + 1)),
    fun x hx => ?_⟩
  have hw : ∃ w : List Bool, w.length ≤ Polynomial.X.eval x.length ∧
      B0001.Statements.Levin.satVerify (x, w) = true := by
    obtain ⟨w, hwl, hw⟩ := (SatNP.sat_iff_chk x).1 hx
    refine ⟨w, by simpa using hwl, ?_⟩
    rw [← ud_satVerify_eq]
    exact hw
  obtain ⟨-, hFx⟩ := hF x hw
  refine ⟨F x, hFx, toWord P,
    (cF * (MF.time.eval 1 + 1) + (MF.time.natDegree + 1)) * (Nat.log 2 x.length + 1),
    (F x).map bitCode, uz_len_le _ _ _, ?_, decodeBits_bitCode (F x)⟩
  have h1 := hP x (F x) (MF.time.eval x.length) ⟨MF.outputsFun x⟩
  have h3 : HaltsWithin (ofWord (toWord P)) (x.map bitCode)
      (2 ^ ((cF * (MF.time.eval 1 + 1) + (MF.time.natDegree + 1)) * (Nat.log 2 x.length + 1)))
      ((F x).map bitCode) := by
    rw [ofWord_toWord]
    exact h1.mono (uz_budget_le MF.time cF x.length)
  exact (hB _ _ _ _).2 h3

theorem compressionIff_of
    (hB : ∀ (p : List Bool) (e : List ℕ) (f : ℕ) (o : List ℕ),
      B0001.Statements.Stack.HaltsWithin (B0001.Statements.Stack.ofWord p) e f o ↔
        HaltsWithin (ofWord p) e f o)
    (hUP : B0001.Statements.Levin.UniversalPolyIff)
    (hU : ∃ U, B0001.Statements.Levin.UniversalSearcher B0001.Statements.Levin.satVerify U ∧
      ProgComplete U) :
    B0001.Statements.Levin.CompressionIff := by
  obtain ⟨U, hUIC, hPC⟩ := hU
  constructor
  · intro hLF
    exact (hUP U hUIC).1 (uz_polyOnSat U hPC hB hLF)
  · exact uz_logKt_of_eq hB

end B0001.Univ
