module

public import B0179.Computability.Compilation
public import B0179.Computability.Dyadic

@[expose] public noncomputable section

namespace B0179.Counter

open B0177

open Loop RankProfile

def digit (a k : ℕ) := a % 2 ^ (k + 1) / 2 ^ k

def remainder (a k : ℕ) : ℝ := ((a % 2 ^ k : ℕ) : ℝ) / 2 ^ k

theorem digit_primrec : Primrec₂ digit := by
  open Primrec in
    exact (nat_div.comp (nat_mod.comp fst (HaltingProbability.pow_primrec.comp
      (Primrec.succ.comp snd))) (HaltingProbability.pow_primrec.comp snd)).to₂

theorem digit_le (a k : ℕ) : digit a k ≤ 1 := by
  apply Nat.le_of_lt_succ
  rw [digit, Nat.div_lt_iff_lt_mul (by positivity), ← pow_succ']
  exact Nat.mod_lt _ (by positivity)

theorem remainder_succ (a k : ℕ) :
    2 * remainder a (k + 1) = digit a k + remainder a k := by
  have h := Nat.mod_add_div (a % 2 ^ (k + 1)) (2 ^ k)
  rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.le_succ k))] at h
  have h' := congrArg (Nat.cast : ℕ → ℝ) h
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h'
  unfold digit remainder
  rw [pow_succ (2 : ℝ)]
  field_simp
  linarith

theorem runs_digits {p : ℕ → ℕ} (hp : Primrec p) :
    ∃ q : Counter, ∀ s, ∃ t, Runs q s t (remainder (p (s 0)) (s 1)) 0 ∧
      t 0 = s 0 ∧ t 1 = 0 := by
  obtain ⟨q, hq⟩ := compile_binary
    (digit_primrec.comp (hp.comp Primrec.fst) Primrec.snd).to₂
  let body := Counter.seq q (.write 2)
  refine ⟨loop 1 body, fun s => ?_⟩
  generalize he : s 1 = n
  induction n generalizing s with
  | zero =>
    rw [show remainder (p (s 0)) 0 = 0 by simp [remainder, Nat.mod_one]]
    exact ⟨s, .stop he, rfl, he⟩
  | succ n ih =>
    let u := Function.update s 1 (s 1 - 1)
    obtain ⟨v, hv, hkeep, hv'⟩ := hq u
    have hu₀ : u 0 = s 0 := by simp [u]
    have hu₁ : u 1 = n := by simp [u, he]
    have hv₀ := (hkeep 0 (by decide)).trans hu₀
    have hv₁ := (hkeep 1 (by decide)).trans hu₁
    rw [hu₀, hu₁] at hv'
    obtain ⟨w, hw, hw₀, hw₁⟩ := ih v hv₁
    rw [hv₀] at hw hw₀
    refine ⟨w, .step (by omega) (.seq (hv _) (.write ?_ ?_)) hw, hw₀, hw₁⟩
    · rw [hv']
      exact digit_le _ _
    · rw [hv']
      exact remainder_succ _ _

def input (n : ℕ) : Store := Function.update (fun _ => 0) 0 n

theorem exists_program {α : ℝ} (h : UpperSemicomputable α) (hu : α ≤ 1) :
    ∃ (q : Counter) (β : ℕ → ℝ), (∀ n, ∃ t, Runs q (input n) t (β n) 0) ∧
      (∀ n, α ≤ 2 * β n) ∧ (∀ n, 2 * β n ≤ 1) ∧
      ∀ ε : ℝ, 0 < ε → ∃ n, 2 * β n < α + ε := by
  obtain ⟨p, k, hp, hk, hbound, hlo, hhi⟩ := h.dyadic_bounds hu
  obtain ⟨q, hq⟩ := compile_unary (Primrec.succ.comp hk) (by decide : 0 < 1)
  obtain ⟨r, hr⟩ := runs_digits hp
  let β (n : ℕ) := remainder (p n) (k n + 1)
  have he (n : ℕ) : 2 * β n = (p n : ℝ) / 2 ^ k n := by
    have hn : p n < 2 ^ (k n + 1) := by
      rw [pow_succ]
      have := hbound n
      have : 0 < 2 ^ k n := by positivity
      omega
    unfold β remainder
    rw [Nat.mod_eq_of_lt hn, pow_succ]
    field_simp
  refine ⟨.seq q r, β, fun n => ?_, fun n => by rw [he]; exact hlo n, fun n => ?_, ?_⟩
  · obtain ⟨s, hs, hs', hs₁⟩ := hq (input n)
    obtain ⟨t, ht, _⟩ := hr s
    rw [hs' 0 (by decide), hs₁, input, Function.update_self] at ht
    exact ⟨t, .seq (hs _) ht⟩
  · rw [he, div_le_one (by positivity)]
    exact_mod_cast hbound n
  · intro ε hε
    obtain ⟨n, hn⟩ := hhi _ hε
    exact ⟨n, by rwa [he]⟩

end B0179.Counter
