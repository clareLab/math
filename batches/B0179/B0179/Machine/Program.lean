module

public import B0179.Computability.Output
public import B0179.Machine.Run

@[expose] public noncomputable section

namespace B0179

open B0177

open Loop (Store AgreesBelow)
open Function

inductive Program where
  | emit (l : Label)
  | inc (i : ℕ)
  | seq (p q : Program)
  | loop (i : ℕ) (p : Program)
  deriving DecidableEq

namespace Program

def width : Program → ℕ
  | emit _ => 0
  | inc i => i + 1
  | seq p q => max p.width q.width
  | loop i p => max (i + 1) p.width

def value (x : ℝ) : Label → ℝ
  | .plain => x
  | .add => x + 1
  | .halve => x / 2
  | .divide => x / 1024

inductive Exec : Program → Store → Store → ℝ → ℝ → Prop where
  | emit (s x l) : Exec (.emit l) s s x (value x l)
  | inc (s x i) : Exec (.inc i) s (update s i (s i + 1)) x x
  | seq {p q s t u x y z} : Exec p s t x y → Exec q t u y z → Exec (.seq p q) s u x z
  | stop {i p} {s : Store} {x} : s i = 0 → Exec (.loop i p) s s x x
  | step {i p} {s : Store} {t u x y z} : 0 < s i →
      Exec p (update s i (s i - 1)) t x y → Exec (.loop i p) t u y z →
        Exec (.loop i p) s u x z

def erase : Counter → Program
  | .skip | .write _ => emit .plain
  | .inc i => inc i
  | .seq p q => seq (erase p) (erase q)
  | .loop i p => loop i (erase p)

theorem exec_erase {c : Counter} {s t : Store} {x y : ℝ} (h : c.Runs s t x y) (z : ℝ) :
    (erase c).Exec s t z z := by
  induction h with
  | skip | write => exact .emit _ _ .plain
  | inc => exact .inc ..
  | seq _ _ h₁ h₂ => exact .seq h₁ h₂
  | stop h => exact .stop h
  | step h _ _ h₁ h₂ => exact .step h h₁ h₂

theorem emit_repeated (i : ℕ) (l : Label) (s : Store) (f : ℕ → ℝ)
    (hf : ∀ j, f (j + 1) = value (f j) l) :
    (loop i (emit l)).Exec s (update s i 0) (f 0) (f (s i)) := by
  generalize hs : s i = n
  induction n generalizing s f with
  | zero =>
    rw [show update s i 0 = s by rw [← hs, update_eq_self]]
    exact .stop hs
  | succ n ih =>
    let t := update s i (s i - 1)
    have ht : t i = n := by simp [t, hs]
    have h := ih t (fun j => f (j + 1)) (fun j => hf (j + 1)) ht
    rw [show update t i 0 = update s i 0 by simp [t]] at h
    exact .step (by omega) (by rw [hf 0]; exact .emit ..) h

def clear : ℕ → Program
  | 0 => emit .plain
  | n + 1 => seq (loop (n + 1) (emit .plain)) (clear n)

theorem width_clear (n : ℕ) : (clear n).width ≤ n + 1 := by
  induction n with
  | zero => simp [clear, width]
  | succ n ih => simp only [clear, width]; omega

theorem exec_clear (n : ℕ) (s : Store) (x : ℝ) :
    ∃ t, (clear n).Exec s t x x ∧ t 0 = s 0 ∧
      ∀ j, 0 < j → t j = if j ≤ n then 0 else s j := by
  induction n generalizing s with
  | zero => exact ⟨s, .emit _ _ .plain, rfl, fun j hj => by simp [hj.ne']⟩
  | succ n ih =>
    obtain ⟨t, ht, h₀, h⟩ := ih (update s (n + 1) 0)
    have he := emit_repeated (n + 1) .plain s (fun _ => x) (fun _ => rfl)
    refine ⟨t, .seq he ht, by simpa using h₀, fun j hj => ?_⟩
    rw [h j hj]
    by_cases hjn : j = n + 1
    · simp [hjn]
    · rw [update_of_ne hjn]
      split_ifs <;> first | rfl | omega

theorem exec_dyadic {p k : ℕ → ℕ} (hp : Primrec p) (hk : Primrec k) :
    ∃ c : Program, ∀ n : ℕ, ∃ t, c.Exec (Counter.input n) t 0 ((p n : ℝ) / 2 ^ k n) ∧
      t 0 = n := by
  obtain ⟨q, hq⟩ := Loop.compile_unary hp (by decide : 0 < 1)
  obtain ⟨r, hr⟩ := Loop.compile_unary hk (by decide : 0 < 2)
  refine ⟨seq (seq (erase q) (erase r))
    (seq (loop 1 (emit .add)) (loop 2 (emit .halve))), fun n => ?_⟩
  obtain ⟨s, hs, hs₀, hs₁⟩ := hq (Counter.input n)
  obtain ⟨t, ht, ht₀, ht₂⟩ := hr s
  have hs' : s 0 = n := by simpa [Counter.input] using hs₀ 0 (by decide)
  have ht' : t 1 = p n := by rw [ht₀ 1 (by decide), hs₁]; simp [Counter.input]
  have ha := emit_repeated 1 .add t (fun j => (j : ℝ)) (by simp [value])
  have hb := emit_repeated 2 .halve (update t 1 0) (fun j => (p n : ℝ) / 2 ^ j)
    (by intro j; rw [value, pow_succ, ← div_mul_eq_div_div])
  simp only [ht', Nat.cast_zero] at ha
  simp only [update_of_ne (by decide : (2 : ℕ) ≠ 1), ht₂, hs', pow_zero, div_one] at hb
  refine ⟨_, .seq (.seq (exec_erase (hs 0) 0) (exec_erase (ht 0) 0)) (.seq ha hb), ?_⟩
  simp [ht₀ 0 (by decide), hs']

open RankProfile

theorem exists_program {α : ℝ} (h : UpperSemicomputable α) (hu : α ≤ 1) :
    ∃ (c : Program) (β : ℕ → ℝ), (∀ n, ∃ t, c.Exec (Counter.input n) t 0 (β n) ∧
      t 0 = n ∧ ∀ j, 0 < j → j < c.width → t j = 0) ∧
      (∀ n, α ≤ 2 * β n) ∧ (∀ n, β n ≤ 1) ∧
      ∀ ε : ℝ, 0 < ε → ∃ n, 2 * β n < α + ε := by
  obtain ⟨p, k, hp, hk, hbound, hlo, hhi⟩ := h.dyadic_bounds hu
  obtain ⟨c, hc⟩ := exec_dyadic hp (Primrec.succ.comp hk)
  let β (n : ℕ) := (p n : ℝ) / 2 ^ (k n + 1)
  have he (n : ℕ) : 2 * β n = (p n : ℝ) / 2 ^ k n := by
    unfold β
    rw [pow_succ]
    field_simp
  refine ⟨seq c (clear c.width), β, fun n => ?_, fun n => by rw [he]; exact hlo n,
    fun n => ?_, fun ε hε => ?_⟩
  · obtain ⟨s, hs, hs₀⟩ := hc n
    obtain ⟨t, ht, ht₀, hz⟩ := exec_clear c.width s (β n)
    refine ⟨t, .seq hs ht, ht₀.trans hs₀, fun j hj hj' => ?_⟩
    have := width_clear c.width
    simp only [width] at hj'
    simp [hz j hj, show j ≤ c.width by omega]
  · have hb : 2 * β n ≤ 1 := by
      rw [he, div_le_one (by positivity)]
      exact_mod_cast hbound n
    linarith
  · obtain ⟨n, hn⟩ := hhi _ hε
    exact ⟨n, by rwa [he]⟩

end Program

end B0179
