import B0001.Reductions.LinkerSize
import B0001.Machine.Bridge
import B0001.TM2.Comp
import B0001.Reductions.Basic

namespace B0001.Link

open B0001.Univ

theorem la_s1_le (k : ℕ) : la_s1 k ≤ 7 * (k + 1) := by
  unfold la_s1
  split_ifs <;> omega

theorem la_s2_le (k : ℕ) : la_s2 k ≤ 7 * (k + 1) := by
  unfold la_s2
  split_ifs <;> omega

theorem la_mv_size {B j X src d J v₀ T Z : ℕ} (h1 : src ≤ Z) (h2 : X ≤ Z) (h3 : B * 5 + j ≤ Z)
    (h4 : d ≤ Z) (h5 : J ≤ Z) (h6 : v₀ + 1 ≤ Z) :
    (toWord (la_glue B j X src (la_tN T) (la_hsMv d J v₀))).length ≤ 5 * ((T + 4) * (Z + 2)) := by
  have h6' : v₀ ≤ Z := by omega
  have h := la_glue_size B j X src (la_tN T) (la_hsMv d J v₀) Z h1 h2
    (by rw [la_hsMv_length]; exact h3)
    (by
      intro i hi
      rw [la_hsMv_length] at hi
      interval_cases i <;> simp [la_hd, la_hsMv, h4, h5, h6, h6'])
    (by
      intro i hi
      simp only [la_tN, List.mem_map] at hi
      obtain ⟨a, -, rfl⟩ := hi
      rw [la_hsMv_length]
      exact la_norm_lt a)
  rw [la_hsMv_length, la_tN_length] at h
  exact h

theorem la_seq_size (c₁ c₂ : List Bool) (T : ℕ) :
    (toWord (la_seqQ (ofWord c₁) (ofWord c₂) T)).length ≤
      2048 * (c₁.length + c₂.length + T + 1) ^ 2 := by
  show (toWord (la_layout 5 (la_seqM (ofWord c₁) (ofWord c₂))
    (la_seqSlots (ofWord c₁) (ofWord c₂) T))).length ≤ 2048 * (c₁.length + c₂.length + T + 1) ^ 2
  have hL := la_layout_size 5 (la_seqM (ofWord c₁) (ofWord c₂))
    (la_seqSlots (ofWord c₁) (ofWord c₂) T)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hL
  have e0 : (la_seqSlots (ofWord c₁) (ofWord c₂) T).getD 0 [] =
      la_bslot 5 0 1 T la_s1 (ofWord c₁) := rfl
  have e1 : (la_seqSlots (ofWord c₁) (ofWord c₂) T).getD 1 [] =
      la_glue 5 1 2 6 (la_tN T) (la_hsMv 2 3 0) := rfl
  have e2 : (la_seqSlots (ofWord c₁) (ofWord c₂) T).getD 2 [] =
      la_glue 5 2 3 2 (la_tN T) (la_hsMv 5 3 0) := rfl
  have e3 : (la_seqSlots (ofWord c₁) (ofWord c₂) T).getD 3 [] =
      la_bslot 5 3 4 T la_s2 (ofWord c₂) := rfl
  have e4 : (la_seqSlots (ofWord c₁) (ofWord c₂) T).getD 4 [] = [Instr.halt] := rfl
  rw [e0, e1, e2, e3, e4] at hL
  have b0 := la_bslot_size (B := 5) (j := 0) (X := 1) (T := T) (A := 7) (by norm_num) la_s1_le c₁
  have b3 := la_bslot_size (B := 5) (j := 3) (X := 4) (T := T) (A := 7) (by norm_num) la_s2_le c₂
  have b1 := la_mv_size (B := 5) (j := 1) (X := 2) (src := 6) (d := 2) (J := 3) (v₀ := 0) (T := T)
    (Z := 27) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b2 := la_mv_size (B := 5) (j := 2) (X := 3) (src := 2) (d := 5) (J := 3) (v₀ := 0) (T := T)
    (Z := 27) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b4 : (toWord [Instr.halt]).length = 1 := rfl
  have hM : la_seqM (ofWord c₁) (ofWord c₂) ≤ c₁.length + c₂.length + 5 := by
    have := la_ofWord_len c₁
    have := la_ofWord_len c₂
    unfold la_seqM
    omega
  obtain ⟨N, hN⟩ : ∃ N, N = c₁.length + c₂.length + T + 1 := ⟨_, rfl⟩
  rw [← hN]
  have k0 : (c₁.length + 1) * (7 * (7 + (5 * (c₁.length + 1) + 1) + 2) + T * (5 + 2)) ≤
      N * (105 * N) := Nat.mul_le_mul (by omega) (by omega)
  have k3 : (c₂.length + 1) * (7 * (7 + (5 * (c₂.length + 1) + 4) + 2) + T * (5 + 2)) ≤
      N * (126 * N) := Nat.mul_le_mul (by omega) (by omega)
  have hNN : N ≤ N * N := Nat.le_mul_self N
  linarith

theorem la_norm_eq (n : ℕ) : la_norm n = B0001.Statements.Stack.bitCode (decide (n ≠ 0)) := by
  by_cases h : n = 0 <;> simp [la_norm, B0001.Statements.Stack.bitCode, h]

theorem la_norm_decode (o : List ℕ) :
    o.map la_norm = (B0001.Statements.Stack.decodeBits o).map B0001.Statements.Stack.bitCode := by
  unfold B0001.Statements.Stack.decodeBits
  rw [List.map_map]
  exact List.map_congr_left fun n _ => la_norm_eq n

theorem la_norm_sbit (b : Bool) :
    la_norm (Statements.Stack.bitCode b) = Statements.Stack.bitCode b := by
  cases b <;> rfl

theorem la_norm_sbits (x : List Bool) :
    (x.map B0001.Statements.Stack.bitCode).map la_norm = x.map B0001.Statements.Stack.bitCode := by
  aesop

theorem la_sbits_lt (x : List Bool) {T : ℕ} (hT : 2 ≤ T) :
    ∀ a ∈ x.map B0001.Statements.Stack.bitCode, a < T := by
  intro a ha
  simp only [List.mem_map] at ha
  obtain ⟨b, -, rfl⟩ := ha
  cases b <;> simp [B0001.Statements.Stack.bitCode] <;> omega

theorem la_ktTriangle : B0001.Statements.LevinReduction.KtTriangle := by
  refine ⟨65536, fun x y z k₁ k₂ h₁ h₂ => ?_⟩
  obtain ⟨p₁, s₁, o₁, hl₁, hh₁, hd₁⟩ := h₁
  obtain ⟨p₂, s₂, o₂, hl₂, hh₂, hd₂⟩ := h₂
  have hu₁ := (stackBridge p₁ _ _ _).1 hh₁
  have hu₂ := (stackBridge p₂ _ _ _).1 hh₂
  have ho₁ : o₁.length ≤ 2 ^ s₁ := B0001.Reductions.lr_out_len hh₁
  obtain ⟨T, hT⟩ : ∃ T, T = p₁.length + p₂.length + 4 := ⟨_, rfl⟩
  have hrun := la_seq_run (P₁ := ofWord p₁) (P₂ := ofWord p₂) (T := T) (by omega)
    (la_pushLt_ofWord p₁ (by omega)) (la_pushLt_ofWord p₂ (by omega))
    (e := x.map B0001.Statements.Stack.bitCode) (la_sbits_lt x (by omega)) (f₁ := 2 ^ s₁)
    (f₂ := 2 ^ s₂) (o₂ := o₂) hu₁.1 (by rw [hu₁.2, la_norm_decode, hd₁]; exact hu₂)
  rw [hu₁.2] at hrun
  have a1 : 2 ^ s₁ ≤ 2 ^ (s₁ + s₂) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have a2 : 2 ^ s₂ ≤ 2 ^ (s₁ + s₂) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have a3 : 1 ≤ 2 ^ (s₁ + s₂) := Nat.one_le_two_pow
  have a4 : 2 ^ (s₁ + s₂ + 4) = 16 * 2 ^ (s₁ + s₂) := by grind
  have htime : 2 ^ s₁ + 6 * o₁.length + 2 ^ s₂ + 3 ≤ 2 ^ (s₁ + s₂ + 4) := by omega
  refine ⟨toWord (la_seqQ (ofWord p₁) (ofWord p₂) T), s₁ + s₂ + 4, o₂, ?_, ?_, hd₂⟩
  · have hs := la_seq_size p₁ p₂ T
    have e1 : p₁.length + p₂.length + T + 1 ≤ 5 * (k₁ + k₂ + 1) := by omega
    have e2 : (p₁.length + p₂.length + T + 1) ^ 2 ≤ (5 * (k₁ + k₂ + 1)) ^ 2 :=
      Nat.pow_le_pow_left e1 2
    grind
  · rw [stackBridge, ofWord_toWord]
    exact hrun.mono htime

theorem la_seq_runs1 {c₁ c₂ : List Bool} {q : Polynomial ℕ} {f₁ f₂ : List Bool → List Bool}
    {T : ℕ} (hT : c₁.length + c₂.length + 4 ≤ T) (h₁ : Statements.LevinReduction.Runs1 c₁ q f₁)
    (h₂ : Statements.LevinReduction.Runs1 c₂ q f₂) :
    B0001.Statements.LevinReduction.Runs1 (toWord (la_seqQ (ofWord c₁) (ofWord c₂) T))
      (Polynomial.C 7 * q + q.comp q + Polynomial.C 3) (f₂ ∘ f₁) := by
  intro x
  have hu₁ := (stackBridge c₁ _ _ _).1 (h₁ x)
  have hu₂ := (stackBridge c₂ _ _ _).1 (h₂ (f₁ x))
  have hl : (f₁ x).length ≤ q.eval x.length := B0001.Reductions.lr_runs1_len h₁ x
  have hrun := la_seq_run (P₁ := ofWord c₁) (P₂ := ofWord c₂) (T := T) (by omega)
    (la_pushLt_ofWord c₁ (by omega)) (la_pushLt_ofWord c₂ (by omega))
    (e := x.map B0001.Statements.Stack.bitCode) (la_sbits_lt x (by omega)) (f₁ := q.eval x.length)
    (f₂ := q.eval (f₁ x).length) (o₂ := (f₂ (f₁ x)).map B0001.Statements.Stack.bitCode) hu₁.1
    (by rw [hu₁.2, la_norm_sbits]; exact hu₂)
  rw [hu₁.2, List.length_map] at hrun
  show B0001.Statements.Stack.HaltsWithin _ _ _ ((f₂ (f₁ x)).map B0001.Statements.Stack.bitCode)
  rw [stackBridge, ofWord_toWord]
  refine hrun.mono ?_
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp]
  have hm := B0001.TMComp.eval_mono_nat q hl
  omega

end B0001.Link
