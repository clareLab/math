import B0004.Theorems
import B0024.Statements.Main

namespace B0024

open Finset B0004 B0004.Statements B0024.Statements

theorem card_mul_beta_le (P : CSP) (e : ℕ) (h : 2 * P.w ≤ e) :
    ((reduceCSP P e).card : ℝ) * (reduceCSP P e).beta ≤ 1024 * ((P.cons.length : ℝ) + 1) := by
  obtain ⟨-, -, hb, -, hle, -⟩ := compilerCSP P e h
  have hle' : ((reduceCSP P e).card : ℝ) ≤ 1024 * ((P.cons.length : ℝ) + 1) * 2 ^ e := by
    exact_mod_cast hle
  have hm : (0 : ℝ) ≤ 1024 * ((P.cons.length : ℝ) + 1) := by positivity
  rcases le_or_gt 0 (reduceCSP P e).beta with h0 | h0
  · calc ((reduceCSP P e).card : ℝ) * (reduceCSP P e).beta
        ≤ 1024 * ((P.cons.length : ℝ) + 1) * 2 ^ e * (reduceCSP P e).beta :=
          mul_le_mul_of_nonneg_right hle' h0
      _ = 1024 * ((P.cons.length : ℝ) + 1) * ((reduceCSP P e).beta * 2 ^ e) := by ring
      _ ≤ 1024 * ((P.cons.length : ℝ) + 1) * 1 := mul_le_mul_of_nonneg_left hb hm
      _ = 1024 * ((P.cons.length : ℝ) + 1) := mul_one _
  · have hn : ((reduceCSP P e).card : ℝ) * (reduceCSP P e).beta ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h0.le
    linarith

theorem exists_word : ∀ (w : ℕ) (f : ℕ → Bool), ∃ u < 2 ^ w, ∀ t < w, u.testBit t = f t
  | 0, _ => ⟨0, by simp, fun t ht => absurd ht (by omega)⟩
  | w + 1, f => by
    obtain ⟨u, hu, hb⟩ := exists_word w fun t => f (t + 1)
    refine ⟨Nat.bit (f 0) u, Nat.bit_lt_two_pow_succ_iff.2 hu, fun t ht => ?_⟩
    cases t with
    | zero => exact Nat.testBit_bit_zero _ _
    | succ t => exact (Nat.testBit_bit_succ t _ _).trans (hb t (by omega))

theorem groupScope_at (H : SAT3) (b i : ℕ) (r : Fin (groupSize H.clauses.length b))
    (k : Fin 3) (h : 3 * (r : ℕ) + k < 3 * groupSize H.clauses.length b) :
    groupScope H b i ⟨3 * r + k, h⟩ = (groupClause H b i r k).1 := by
  have hr := r.isLt
  have hk := k.isLt
  have e1 : (⟨(3 * (r : ℕ) + k) / 3, by omega⟩ : Fin (groupSize H.clauses.length b)) = r := by
    ext
    show (3 * (r : ℕ) + k) / 3 = r
    omega
  have e2 : (⟨(3 * (r : ℕ) + k) % 3, by omega⟩ : Fin 3) = k := by
    ext
    show (3 * (r : ℕ) + k) % 3 = k
    omega
  unfold groupScope
  rw [e1, e2]

theorem groupCSP_sat (H : SAT3) (b : ℕ) (hb : 1 ≤ b) : (groupCSP H b).Sat ↔ H.Sat := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, fun c hc => ?_⟩
    obtain ⟨⟨j, hj⟩, rfl⟩ := List.mem_iff_get.1 hc
    have hmg : H.clauses.length ≤ b * groupSize H.clauses.length b := by
      have h1 := Nat.div_add_mod (H.clauses.length + b - 1) b
      have h2 := Nat.mod_lt (H.clauses.length + b - 1) (show 0 < b by omega)
      rw [groupSize]
      generalize (H.clauses.length + b - 1) % b = s at h1 h2
      generalize b * ((H.clauses.length + b - 1) / b) = P at h1 ⊢
      omega
    have hg : 0 < groupSize H.clauses.length b := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, mul_zero] at hmg
      omega
    have hi : j / groupSize H.clauses.length b < b :=
      (Nat.div_lt_iff_lt_mul hg).2 (lt_of_lt_of_le hj hmg)
    have hr : j % groupSize H.clauses.length b < groupSize H.clauses.length b := Nat.mod_lt _ hg
    have hmem : (groupScope H b (j / groupSize H.clauses.length b),
        groupWords H b (j / groupSize H.clauses.length b)) ∈ (groupCSP H b).cons :=
      List.mem_map.2 ⟨(⟨j / groupSize H.clauses.length b, hi⟩ : Fin b), List.mem_finRange _, rfl⟩
    obtain ⟨u, hu, -, hbits⟩ := hx _ hmem
    simp only [groupWords, mem_filter, mem_range] at hu
    obtain ⟨k, hk⟩ := hu.2 ⟨j % groupSize H.clauses.length b, hr⟩
    have hcl : groupClause H b (j / groupSize H.clauses.length b)
        ⟨j % groupSize H.clauses.length b, hr⟩ = H.clauses.get ⟨j, hj⟩ := by
      simp only [groupClause, Nat.div_add_mod', Nat.mod_eq_of_lt hj]
    have hlt : 3 * (j % groupSize H.clauses.length b) + (k : ℕ) <
        3 * groupSize H.clauses.length b := by
      have := k.isLt
      omega
    have hb' : u.testBit (3 * (j % groupSize H.clauses.length b) + k) =
        x (groupScope H b (j / groupSize H.clauses.length b)
          ⟨3 * (j % groupSize H.clauses.length b) + k, hlt⟩) :=
      hbits ⟨3 * (j % groupSize H.clauses.length b) + k, hlt⟩
    have hs := groupScope_at H b (j / groupSize H.clauses.length b)
      ⟨j % groupSize H.clauses.length b, hr⟩ k hlt
    have hk' : u.testBit (3 * (j % groupSize H.clauses.length b) + k) =
        (groupClause H b (j / groupSize H.clauses.length b)
          ⟨j % groupSize H.clauses.length b, hr⟩ k).2 := hk
    rw [hs, hk', hcl] at hb'
    exact ⟨k, hb'.symm⟩
  · rintro ⟨x, hx⟩
    refine ⟨x, fun c hc => ?_⟩
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hc
    obtain ⟨u, hu, hbits⟩ := exists_word (3 * groupSize H.clauses.length b) fun t =>
      if h : t < 3 * groupSize H.clauses.length b then x (groupScope H b i ⟨t, h⟩) else false
    have hb' : ∀ t : Fin (3 * groupSize H.clauses.length b),
        u.testBit t = x (groupScope H b i t) := fun t =>
      (hbits t t.isLt).trans (dif_pos t.isLt)
    refine ⟨u, ?_, hu, hb'⟩
    simp only [groupWords, mem_filter, mem_range]
    refine ⟨hu, fun r => ?_⟩
    obtain ⟨k, hk⟩ := hx (groupClause H b i r) (List.mem_iff_get.2 ⟨_, rfl⟩)
    have hlt : 3 * (r : ℕ) + k < 3 * groupSize H.clauses.length b := by
      have := r.isLt
      have := k.isLt
      omega
    refine ⟨k, ?_⟩
    have h1 : u.testBit (3 * r + k) = x (groupScope H b i ⟨3 * r + k, hlt⟩) :=
      hb' ⟨3 * r + k, hlt⟩
    rw [h1, groupScope_at H b i r k hlt]
    exact hk

theorem grouped : GroupedReduction := by
  intro H b hb
  unfold reduceGrouped
  have h2w : 2 * (groupCSP H b).w ≤ 6 * groupSize H.clauses.length b := by
    show 2 * (3 * groupSize H.clauses.length b) ≤ 6 * groupSize H.clauses.length b
    omega
  have hlen : (groupCSP H b).cons.length = b := by
    simp [groupCSP]
  have hlen' : ((groupCSP H b).cons.length : ℝ) = b := by exact_mod_cast hlen
  obtain ⟨h1, h2, -, -, h5, -⟩ := compilerCSP _ _ h2w
  refine ⟨h1, h2.trans (groupCSP_sat H b hb), ?_, ?_⟩
  · rw [← hlen']
    exact card_mul_beta_le _ _ h2w
  · exact h5.trans (le_of_eq (by rw [hlen]))

end B0024
