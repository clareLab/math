import B0004.AddressFibers

namespace B0004

open Finset Statements

section Compiler

variable (P : CSP) (e : ℕ)

lemma word_lt {Q : ℕ} (w : ℕ) (pq : Fin Q × Fin Q) : word w pq < 2 ^ w :=
  Nat.xor_lt_two_pow (label w pq.1).isLt (label w pq.2).isLt

lemma validSet_nonempty_iff (hwe : P.w ≤ e) : (validSet P e).Nonempty ↔ P.Sat := by
  constructor
  · rintro ⟨⟨x, a⟩, hxa⟩
    simp only [validSet, mem_filter, mem_univ, true_and] at hxa
    refine ⟨x, fun c hc => ?_⟩
    obtain ⟨j, rfl⟩ := List.get_of_mem hc
    exact ⟨word P.w (a j), (hxa j).1, word_lt _ _, (hxa j).2⟩
  · rintro ⟨x, hx⟩
    have hu : ∀ j : Fin P.cons.length, ∃ u, u ∈ (P.cons.get j).2 ∧ u < 2 ^ P.w ∧
        ∀ t : Fin P.w, u.testBit t = x ((P.cons.get j).1 t) := fun j =>
      hx _ (List.get_mem _ j)
    choose u hu using hu
    have hlt : ∀ j, u j < 2 ^ e := fun j =>
      lt_of_lt_of_le (hu j).2.1 (Nat.pow_le_pow_right (by norm_num) hwe)
    refine ⟨(x, fun j => (⟨0, Nat.two_pow_pos e⟩, ⟨u j, hlt j⟩)), ?_⟩
    simp only [validSet, mem_filter, mem_univ, true_and]
    intro j
    have hw : word P.w ((⟨0, Nat.two_pow_pos e⟩ : Fin (2 ^ e)), (⟨u j, hlt j⟩ : Fin (2 ^ e))) =
        u j := by
      simp only [word, label_val]
      rw [Nat.zero_mod, Nat.zero_xor, Nat.mod_eq_of_lt (hu j).2.1]
    rw [hw]
    exact ⟨(hu j).1, (hu j).2.2⟩

lemma fiberCard_pos : 0 < fiberCard P e :=
  Nat.mul_pos (pow_pos pcnt_pos _)
    (pow_pos (Nat.mul_pos cnt_true_false_pos (pow_pos cnt_false_pos _)) _)

theorem compile_sat (hwe : P.w ≤ e) : (reduceCSP P e).Sat ↔ P.Sat := by
  rw [← validSet_nonempty_iff P e hwe, reduceCSP, sat_iff_sol]
  have hK : ∀ l, EqsOK (addrSystem P e) l → CondOK (addrSystem P e) l →
      pcnt false ^ Fintype.card (AddrSym P e) * ∏ g : Fin (addrSystem P e).conds.length,
        cnt (l ((addrSystem P e).conds.get g).cond) (xorL l ((addrSystem P e).conds.get g).rhs) =
        fiberCard P e := by
    intro l h1 h2
    obtain ⟨x, a, hv, rfl⟩ := decode P e l h1 h2
    exact fiberCard_eq P e x a hv
  have e2 := card_BSol_filter (addrSystem P e) (fiberCard P e) hK (fun _ => True)
  rw [filter_true_of_mem (fun _ _ => trivial), filter_true_of_mem (fun _ _ => trivial)] at e2
  have e1 := card_sol_compile (addrSystem P e) (sysOK_address P e)
  have e3 : (SymSol (addrSystem P e)).card = (validSet P e).card := by
    rw [symSol_eq, card_image_of_injOn (encode_injOn P e)]
  rw [← card_pos, ← card_pos (s := validSet P e), ← e3]
  have hK0 := fiberCard_pos P e
  constructor
  · intro h
    have h' : (0 : ℝ) < (Sol (addrSystem P e).compile).card := by exact_mod_cast h
    rw [e1, e2] at h'
    have : (0 : ℝ) < (SymSol (addrSystem P e)).card := by
      by_contra hc
      push Not at hc
      have : ((SymSol (addrSystem P e)).card : ℝ) = 0 := le_antisymm hc (by positivity)
      rw [Nat.cast_mul, this, mul_zero, mul_zero] at h'
      exact lt_irrefl _ h'
    exact_mod_cast this
  · intro h
    have h' : (0 : ℝ) < (Sol (addrSystem P e).compile).card := by
      rw [e1, e2]
      push_cast
      have : (0 : ℝ) < (SymSol (addrSystem P e)).card := by exact_mod_cast h
      have : (0 : ℝ) < fiberCard P e := by exact_mod_cast hK0
      positivity
    exact_mod_cast h'

theorem compile_moments (hwe : P.w ≤ e) :
    (∀ v : (addrSystem P e).Var, |∑ x ∈ Sol (reduceCSP P e), sgn (x v)| ≤
      1 / 2 ^ e * (Sol (reduceCSP P e)).card) ∧
    (∀ v v' : (addrSystem P e).Var, v ≠ v' →
      |∑ x ∈ Sol (reduceCSP P e), sgn (x v) * sgn (x v')| ≤
        1 / 2 ^ e * (Sol (reduceCSP P e)).card) :=
  system_moments (addrSystem P e) (sysOK_address P e) (by positivity) (condBound P e hwe)

theorem compile_beta (hwe : P.w ≤ e) : (reduceCSP P e).beta ≤ 1 / 2 ^ e := by
  obtain ⟨h1, h2⟩ := compile_moments P e hwe
  exact beta_le _ (by positivity) h1 h2

theorem compile_beta_zero (h : P.cons = []) : (reduceCSP P e).beta = 0 := by
  have hb : CondBound (addrSystem P e) 0 := by
    intro g
    exfalso
    obtain ⟨j, -⟩ := conds_cases P e _ (List.get_mem _ g)
    have := j.isLt
    simp [h] at this
  obtain ⟨h1, h2⟩ := system_moments (addrSystem P e) (sysOK_address P e) le_rfl hb
  apply le_antisymm _ (beta_nonneg _)
  exact beta_le _ le_rfl h1 h2

end Compiler

end B0004
