import B0003.Padding.Main
import B0003.Statements.Isolation

namespace B0003

open Statements

theorem holds_unitC (a : ℕ → Bool) (z : ℕ) (b : Bool) (u v : ℕ) :
    holds a (unitC z b u v) = litVal a (z, b) := by
  simp only [holds, unitC, List.all_cons, List.all_nil, List.any_cons, List.any_nil, litVal_true,
    litVal_false]
  generalize litVal a (z, b) = Z
  generalize a u = U
  generalize a v = V
  cases Z <;> cases U <;> cases V <;> rfl

theorem holds_step (a : ℕ → Bool) (o j : ℕ) (cj : Bool) :
    holds a (if cj then xorC (o + j) j (o + j + 1) else eqC (o + j + 1) (o + j) 0) = true ↔
      a (o + j + 1) = (a (o + j) ^^ (cj && a j)) := by
  cases cj <;> simp [holds_xorC, holds_eqC]

theorem holds_chainC (a : ℕ → Bool) (n : ℕ) (c : Fin n → Bool) (b : Bool) (o : ℕ) :
    holds a (chainC n c b o) = true ↔
      a o = false ∧ (∀ j < n, a (o + j + 1) = (a (o + j) ^^ (ext c j && a j))) ∧ a (o + n) = b := by
  simp only [chainC, holds_append, holds_flatMap, Bool.and_eq_true, List.all_eq_true,
    List.mem_range, holds_unitC, litVal, beq_iff_eq, holds_step]
  tauto

theorem chain_vals {n : ℕ} (a : ℕ → Bool) (c : Fin n → Bool) (o : ℕ) (h0 : a o = false)
    (hs : ∀ j < n, a (o + j + 1) = (a (o + j) ^^ (ext c j && a j))) :
    ∀ j ≤ n, a (o + j) = pre c (fun i : Fin n => a i.val) j := by
  intro j
  induction j with
  | zero => intro _; rw [Nat.add_zero, h0]; rfl
  | succ j ih =>
    intro hj
    rw [show o + (j + 1) = o + j + 1 by omega, hs j (by omega), ih (by omega), pre_succ,
      ext_of_lt (fun i : Fin n => a i.val) (show j < n by omega)]

def liftC (n : ℕ) (eqs : List ((Fin n → Bool) × Bool)) (x : Fin n → Bool) (k : ℕ) : Bool :=
  if k < n then ext x k
  else pre (eqs.getD ((k - n) / (n + 1)) ((fun _ => false), false)).1 x ((k - n) % (n + 1))

theorem liftC_low {n : ℕ} (eqs : List ((Fin n → Bool) × Bool)) (x : Fin n → Bool) {k : ℕ}
    (hk : k < n) : liftC n eqs x k = ext x k := by
  simp only [liftC, if_pos hk]

theorem liftC_block {n : ℕ} (eqs : List ((Fin n → Bool) × Bool)) (x : Fin n → Bool) (t j : ℕ)
    (hj : j ≤ n) :
    liftC n eqs x (n + t * (n + 1) + j) = pre (eqs.getD t ((fun _ => false), false)).1 x j := by
  have h1 : ¬(n + t * (n + 1) + j < n) := by omega
  have e : n + t * (n + 1) + j - n = j + t * (n + 1) := by omega
  have h2 : (n + t * (n + 1) + j - n) / (n + 1) = t := by
    rw [e, Nat.add_mul_div_right _ _ (by omega : 0 < n + 1),
      Nat.div_eq_of_lt (by omega : j < n + 1), Nat.zero_add]
  have h3 : (n + t * (n + 1) + j - n) % (n + 1) = j := by
    rw [e, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : j < n + 1)]
  simp only [liftC, if_neg h1, h2, h3]

theorem getD_mem_eqs {n : ℕ} (eqs : List ((Fin n → Bool) × Bool)) {t : ℕ} (ht : t < eqs.length) :
    eqs.getD t ((fun _ => false), false) ∈ eqs := by
  rw [List.getD_eq_getElem eqs _ ht]
  exact List.getElem_mem ht

theorem mem_getD_eqs {n : ℕ} (eqs : List ((Fin n → Bool) × Bool)) {e : (Fin n → Bool) × Bool}
    (he : e ∈ eqs) : ∃ t < eqs.length, eqs.getD t ((fun _ => false), false) = e := by
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp he
  exact ⟨t, ht, List.getD_eq_getElem eqs _ ht⟩

theorem compile_sound {n : ℕ} (F : CNF) (eqs : List ((Fin n → Bool) × Bool)) (x : Fin n → Bool)
    (hF : Exact3 n F) (hx : holds (ext x) F = true) (he : Satisfies eqs x) :
    holds (liftC n eqs x) (compileTests n F eqs) = true := by
  simp only [compileTests, holds_append, holds_flatMap, Bool.and_eq_true, List.all_eq_true,
    List.mem_range]
  refine ⟨?_, ?_⟩
  · rw [holds_congr (a' := ext x)]
    · exact hx
    · intro c hc l hl
      exact liftC_low eqs x ((hF c hc).2.2 l hl)
  · intro t ht
    rw [holds_chainC]
    refine ⟨?_, ?_, ?_⟩
    · have := liftC_block eqs x t 0 (Nat.zero_le _)
      rw [Nat.add_zero] at this
      rw [this]
      rfl
    · intro j hj
      rw [show n + t * (n + 1) + j + 1 = n + t * (n + 1) + (j + 1) by omega,
        liftC_block eqs x t (j + 1) (by omega), liftC_block eqs x t j (by omega),
        liftC_low eqs x hj, pre_succ]
    · rw [liftC_block eqs x t n le_rfl]
      exact he _ (getD_mem_eqs eqs ht)

theorem compile_complete {n : ℕ} (F : CNF) (eqs : List ((Fin n → Bool) × Bool)) (hF : Exact3 n F)
    (a : ℕ → Bool) (h : holds a (compileTests n F eqs) = true) :
    holds (ext (fun i : Fin n => a i.val)) F = true ∧ Satisfies eqs (fun i : Fin n => a i.val) ∧
      ∀ k < n + eqs.length * (n + 1), a k = liftC n eqs (fun i : Fin n => a i.val) k := by
  simp only [compileTests, holds_append, holds_flatMap, Bool.and_eq_true, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨hF', hch⟩ := h
  have hval : ∀ t < eqs.length, ∀ j ≤ n, a (n + t * (n + 1) + j) =
      pre (eqs.getD t ((fun _ => false), false)).1 (fun i : Fin n => a i.val) j := by
    intro t ht
    obtain ⟨h0, hs, -⟩ := (holds_chainC a n _ _ _).mp (hch t ht)
    exact chain_vals a _ _ h0 hs
  refine ⟨?_, ?_, ?_⟩
  · rw [holds_congr (a' := a)]
    · exact hF'
    · intro c hc l hl
      exact ext_of_lt (fun i : Fin n => a i.val) ((hF c hc).2.2 l hl)
  · intro e he
    obtain ⟨t, ht, rfl⟩ := mem_getD_eqs eqs he
    obtain ⟨-, -, hb⟩ := (holds_chainC a n _ _ _).mp (hch t ht)
    rw [← hb, hval t ht n le_rfl]
    rfl
  · intro k hk
    by_cases hkn : k < n
    · rw [liftC_low _ _ hkn, ext_of_lt _ hkn]
    · obtain ⟨t, j, hj, rfl⟩ : ∃ t j, j ≤ n ∧ k = n + t * (n + 1) + j :=
        ⟨(k - n) / (n + 1), (k - n) % (n + 1), by
          have := Nat.mod_lt (k - n) (show 0 < n + 1 by omega); omega, by
          have := Nat.div_add_mod (k - n) (n + 1); rw [mul_comm] at this; omega⟩
      have ht : t < eqs.length := by
        by_contra hct
        have : eqs.length * (n + 1) ≤ t * (n + 1) := Nat.mul_le_mul_right _ (by omega)
        omega
      rw [liftC_block eqs _ t j hj, hval t ht j hj]

end B0003
