module

public import B0016.Poly.QueryFormula.Cells

@[expose] public section

namespace B0016.Poly

open B0016.Statements B0016

structure QfIn : Type where
  s : ℕ
  n : ℕ
  wn : ℕ
  pins : List ℕ
  srcs : List ℕ
  G : CNF

def serIn (x : QfIn) : List ℕ :=
  [x.s, x.n, 2 ^ deg x.s, x.wn, x.pins.length] ++ x.pins ++ [x.srcs.length] ++ x.srcs ++
    serCNF x.G

theorem getD_at (A B C : List ℕ) (i : ℕ) (h : i < B.length) :
    (A ++ B ++ C).getD (A.length + i) 0 = B.getD i 0 := by
  rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_append_right _ _ _ _ (by omega)]
  simp

def gOffE (b : Ex) : Ex :=
  addE (addE b (.num 6)) (addE (.get 0 (addE b (.num 4)))
    (.get 0 (addE (addE b (.num 5)) (.get 0 (addE b (.num 4))))))

def posE (b c : Ex) : Ex :=
  .fold c (addE (gOffE b) (.num 1))
    (addE (.bv 1) (addE (.num 1) (mulE (.num 2) (.get 0 (.bv 1)))))

def litV (b c : Ex) (j : ℕ) : Ex :=
  .ifz (ltE (.num j) (.get 0 (posE b c))) (.num 0) (.get 0 (addE (posE b c) (.num (1 + 2 * j))))

def litS (b c : Ex) (j : ℕ) : Ex :=
  .ifz (ltE (.num j) (.get 0 (posE b c))) (.num 1) (.get 0 (addE (posE b c) (.num (2 + 2 * j))))

def parAt (b : Ex) : Par :=
  ⟨.get 0 b, .get 0 (addE b (.num 1)), .get 0 (gOffE b), .get 0 (addE b (.num 2)), litV b,
    litS b⟩

theorem dfold_const (g : ℕ → ℕ) : ∀ c z, dfold (fun _ a => g a) c z = g^[c] z
  | 0, _ => rfl
  | c + 1, z => by rw [dfold, dfold_const g c, Function.iterate_succ_apply]

theorem lits_getD : ∀ (c : Clause) (j : ℕ), j < c.length →
    (c.flatMap fun l => [l.1, bitNat l.2]).getD (2 * j) 0 = (c.getD j (0, true)).1 ∧
      (c.flatMap fun l => [l.1, bitNat l.2]).getD (2 * j + 1) 0 = bitNat (c.getD j (0, true)).2
  | [], _, h => by simp at h
  | l :: c, 0, _ => by simp
  | l :: c, j + 1, h => by
      have := lits_getD c j (by simp at h; omega)
      simpa [show 2 * (j + 1) = 2 * j + 1 + 1 by omega] using this

section Layout

variable (pre post : List ℕ) (x : QfIn)

def preA (x : QfIn) : List ℕ := [x.s, x.n, 2 ^ deg x.s, x.wn, x.pins.length] ++ x.pins ++
  [x.srcs.length] ++ x.srcs

theorem serIn_eq : serIn x = preA x ++ serCNF x.G := rfl

theorem preA_length : (preA x).length = 6 + x.pins.length + x.srcs.length := by
  simp [preA]
  omega

theorem lay_head (i : ℕ) (hi : i < 5) :
    (pre ++ serIn x ++ post).getD (pre.length + i) 0 =
      [x.s, x.n, 2 ^ deg x.s, x.wn, x.pins.length].getD i 0 := by
  have e : pre ++ serIn x ++ post = pre ++ [x.s, x.n, 2 ^ deg x.s, x.wn, x.pins.length] ++
      (x.pins ++ [x.srcs.length] ++ x.srcs ++ serCNF x.G ++ post) := by
    simp [serIn]
  rw [e, getD_at _ _ _ _ (by simpa using hi)]

theorem lay_pin (k : ℕ) (hk : k < x.pins.length) :
    (pre ++ serIn x ++ post).getD (pre.length + 5 + k) 0 = x.pins.getD k 0 := by
  have e : pre ++ serIn x ++ post = (pre ++ [x.s, x.n, 2 ^ deg x.s, x.wn, x.pins.length]) ++
      x.pins ++ ([x.srcs.length] ++ x.srcs ++ serCNF x.G ++ post) := by
    simp [serIn]
  rw [e, show pre.length + 5 + k = (pre ++ [x.s, x.n, 2 ^ deg x.s, x.wn, x.pins.length]).length
    + k by simp, getD_at _ _ _ _ hk]

theorem lay_ns :
    (pre ++ serIn x ++ post).getD (pre.length + 5 + x.pins.length) 0 = x.srcs.length := by
  have e : pre ++ serIn x ++ post = (pre ++ [x.s, x.n, 2 ^ deg x.s, x.wn, x.pins.length] ++
      x.pins) ++ [x.srcs.length] ++ (x.srcs ++ serCNF x.G ++ post) := by
    simp [serIn]
  rw [e, show pre.length + 5 + x.pins.length = (pre ++ [x.s, x.n, 2 ^ deg x.s, x.wn,
    x.pins.length] ++ x.pins).length + 0 by simp; omega, getD_at _ _ _ _ (by simp)]
  rfl

theorem lay_src (i : ℕ) (hi : i < x.srcs.length) :
    (pre ++ serIn x ++ post).getD (pre.length + 6 + x.pins.length + i) 0 = x.srcs.getD i 0 := by
  have e : pre ++ serIn x ++ post = (pre ++ [x.s, x.n, 2 ^ deg x.s, x.wn, x.pins.length] ++
      x.pins ++ [x.srcs.length]) ++ x.srcs ++ (serCNF x.G ++ post) := by
    simp [serIn]
  rw [e, show pre.length + 6 + x.pins.length + i = (pre ++ [x.s, x.n, 2 ^ deg x.s, x.wn,
    x.pins.length] ++ x.pins ++ [x.srcs.length]).length + i by simp; omega, getD_at _ _ _ _ hi]

theorem lay_m :
    (pre ++ serIn x ++ post).getD (pre.length + 6 + x.pins.length + x.srcs.length) 0 =
      x.G.length := by
  have e : pre ++ serIn x ++ post = (pre ++ preA x) ++ [x.G.length] ++
      (x.G.flatMap serClause ++ post) := by
    simp [serIn_eq, serCNF]
  rw [e, show pre.length + 6 + x.pins.length + x.srcs.length = (pre ++ preA x).length + 0 by
    simp [preA_length]; omega, getD_at _ _ _ _ (by simp)]
  rfl

theorem lay_clause (c : ℕ) (hc : c < x.G.length) (i : ℕ) (hi : i < (serClause x.G[c]).length) :
    (pre ++ serIn x ++ post).getD (pre.length + 6 + x.pins.length + x.srcs.length + 1 +
      ((x.G.take c).flatMap serClause).length + i) 0 = (serClause x.G[c]).getD i 0 := by
  have hf : x.G.flatMap serClause = (x.G.take c).flatMap serClause ++ serClause x.G[c] ++
      (x.G.drop (c + 1)).flatMap serClause := by
    conv_lhs => rw [← List.take_append_drop c x.G]
    rw [List.flatMap_append, List.drop_eq_getElem_cons hc, List.flatMap_cons, List.append_assoc]
  have e : pre ++ serIn x ++ post = (pre ++ preA x ++ [x.G.length] ++
      (x.G.take c).flatMap serClause) ++ serClause x.G[c] ++
      ((x.G.drop (c + 1)).flatMap serClause ++ post) := by
    rw [serIn_eq, serCNF]
    simp only [List.cons_append, List.nil_append, List.append_assoc]
    rw [hf]
    simp
  rw [e]
  rw [show pre.length + 6 + x.pins.length + x.srcs.length + 1 +
    ((x.G.take c).flatMap serClause).length + i = (pre ++ preA x ++ [x.G.length] ++
      (x.G.take c).flatMap serClause).length + i by simp [preA_length]; omega,
    getD_at _ _ _ _ hi]

end Layout

theorem serClause_length (c : Clause) : (serClause c).length = 1 + 2 * c.length := by
  simp only [serClause, List.length_cons]
  have := pairs_length c
  omega

theorem take_succ_flat (G : CNF) (c : ℕ) (hc : c < G.length) :
    ((G.take (c + 1)).flatMap serClause).length =
      ((G.take c).flatMap serClause).length + 1 + 2 * G[c].length := by
  rw [List.take_add_one, List.getElem?_eq_getElem hc, Option.toList_some, List.flatMap_append,
    List.length_append]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, serClause_length]
  omega

section Par

variable {b : Ex} {L : ℕ → List ℕ} {pre post : List ℕ} {x : QfIn}

theorem parAt_off (hL : L 0 = pre ++ serIn x ++ post) (hb : ∀ β, b.sem L β = pre.length)
    (β : List ℕ) : (gOffE b).sem L β = pre.length + 6 + x.pins.length + x.srcs.length := by
  have h4 := lay_head pre post x 4 (by omega)
  have hns := lay_ns pre post x
  simp only [gOffE, sem_addE, Ex.sem, hb, hL] at h4 hns ⊢
  rw [h4]
  simp only [List.getD_cons_succ, List.getD_cons_zero] at h4 ⊢
  rw [show pre.length + 5 + x.pins.length = pre.length + 5 + x.pins.length from rfl, hns]
  omega

theorem parAt_pos (hL : L 0 = pre ++ serIn x ++ post) (hb : ∀ β, b.sem L β = pre.length)
    (c : Ex) (β : List ℕ) (hc : c.sem L β ≤ x.G.length) :
    (posE b c).sem L β = pre.length + 6 + x.pins.length + x.srcs.length + 1 +
      ((x.G.take (c.sem L β)).flatMap serClause).length := by
  simp only [posE, Ex.sem, sem_addE, sem_mulE, List.getD_cons_succ, List.getD_cons_zero,
    parAt_off hL hb]
  rw [dfold_const (fun a => a + (1 + 2 * (L 0).getD a 0))]
  generalize c.sem L β = k at hc
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih (by omega), take_succ_flat _ _ (by omega)]
      have hl := lay_clause pre post x k (by omega) 0 (by simp [serClause_length])
      rw [hL]
      simp only [Nat.add_zero] at hl
      rw [hl]
      simp [serClause]
      omega

theorem clause_facts (hL : L 0 = pre ++ serIn x ++ post) (hb : ∀ β, b.sem L β = pre.length)
    (c : Ex) (β : List ℕ) (hc : c.sem L β < x.G.length) :
    (L 0).getD ((posE b c).sem L β) 0 = x.G[c.sem L β].length ∧
    (∀ j < x.G[c.sem L β].length,
      (L 0).getD ((posE b c).sem L β + (1 + 2 * j)) 0 = (x.G[c.sem L β].getD j (0, true)).1) ∧
    (∀ j < x.G[c.sem L β].length,
      (L 0).getD ((posE b c).sem L β + (2 + 2 * j)) 0 =
        bitNat (x.G[c.sem L β].getD j (0, true)).2) := by
  rw [parAt_pos hL hb c β hc.le, hL]
  refine ⟨?_, fun j hj => ?_, fun j hj => ?_⟩
  · have hl := lay_clause pre post x _ hc 0 (by simp [serClause_length])
    rw [Nat.add_zero] at hl
    rw [hl]
    rfl
  · have hl := lay_clause pre post x _ hc (1 + 2 * j) (by simp [serClause_length]; omega)
    rw [hl, show 1 + 2 * j = 2 * j + 1 by omega, serClause, List.getD_cons_succ]
    exact (lits_getD _ j hj).1
  · have hl := lay_clause pre post x _ hc (2 + 2 * j) (by simp [serClause_length]; omega)
    rw [hl, show 2 + 2 * j = 2 * j + 1 + 1 by omega, serClause, List.getD_cons_succ]
    exact (lits_getD _ j hj).2

theorem parAt_ok (hL : L 0 = pre ++ serIn x ++ post) (hb : ∀ β, b.sem L β = pre.length) :
    ParOK (parAt b) L x.s x.n x.G.length (clauseOf x.G) := by
  have hh := fun i hi => lay_head pre post x i hi
  refine ⟨fun β => ?_, fun β => ?_, fun β => ?_, fun β => ?_, fun c j β hc => ?_,
    fun c j β hc => ?_⟩
  · have := hh 0 (by omega)
    simp only [parAt, Ex.sem, hb, hL]
    simpa using this
  · have := hh 1 (by omega)
    simp only [parAt, Ex.sem, sem_addE, hb, hL]
    simpa using this
  · have := lay_m pre post x
    simp only [parAt, Ex.sem, parAt_off hL hb, hL]
    exact this
  · have := hh 2 (by omega)
    simp only [parAt, Ex.sem, sem_addE, hb, hL]
    simpa using this
  · obtain ⟨f0, f1, -⟩ := clause_facts hL hb c β hc
    have ec : clauseOf x.G (c.sem L β) = x.G[c.sem L β] := List.getD_eq_getElem _ _ hc
    simp only [parAt, litV, Ex.sem, sem_ltE, sem_addE, f0, ec]
    by_cases hj : j < x.G[c.sem L β].length
    · rw [ite_eq_left hj, ite_eq_right one_ne_zero, f1 j hj]
    · rw [ite_eq_right hj, ite_eq_left rfl, List.getD_eq_default _ _ (by omega)]
  · obtain ⟨f0, -, f2⟩ := clause_facts hL hb c β hc
    have ec : clauseOf x.G (c.sem L β) = x.G[c.sem L β] := List.getD_eq_getElem _ _ hc
    simp only [parAt, litS, Ex.sem, sem_ltE, sem_addE, f0, ec]
    by_cases hj : j < x.G[c.sem L β].length
    · rw [ite_eq_left hj, ite_eq_right one_ne_zero, f2 j hj]
      cases (x.G[c.sem L β].getD j (0, true)).2 <;> rfl
    · rw [ite_eq_right hj, ite_eq_left rfl, List.getD_eq_default _ _ (by omega)]
      rfl

end Par

end B0016.Poly
