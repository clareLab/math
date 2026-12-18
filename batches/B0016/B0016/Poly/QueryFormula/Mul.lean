module

public import B0016.Poly.QueryFormula.Bits
public import B0016.Poly.QueryFormula.Size

@[expose] public section

namespace B0016.Poly

open B0016.Statements B0016 Polynomial

def dE : Ex := .get 0 (.num 0)

def PE : Ex := .get 0 (.num 1)

def tbE (x k : Ex) : Ex := bitE x k PE

def xorE (a b : Ex) : Ex := .ifz a (notE (notE b)) (notE b)

def andE (a b : Ex) : Ex := .ifz a (.num 0) (notE (notE b))

def bsumE (w f : Ex) : Ex :=
  .fold w (.num 0) (addE (.bv 1) (.ifz f (.num 0) (cpowE (.bv 0) PE)))

def remE (w j c R : Ex) : Ex :=
  bsumE w (xorE (.ifz (.bv 0) (lift 2 c) (tbE (lift 2 R) (subE (.bv 0) (.num 1))))
    (andE (tbE (lift 2 R) (subE (lift 2 w) (.num 1))) (tbE (lift 2 j) (.bv 0))))

def cbitE (k t : Ex) : Ex := .ifz (eqE t dE) (tbE k t) (.num 1)

def premE (w j k : Ex) : Ex :=
  .fold (addE dE (.num 1)) (.num 0) (remE (lift 2 w) (lift 2 j) (cbitE (lift 2 k) (.bv 0)) (.bv 1))

def allE (n g : Ex) : Ex := .fold n (.num 1) (mulE (.bv 1) (notE (notE g)))

def nsfE (k : Ex) : Ex :=
  allE (divE dE (.num 2)) (allE (cpowE (addE (.bv 0) (.num 1)) PE)
    (premE (addE (.bv 2) (.num 1)) (.bv 0) (lift 4 k)))

def modIdxE : Ex := .fold PE (.num 0) (.ifz (nsfE (.bv 0)) (.bv 1) (.bv 0))

def xmulE (M A B : Ex) : Ex :=
  .fold dE (.num 0) (bsumE dE (xorE (xorE (andE (.bv 0) (tbE (.bv 3) (subE (.bv 0) (.num 1))))
    (andE (tbE (.bv 3) (subE dE (.num 1))) (tbE (lift 4 M) (.bv 0))))
    (andE (tbE (lift 4 B) (.bv 2)) (tbE (lift 4 A) (.bv 0)))))

section Sem

variable {L : ℕ → List ℕ} {d : ℕ}

def DOK (L : ℕ → List ℕ) (d : ℕ) : Prop := (L 0).getD 0 0 = d ∧ (L 0).getD 1 0 = 2 ^ d

theorem dE_sem (h : DOK L d) (β : List ℕ) : dE.sem L β = d := h.1

theorem PE_sem (h : DOK L d) (β : List ℕ) : PE.sem L β = 2 ^ d := h.2

theorem dfold_congr (F G : ℕ → ℕ → ℕ) : ∀ m, (∀ i < m, ∀ a, F i a = G i a) → ∀ z,
    dfold F m z = dfold G m z
  | 0, _, _ => rfl
  | m + 1, h, z => by
      rw [dfold, dfold, h m (by omega) z, dfold_congr F G m (fun i hi a => h i (by omega) a)]

theorem tb_sem (h : DOK L d) (x k : Ex) (β : List ℕ) (hk : k.sem L β ≤ d) :
    decide ((tbE x k).sem L β ≠ 0) = (x.sem L β).testBit (k.sem L β) := by
  rw [tbE, sem_bitE, PE_sem h, bit_eq _ _ _ (Nat.pow_le_pow_right (by omega) hk)]
  split_ifs with hb <;> simp [hb]

theorem xor_sem (a b : Ex) (β : List ℕ) :
    decide ((xorE a b).sem L β ≠ 0) = (decide (a.sem L β ≠ 0) ^^ decide (b.sem L β ≠ 0)) := by
  simp only [xorE, Ex.sem, sem_notE]
  by_cases ha : a.sem L β = 0 <;> by_cases hb : b.sem L β = 0 <;> simp [ha, hb]

theorem and_sem (a b : Ex) (β : List ℕ) :
    decide ((andE a b).sem L β ≠ 0) = (decide (a.sem L β ≠ 0) && decide (b.sem L β ≠ 0)) := by
  simp only [andE, Ex.sem, sem_notE]
  by_cases ha : a.sem L β = 0 <;> by_cases hb : b.sem L β = 0 <;> simp [ha, hb]

theorem bsum_sem (h : DOK L d) (w f : Ex) (β : List ℕ) (F : ℕ → Bool)
    (hf : ∀ i < w.sem L β, ∀ a, decide (f.sem L (i :: a :: β) ≠ 0) = F i)
    (hw : w.sem L β ≤ d + 1) : (bsumE w f).sem L β = bsum (w.sem L β) F := by
  simp only [bsumE, Ex.sem, sem_addE, sem_cpowE, List.getD_cons_zero, List.getD_cons_succ,
    PE_sem h]
  rw [dfold_congr _ (fun i a => a + (if F i then 2 ^ i else 0)) _ (fun i hi a => ?_),
    dfold_sum, bsum]
  · simp
  · have := hf i hi a
    have hp : 2 ^ i ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) (by omega)
    by_cases h0 : f.sem L (i :: a :: β) = 0
    · simp only [h0, ne_eq, not_true_eq_false, decide_false] at this
      simp [h0, ← this]
    · simp only [h0, ne_eq, not_false_eq_true, decide_true] at this
      simp [h0, ← this, min_eq_left hp]

theorem rem_sem (h : DOK L d) (w j c R : Ex) (β : List ℕ) (hw : w.sem L β ≤ d)
    (hw0 : 0 < w.sem L β) :
    (remE w j c R).sem L β =
      remN (w.sem L β) (j.sem L β) (decide (c.sem L β ≠ 0)) (R.sem L β) := by
  rw [remE, bsum_sem h _ _ β _ (fun i hi a => ?_) (by omega), remN]
  have e1 := sem_lift2 R L i a β
  have e2 := sem_lift2 w L i a β
  have e3 := sem_lift2 j L i a β
  have e4 := sem_lift2 c L i a β
  have hb1 := tb_sem h (lift 2 R) (subE (lift 2 w) (.num 1)) (i :: a :: β)
    (by simp only [sem_subE, Ex.sem, e2]; omega)
  have hb2 := tb_sem h (lift 2 j) (.bv 0) (i :: a :: β) (by simp only [Ex.sem]; simp; omega)
  rw [xor_sem, and_sem, hb1, hb2]
  simp only [e1, e2, e3, sem_subE, Ex.sem, List.getD_cons_zero]
  by_cases hi0 : i = 0
  · subst hi0
    simp [e4]
  · have hb3 := tb_sem h (lift 2 R) (subE (.bv 0) (.num 1)) (i :: a :: β)
      (by simp only [sem_subE, Ex.sem]; simp; omega)
    simp only [sem_subE, Ex.sem, List.getD_cons_zero, e1] at hb3
    simp only [hi0, ite_false, hb3]

theorem cbit_sem (h : DOK L d) (k t : Ex) (β : List ℕ) (ht : t.sem L β ≤ d) :
    (cbitE k t).sem L β = bitNat (cbit d (k.sem L β) (t.sem L β)) := by
  have hb := tb_sem h k t β ht
  simp only [cbitE, Ex.sem, sem_eqE, dE_sem h, cbit]
  by_cases htd : t.sem L β = d
  · simp [htd, bitNat]
  · simp only [htd, ite_false, ite_true]
    rw [← hb]
    simp only [tbE, sem_bitE]
    have := Nat.mod_lt (k.sem L β / min (2 ^ t.sem L β) (PE.sem L β)) (show 0 < 2 by omega)
    rcases (show k.sem L β / min (2 ^ t.sem L β) (PE.sem L β) % 2 = 0 ∨
      k.sem L β / min (2 ^ t.sem L β) (PE.sem L β) % 2 = 1 by omega) with e | e <;>
      simp [e, bitNat]

theorem prem_sem (h : DOK L d) (w j k : Ex) (β : List ℕ) (hw : w.sem L β ≤ d)
    (hw0 : 0 < w.sem L β) :
    (premE w j k).sem L β = premN (w.sem L β) (j.sem L β) d (k.sem L β) := by
  simp only [premE, Ex.sem, sem_addE, dE_sem h]
  rw [premN]
  apply dfold_congr
  intro t ht R
  rw [rem_sem h _ _ _ _ _ (by rw [sem_lift2]; exact hw) (by rw [sem_lift2]; exact hw0),
    sem_lift2, sem_lift2, cbit_sem h _ _ _ (by simp [Ex.sem]; omega), sem_lift2]
  simp [Ex.sem, bitNat]

theorem dfold_prod (b : ℕ → ℕ) : ∀ m z, dfold (fun i a => a * b i) m z =
    z * ((List.range m).map b).prod
  | 0, z => by simp [dfold]
  | m + 1, z => by
      rw [dfold, dfold_prod b m, List.range_succ, List.map_append, List.prod_append]
      simp
      ring

theorem prod_ind (G : ℕ → Bool) : ∀ m, ((List.range m).map fun i => if G i then 1 else 0).prod =
    if ∀ i < m, G i = true then 1 else 0
  | 0 => by simp
  | m + 1 => by
      rw [List.range_succ, List.map_append, List.prod_append, prod_ind G m]
      by_cases hm : G m
      · simp only [hm, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
          ite_true]
        congr 1
        apply propext
        constructor
        · intro hall i hi
          rcases Nat.lt_or_ge i m with h | h
          · exact hall i h
          · rw [show i = m by omega]
            exact hm
        · intro hall i hi
          exact hall i (by omega)
      · simp only [hm, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
          ite_false, Bool.false_eq_true, mul_zero]
        rw [ite_eq_right (fun hall => hm (by simpa using hall m (by omega)))]

theorem all_sem (n g : Ex) (β : List ℕ) (G : ℕ → Bool)
    (hg : ∀ i < n.sem L β, ∀ a, decide (g.sem L (i :: a :: β) ≠ 0) = G i) :
    (allE n g).sem L β = if ∀ i < n.sem L β, G i = true then 1 else 0 := by
  simp only [allE, Ex.sem, sem_mulE, sem_notE, List.getD_cons_succ, List.getD_cons_zero]
  rw [dfold_congr _ (fun i a => a * (if G i then 1 else 0)) _ (fun i hi a => ?_), dfold_prod,
    one_mul, prod_ind]
  have := hg i hi a
  by_cases h0 : g.sem L (i :: a :: β) = 0
  · simp only [h0, ne_eq, not_true_eq_false, decide_false] at this
    simp [h0, ← this]
  · simp only [h0, ne_eq, not_false_eq_true, decide_true] at this
    simp [h0, ← this]

theorem nsf_sem (h : DOK L d) (k : Ex) (β : List ℕ) :
    decide ((nsfE k).sem L β ≠ 0) = noSmallFactor d (k.sem L β) := by
  rw [noSmallFactor_eq, nsfE, all_sem _ _ β (fun e => (List.range (2 ^ (e + 1))).all fun j =>
    decide (premN (e + 1) j d (k.sem L β) ≠ 0)) (fun e he a => ?_)]
  · simp only [sem_divE, dE_sem h, Ex.sem]
    by_cases hall : ∀ i < d / 2, ((List.range (2 ^ (i + 1))).all fun j =>
      decide (premN (i + 1) j d (k.sem L β) ≠ 0)) = true
    · rw [ite_eq_left hall]
      simp only [ne_eq, one_ne_zero, not_false_eq_true, decide_true]
      symm
      rw [List.all_eq_true]
      intro e he
      exact hall e (List.mem_range.1 he)
    · rw [ite_eq_right hall]
      simp only [ne_eq, not_true_eq_false, decide_false]
      symm
      rw [Bool.eq_false_iff]
      intro hc
      apply hall
      intro i hi
      exact List.all_eq_true.1 hc i (List.mem_range.2 hi)
  · simp only [sem_divE, dE_sem h, Ex.sem] at he
    rw [all_sem _ _ _ (fun j => decide (premN (e + 1) j d (k.sem L β) ≠ 0)) (fun j hj a' => ?_)]
    · simp only [sem_cpowE, sem_addE, Ex.sem, List.getD_cons_zero, PE_sem h]
      rw [min_eq_left (Nat.pow_le_pow_right (by omega) (by omega))]
      by_cases hall : ∀ i < 2 ^ (e + 1), decide (premN (e + 1) i d (k.sem L β) ≠ 0) = true
      · rw [ite_eq_left hall]
        simp only [ne_eq, one_ne_zero, not_false_eq_true, decide_true]
        symm
        rw [List.all_eq_true]
        intro j hj
        exact hall j (List.mem_range.1 hj)
      · rw [ite_eq_right hall]
        simp only [ne_eq, not_true_eq_false, decide_false]
        symm
        rw [Bool.eq_false_iff]
        intro hc
        apply hall
        intro i hi
        exact List.all_eq_true.1 hc i (List.mem_range.2 hi)
    · rw [prem_sem h _ _ _ _ (by simp [Ex.sem]; omega) (by simp [Ex.sem])]
      simp [Ex.sem, sem_lift]

theorem modIdx_sem (h : DOK L d) (β : List ℕ) : modIdxE.sem L β = modIndex d := by
  simp only [modIdxE, Ex.sem, PE_sem h]
  rw [modIndex_eq]
  apply dfold_congr
  intro i _ x
  have := nsf_sem h (.bv 0) (i :: x :: β)
  simp only [Ex.sem, List.getD_cons_zero] at this
  by_cases hn : noSmallFactor d i
  · rw [hn] at this
    have h0 : (nsfE (.bv 0)).sem L (i :: x :: β) ≠ 0 := by simpa using this
    simp [h0, hn]
  · rw [Bool.not_eq_true] at hn
    rw [hn] at this
    have h0 : (nsfE (.bv 0)).sem L (i :: x :: β) = 0 := by simpa using this
    simp [h0, hn]

theorem tb_val (h : DOK L d) (x k : Ex) (β : List ℕ) (hk : k.sem L β ≤ d) :
    (tbE x k).sem L β = bitNat ((x.sem L β).testBit (k.sem L β)) := by
  rw [← tb_sem h x k β hk]
  simp only [tbE, sem_bitE]
  rcases (show x.sem L β / min (2 ^ k.sem L β) (PE.sem L β) % 2 = 0 ∨
    x.sem L β / min (2 ^ k.sem L β) (PE.sem L β) % 2 = 1 by omega) with e | e <;>
    simp [e, bitNat]

theorem xmul_sem (h : DOK L d) (M A B : Ex) (β : List ℕ) :
    (xmulE M A B).sem L β = fmulN d (M.sem L β) (A.sem L β) (B.sem L β) := by
  simp only [xmulE, Ex.sem, dE_sem h]
  rw [fmulN]
  apply dfold_congr
  intro k hk R
  rw [bsum_sem h _ _ _ _ (fun i hi a => ?_) (by rw [dE_sem h]; omega), dE_sem h, xmulN]
  rw [dE_sem h] at hi
  have l4 : ∀ e : Ex, (lift 4 e).sem L (i :: a :: k :: R :: β) = e.sem L β := fun e => by
    rw [sem_lift]
    rfl
  rw [xor_sem, xor_sem, and_sem, and_sem, and_sem,
    tb_sem h _ _ _ (by simp only [sem_subE, Ex.sem]; simp; omega),
    tb_sem h _ _ _ (by simp only [sem_subE, dE_sem h]; omega),
    tb_sem h _ _ _ (by simp only [Ex.sem]; simp; omega),
    tb_sem h _ _ _ (by simp only [Ex.sem]; simp; omega),
    tb_sem h _ _ _ (by simp only [Ex.sem]; simp; omega)]
  simp only [l4, sem_subE, Ex.sem, dE_sem h, List.getD_cons_zero, List.getD_cons_succ]

end Sem

theorem gd_dE : dE.Gd := gd_get 0 (gd_num 0)

theorem gd_PE : PE.Gd := gd_get 0 (gd_num 1)

theorem gd_tbE {x k : Ex} (hx : x.Gd) (hk : k.Gd) : (tbE x k).Gd := gd_bitE hx hk gd_PE

theorem gd_xorE {a b : Ex} (ha : a.Gd) (hb : b.Gd) : (xorE a b).Gd :=
  gd_ifz ha (gd_notE (gd_notE hb)) (gd_notE hb)

theorem gd_andE {a b : Ex} (ha : a.Gd) (hb : b.Gd) : (andE a b).Gd :=
  gd_ifz ha (gd_num 0) (gd_notE (gd_notE hb))

theorem PE_closed (L : ℕ → List ℕ) (β β' : List ℕ) : PE.sem L β = PE.sem L β' := rfl

theorem bsumE_le (w f : Ex) (L : ℕ → List ℕ) (β : List ℕ) :
    (bsumE w f).sem L β ≤ w.sem L β * PE.sem L β := by
  simp only [bsumE, Ex.sem]
  have key : ∀ m z, dfold (fun i a => (addE (.bv 1) (.ifz f (.num 0) (cpowE (.bv 0) PE))).sem L
      (i :: a :: β)) m z ≤ z + m * PE.sem L β := by
    intro m
    induction m with
    | zero => intro z; simp [dfold]
    | succ m ih =>
        intro z
        rw [dfold]
        refine le_trans (ih _) ?_
        simp only [sem_addE, Ex.sem, sem_cpowE, List.getD_cons_succ, List.getD_cons_zero,
          PE_closed L _ β]
        have : (if f.sem L (m :: z :: β) = 0 then 0 else min (2 ^ m) (PE.sem L β)) ≤
            PE.sem L β := by
          split_ifs <;> omega
        rw [Nat.add_mul, one_mul]
        omega
  have := key (w.sem L β) 0
  omega

theorem gd_bsumE {w f : Ex} (hw : w.Gd) (hf : f.Gd) : (bsumE w f).Gd := by
  refine gd_fold hw (gd_num 0) (gd_addE (gd_bv 1) (gd_ifz hf (gd_num 0)
    (gd_cpowE (gd_bv 0) gd_PE))) ?_
  obtain ⟨pw, hpw⟩ := hw.bound
  obtain ⟨pP, hpP⟩ := gd_PE.bound
  refine ⟨pw * pP, fun V L β hβ hL => ⟨fun i a => a ≤ (w.sem L β - i) * PE.sem L β,
    by simp [Ex.sem], fun i a h => ?_, fun i hi a ha => ?_⟩⟩
  · have h1 := hpw V L β hβ hL
    have h2 := hpP V L β hβ hL
    simp only [Polynomial.eval_mul]
    exact le_trans h (Nat.mul_le_mul (by omega) h2)
  · simp only [sem_addE, Ex.sem, sem_cpowE, List.getD_cons_succ, List.getD_cons_zero,
      PE_closed L _ β]
    have : (if f.sem L (i :: a :: β) = 0 then 0 else min (2 ^ i) (PE.sem L β)) ≤
        PE.sem L β := by
      split_ifs <;> omega
    have e1 : w.sem L β - i = (w.sem L β - (i + 1)) + 1 := by omega
    rw [e1, Nat.add_mul, one_mul]
    omega

theorem gd_remE {w j c R : Ex} (hw : w.Gd) (hj : j.Gd) (hc : c.Gd) (hR : R.Gd) :
    (remE w j c R).Gd := by
  unfold remE
  exact gd_bsumE hw (gd_xorE (gd_ifz (gd_bv 0) (gd_lift hc 2)
    (gd_tbE (gd_lift hR 2) (gd_subE (gd_bv 0) (gd_num 1))))
    (gd_andE (gd_tbE (gd_lift hR 2) (gd_subE (gd_lift hw 2) (gd_num 1)))
      (gd_tbE (gd_lift hj 2) (gd_bv 0))))

theorem gd_cbitE {k t : Ex} (hk : k.Gd) (ht : t.Gd) : (cbitE k t).Gd :=
  gd_ifz (gd_eqE ht gd_dE) (gd_tbE hk ht) (gd_num 1)

theorem gd_premE {w j k : Ex} (hw : w.Gd) (hj : j.Gd) (hk : k.Gd) : (premE w j k).Gd := by
  refine gd_fold (gd_addE gd_dE (gd_num 1)) (gd_num 0) (gd_remE (gd_lift hw 2) (gd_lift hj 2)
    (gd_cbitE (gd_lift hk 2) (gd_bv 0)) (gd_bv 1)) ?_
  obtain ⟨pw, hpw⟩ := hw.bound
  obtain ⟨pP, hpP⟩ := gd_PE.bound
  refine ⟨pw * pP, fun V L β hβ hL => ⟨fun _ a => a ≤ pw.eval V * pP.eval V, by simp [Ex.sem],
    fun i a h => by simpa using h, fun i hi a ha => ?_⟩⟩
  have h2 := hpw V L β hβ hL
  have h3 := hpP V L β hβ hL
  rw [remE]
  refine le_trans (bsumE_le _ _ L _) ?_
  rw [sem_lift2, PE_closed L _ β]
  exact Nat.mul_le_mul h2 h3

theorem gd_allE {n g : Ex} (hn : n.Gd) (hg : g.Gd) : (allE n g).Gd := by
  refine gd_fold hn (gd_num 1) (gd_mulE (gd_bv 1) (gd_notE (gd_notE hg))) ⟨1, fun V L β _ _ =>
    ⟨fun _ a => a ≤ 1, by simp [Ex.sem], fun _ a h => by simpa using h, fun i _ a ha => ?_⟩⟩
  simp only [sem_mulE, sem_notE, Ex.sem, List.getD_cons_succ, List.getD_cons_zero]
  split_ifs <;> omega

theorem gd_nsfE {k : Ex} (hk : k.Gd) : (nsfE k).Gd :=
  gd_allE (gd_divE gd_dE (gd_num 2)) (gd_allE (gd_cpowE (gd_addE (gd_bv 0) (gd_num 1)) gd_PE)
    (gd_premE (gd_addE (gd_bv 2) (gd_num 1)) (gd_bv 0) (gd_lift hk 4)))

theorem gd_modIdxE : modIdxE.Gd := by
  refine gd_fold gd_PE (gd_num 0) (gd_ifz (gd_nsfE (gd_bv 0)) (gd_bv 1) (gd_bv 0)) ?_
  obtain ⟨pP, hpP⟩ := gd_PE.bound
  refine ⟨pP, fun V L β hβ hL => ⟨fun _ a => a ≤ PE.sem L β, by simp [Ex.sem],
    fun i a h => le_trans h (hpP V L β hβ hL), fun i hi a ha => ?_⟩⟩
  simp only [Ex.sem, List.getD_cons_succ, List.getD_cons_zero]
  split_ifs <;> omega

theorem gd_xmulE {M A B : Ex} (hM : M.Gd) (hA : A.Gd) (hB : B.Gd) : (xmulE M A B).Gd := by
  have hM' := gd_lift hM 4
  have hA' := gd_lift hA 4
  have hB' := gd_lift hB 4
  refine gd_fold gd_dE (gd_num 0) (gd_bsumE gd_dE (gd_xorE (gd_xorE (gd_andE (gd_bv 0)
    (gd_tbE (gd_bv 3) (gd_subE (gd_bv 0) (gd_num 1)))) (gd_andE (gd_tbE (gd_bv 3)
      (gd_subE gd_dE (gd_num 1))) (gd_tbE hM' (gd_bv 0)))) (gd_andE (gd_tbE hB' (gd_bv 2))
        (gd_tbE hA' (gd_bv 0))))) ?_
  obtain ⟨pd, hpd⟩ := gd_dE.bound
  obtain ⟨pP, hpP⟩ := gd_PE.bound
  refine ⟨pd * pP, fun V L β hβ hL => ⟨fun _ a => a ≤ pd.eval V * pP.eval V, by simp [Ex.sem],
    fun i a h => by simpa using h, fun i hi a ha => ?_⟩⟩
  refine le_trans (bsumE_le _ _ L _) (Nat.mul_le_mul ?_ ?_)
  · exact le_trans (by rfl) (hpd V L β hβ hL)
  · exact le_trans (by rfl) (hpP V L β hβ hL)

end B0016.Poly
