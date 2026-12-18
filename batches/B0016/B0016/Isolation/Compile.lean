module

public import B0016.QueryFormula.Shape
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace B0016

open B0016.Statements

theorem iso_ext_lt {n : ℕ} (x : Fin n → Bool) {i : ℕ} (h : i < n) : ext x i = x ⟨i, h⟩ := by
  simp only [ext, dite_eq_left h]

theorem iso_ext_fin {n : ℕ} (x : Fin n → Bool) (i : Fin n) : ext x i = x i :=
  iso_ext_lt x i.isLt

theorem iso_holds_congr {F : CNF} {a a' : ℕ → Bool} (h : ∀ c ∈ F, ∀ l ∈ c, a l.1 = a' l.1) :
    holds a F = holds a' F := by
  induction F with
  | nil => rfl
  | cons c F ih =>
    rw [holds_cons, holds_cons, ih (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))]
    have e : ∀ d : Clause, (∀ l ∈ d, a l.1 = a' l.1) → d.any (litVal a) = d.any (litVal a') := by
      intro d
      induction d with
      | nil => intro _; rfl
      | cons l d ihd =>
        intro hd
        rw [List.any_cons, List.any_cons, ihd fun l' hl' => hd l' (List.mem_cons_of_mem _ hl')]
        congr 1
        show (a l.1 == l.2) = (a' l.1 == l.2)
        rw [hd l (by simp)]
    rw [e c (h c (by simp))]

theorem iso_mul_add_lt {j k m i : ℕ} (hj : j < k) (hi : i < m) : j * m + i < k * m := by
  have := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hj)
  rw [Nat.succ_mul] at this
  omega

def isoSum (f g : ℕ → Bool) (i : ℕ) : Bool := ∑ t ∈ Finset.range (i + 1), (f t && g t)

theorem isoSum_zero (f g : ℕ → Bool) : isoSum f g 0 = (f 0 && g 0) := by
  simp [isoSum]

theorem isoSum_succ (f g : ℕ → Bool) (i : ℕ) :
    isoSum f g (i + 1) = (isoSum f g i ^^ (f (i + 1) && g (i + 1))) := by
  rw [isoSum, Finset.sum_range_succ]
  rfl

theorem isoSum_congr {f g g' : ℕ → Bool} {i : ℕ} (h : ∀ t ≤ i, g t = g' t) :
    isoSum f g i = isoSum f g' i := by
  unfold isoSum
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [h t (by have := Finset.mem_range.1 ht; omega)]

def isoRow (n : ℕ) (π : ℕ → Bool) (j i : ℕ) : Bool := π (j * n + i)

def isoTail (n : ℕ) (π a : ℕ → Bool) (j r : ℕ) : Bool :=
  if r < n then (isoRow n π j r && a r) else isoSum (isoRow n π j) a (r + 1 - n)

def isoSize (n k : ℕ) : ℕ := n + k * n + k + k * (2 * n - 1)

def isoVal (n k : ℕ) (π a : ℕ → Bool) (p : ℕ) : Bool :=
  if p < n then a p
  else if p < n + k * n + k then π (p - n)
  else isoTail n π a ((p - (n + k * n + k)) / (2 * n - 1)) ((p - (n + k * n + k)) % (2 * n - 1))

def isoExt (n k : ℕ) (π : ℕ → Bool) (x : Fin n → Bool) : Fin (isoSize n k) → Bool :=
  fun v => isoVal n k π (ext x) v.val

theorem isoForm_snd (n k : ℕ) (F : CNF) :
    (isoForm n k F).2.1 = F ++ (List.range k).flatMap (checkCl n k) := rfl

theorem iso_le_size (n k : ℕ) : n ≤ isoSize n k := by
  unfold isoSize
  omega

theorem iso_prodVar_ge (n k j i : ℕ) : n + k * n + k ≤ prodVar n k j i := by
  unfold prodVar
  omega

theorem iso_prodVar_lt {n k j i : ℕ} (hj : j < k) (hi : i < 2 * n - 1) :
    prodVar n k j i < isoSize n k := by
  have := iso_mul_add_lt hj hi
  unfold prodVar isoSize
  omega

theorem iso_sumVar {n k j i : ℕ} (hi : i < n) :
    ∃ r < 2 * n - 1, sumVar n k j i = prodVar n k j r := by
  unfold sumVar
  split_ifs
  · exact ⟨0, by omega, rfl⟩
  · exact ⟨n - 1 + i, by omega, rfl⟩

theorem isoVal_low {n k : ℕ} {π a : ℕ → Bool} (p : ℕ) (hp : p < n) : isoVal n k π a p = a p := by
  unfold isoVal
  rw [ite_eq_left hp]

theorem isoVal_mid {n k : ℕ} {π a : ℕ → Bool} (p : ℕ) (h1 : n ≤ p) (h2 : p < n + k * n + k) :
    isoVal n k π a p = π (p - n) := by
  unfold isoVal
  rw [ite_eq_right (show ¬ p < n by omega), ite_eq_left h2]

theorem isoVal_coef {n k : ℕ} {π a : ℕ → Bool} (j i : ℕ) (hj : j < k) (hi : i < n) :
    isoVal n k π a (coefVar n j i) = isoRow n π j i := by
  have h1 := iso_mul_add_lt hj hi
  unfold isoVal coefVar isoRow
  rw [ite_eq_right (show ¬ n + j * n + i < n by omega),
    ite_eq_left (show n + j * n + i < n + k * n + k by omega)]
  congr 1
  omega

theorem isoVal_rhs {n k : ℕ} {π a : ℕ → Bool} (j : ℕ) (hj : j < k) :
    isoVal n k π a (rhsVar n k j) = π (k * n + j) := by
  unfold isoVal rhsVar
  rw [ite_eq_right (show ¬ n + k * n + j < n by omega),
    ite_eq_left (show n + k * n + j < n + k * n + k by omega)]
  congr 1
  omega

theorem isoVal_prod {n k : ℕ} {π a : ℕ → Bool} (j i : ℕ) (hi : i < 2 * n - 1) :
    isoVal n k π a (prodVar n k j i) = isoTail n π a j i := by
  have e : prodVar n k j i - (n + k * n + k) = i + j * (2 * n - 1) := by
    unfold prodVar
    omega
  have h0 : ¬ prodVar n k j i < n := by
    unfold prodVar
    omega
  have h0' : ¬ prodVar n k j i < n + k * n + k := by
    unfold prodVar
    omega
  unfold isoVal
  rw [ite_eq_right h0, ite_eq_right h0', e, Nat.add_mul_div_right _ _ (show 0 < 2 * n - 1 by omega),
    Nat.div_eq_of_lt hi, Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]

theorem isoVal_sum {n k : ℕ} {π a : ℕ → Bool} (hn : 1 ≤ n) (j i : ℕ) (hi : i < n) :
    isoVal n k π a (sumVar n k j i) = isoSum (isoRow n π j) a i := by
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · rw [sumVar, ite_eq_left rfl, isoVal_prod j 0 (by omega), isoTail,
      ite_eq_left (show 0 < n by omega),
      isoSum_zero]
  · rw [sumVar, ite_eq_right (show i ≠ 0 by omega), isoVal_prod j (n - 1 + i) (by omega), isoTail,
      ite_eq_right (show ¬ n - 1 + i < n by omega), show n - 1 + i + 1 - n = i by omega]

theorem isoVal_congr {n k : ℕ} {π a a' : ℕ → Bool} (hn : 1 ≤ n) (h : ∀ i < n, a i = a' i)
    (p : ℕ) : isoVal n k π a p = isoVal n k π a' p := by
  have hr := Nat.mod_lt (p - (n + k * n + k)) (show 0 < 2 * n - 1 by omega)
  unfold isoVal isoTail
  split_ifs with h1 h2 h3
  · exact h p h1
  · rfl
  · rw [h _ h3]
  · exact isoSum_congr fun t ht => h t (by omega)

theorem isoPins_coef {n k : ℕ} (c : Fin k → Fin n → Bool) (b : Fin k → Bool) (j : Fin k)
    (i : Fin n) : isoPins c b (j * n + i) = c j i := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have h1 : (j : ℕ) * n + i < k * n := iso_mul_add_lt j.isLt i.isLt
  have h2 : ((j : ℕ) * n + i) / n = j := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt i.isLt, Nat.zero_add]
  have h3 : ((j : ℕ) * n + i) % n = i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
  simp [isoPins, h1, h2, h3, iso_ext_fin]

theorem isoPins_rhs {n k : ℕ} (c : Fin k → Fin n → Bool) (b : Fin k → Bool) (j : Fin k) :
    isoPins c b (k * n + j) = b j := by
  simp [isoPins, iso_ext_fin]

theorem iso_dot {n k : ℕ} (hn : 1 ≤ n) (c : Fin k → Fin n → Bool) (b : Fin k → Bool) (j : Fin k)
    (x : Fin n → Bool) :
    ∑ i, (c j i && x i) = isoSum (isoRow n (isoPins c b) j) (ext x) (n - 1) := by
  have h : ∀ i : Fin n, (c j i && x i) = (isoRow n (isoPins c b) j i && ext x i) := by
    intro i
    rw [isoRow, isoPins_coef, iso_ext_fin]
  rw [Fintype.sum_congr _ _ h, isoSum, Nat.sub_add_cancel hn]
  exact Fin.sum_univ_eq_sum_range (fun i => isoRow n (isoPins c b) j i && ext x i) n

theorem iso_holds_checkCl (a : ℕ → Bool) (n k j : ℕ) :
    holds a (checkCl n k j) = true ↔
      (∀ i < n, a (prodVar n k j i) = (a (coefVar n j i) && a i)) ∧
      (∀ i < n - 1,
        a (sumVar n k j (i + 1)) = (a (sumVar n k j i) ^^ a (prodVar n k j (i + 1)))) ∧
      a (sumVar n k j (n - 1)) = a (rhsVar n k j) := by
  simp only [checkCl, holds_append, holds_flatMap, Bool.and_eq_true, List.all_eq_true,
    List.mem_range, holds_andCl, holds_xorCl, holds_eqCl, beq_iff_eq, and_assoc]

theorem iso_holds_form (a : ℕ → Bool) (n k : ℕ) (F : CNF) :
    holds a (isoForm n k F).2.1 = true ↔
      holds a F = true ∧ ∀ j < k, holds a (checkCl n k j) = true := by
  simp only [isoForm, holds_append, holds_flatMap, Bool.and_eq_true, List.all_eq_true,
    List.mem_range]

theorem iso_pinned_iff {N n k : ℕ} (π : ℕ → Bool) (w : Fin N → Bool) :
    Pinned N (isoPinList n k) π w ↔ ∀ p < k * n + k, ext w (n + p) = π p := by
  unfold Pinned
  have hl : (isoPinList n k).length = k * n + k := by simp [isoPinList]
  have hg : ∀ p < k * n + k, (isoPinList n k).getD p 0 = n + p := by
    intro p hp
    simp [isoPinList, List.getD_eq_getElem?_getD, hp]
  constructor
  · intro h p hp
    rw [← hg p hp]
    exact h p (by rw [hl]; exact hp)
  · intro h p hp
    rw [hl] at hp
    rw [hg p hp]
    exact h p hp

theorem iso_key {n k : ℕ} {F : CNF} (hn : 1 ≤ n) (π a : ℕ → Bool) :
    (holds a (isoForm n k F).2.1 = true ∧ ∀ p < k * n + k, a (n + p) = π p) ↔
      (holds a F = true ∧ (∀ j < k, isoSum (isoRow n π j) a (n - 1) = π (k * n + j)) ∧
        ∀ p, n ≤ p → p < isoSize n k → a p = isoVal n k π a p) := by
  rw [iso_holds_form]
  constructor
  · rintro ⟨⟨hF, hc⟩, hp⟩
    have hcoef : ∀ j < k, ∀ i < n, a (coefVar n j i) = isoRow n π j i := by
      intro j hj i hi
      have h1 := iso_mul_add_lt hj hi
      rw [show coefVar n j i = n + (j * n + i) by unfold coefVar; omega,
        hp (j * n + i) (by omega)]
      rfl
    have hrhs : ∀ j < k, a (rhsVar n k j) = π (k * n + j) := by
      intro j hj
      rw [show rhsVar n k j = n + (k * n + j) by unfold rhsVar; omega, hp (k * n + j) (by omega)]
    have hprod : ∀ j < k, ∀ i < n, a (prodVar n k j i) = (isoRow n π j i && a i) := by
      intro j hj i hi
      rw [((iso_holds_checkCl a n k j).1 (hc j hj)).1 i hi, hcoef j hj i hi]
    have hsum : ∀ j < k, ∀ i < n, a (sumVar n k j i) = isoSum (isoRow n π j) a i := by
      intro j hj i
      induction i with
      | zero =>
        intro _
        rw [sumVar, ite_eq_left rfl, hprod j hj 0 (by omega), isoSum_zero]
      | succ i ih =>
        intro hi
        rw [((iso_holds_checkCl a n k j).1 (hc j hj)).2.1 i (by omega), ih (by omega),
          hprod j hj (i + 1) hi, isoSum_succ]
    refine ⟨hF, fun j hj => ?_, fun p hp1 hp2 => ?_⟩
    · rw [← hsum j hj (n - 1) (by omega), ((iso_holds_checkCl a n k j).1 (hc j hj)).2.2,
        hrhs j hj]
    · by_cases hpm : p < n + k * n + k
      · have e := hp (p - n) (by omega)
        rw [Nat.add_sub_cancel' hp1] at e
        rw [e, isoVal_mid p hp1 hpm]
      · have hm : 0 < 2 * n - 1 := by omega
        obtain ⟨j, r, hj, hr, rfl⟩ :
            ∃ j r, j < k ∧ r < 2 * n - 1 ∧ p = prodVar n k j r := by
          refine ⟨(p - (n + k * n + k)) / (2 * n - 1), (p - (n + k * n + k)) % (2 * n - 1), ?_,
            Nat.mod_lt _ hm, ?_⟩
          · rw [Nat.div_lt_iff_lt_mul hm]
            unfold isoSize at hp2
            omega
          · have hd := Nat.div_add_mod (p - (n + k * n + k)) (2 * n - 1)
            rw [Nat.mul_comm (2 * n - 1)] at hd
            unfold prodVar
            omega
        rw [isoVal_prod j r hr, isoTail]
        split_ifs with hrn
        · exact hprod j hj r hrn
        · have e := hsum j hj (r + 1 - n) (by omega)
          rwa [sumVar, ite_eq_right (show r + 1 - n ≠ 0 by omega),
            show n - 1 + (r + 1 - n) = r by omega] at e
  · rintro ⟨hF, hs, hv⟩
    have hprod : ∀ j < k, ∀ i < 2 * n - 1, a (prodVar n k j i) = isoTail n π a j i := by
      intro j hj i hi
      have := iso_prodVar_ge n k j i
      rw [hv (prodVar n k j i) (by omega) (iso_prodVar_lt hj hi), isoVal_prod j i hi]
    have hcoef : ∀ j < k, ∀ i < n, a (coefVar n j i) = isoRow n π j i := by
      intro j hj i hi
      have h1 := iso_mul_add_lt hj hi
      rw [hv (coefVar n j i) (by unfold coefVar; omega) (by unfold coefVar isoSize; omega),
        isoVal_coef j i hj hi]
    have hrhs : ∀ j < k, a (rhsVar n k j) = π (k * n + j) := by
      intro j hj
      rw [hv (rhsVar n k j) (by unfold rhsVar; omega) (by unfold rhsVar isoSize; omega),
        isoVal_rhs j hj]
    have hsum : ∀ j < k, ∀ i < n, a (sumVar n k j i) = isoSum (isoRow n π j) a i := by
      intro j hj i hi
      obtain ⟨r, hr, e⟩ := iso_sumVar (k := k) (j := j) hi
      have := iso_prodVar_ge n k j r
      rw [hv (sumVar n k j i) (by rw [e]; omega) (by rw [e]; exact iso_prodVar_lt hj hr),
        isoVal_sum hn j i hi]
    refine ⟨⟨hF, fun j hj => (iso_holds_checkCl a n k j).2 ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩⟩,
      fun p hp => ?_⟩
    · rw [hprod j hj i (by omega), isoTail, ite_eq_left hi, hcoef j hj i hi]
    · rw [hsum j hj (i + 1) (by omega), hsum j hj i (by omega), hprod j hj (i + 1) (by omega),
        isoTail, ite_eq_left (show i + 1 < n by omega), isoSum_succ]
    · rw [hsum j hj (n - 1) (by omega), hs j hj, hrhs j hj]
    · rw [hv (n + p) (by omega) (by unfold isoSize; omega),
        isoVal_mid (k := k) (n + p) (by omega) (by omega), Nat.add_sub_cancel_left]

theorem isoExt_val {n k : ℕ} (π : ℕ → Bool) (x : Fin n → Bool) {p : ℕ} (hp : p < isoSize n k) :
    ext (isoExt n k π x) p = isoVal n k π (ext x) p := by
  rw [iso_ext_lt _ hp]
  rfl

theorem isoExt_low {n k : ℕ} (π : ℕ → Bool) (x : Fin n → Bool) {i : ℕ} (hi : i < n) :
    ext (isoExt n k π x) i = ext x i := by
  rw [isoExt_val π x (lt_of_lt_of_le hi (iso_le_size n k)), isoVal_low i hi]

theorem iso_solution_aux {n k : ℕ} {F : CNF} (hn : 1 ≤ n) (hF : Exact3 n F)
    (c : Fin k → Fin n → Bool) (b : Fin k → Bool) (w : Fin (isoSize n k) → Bool) :
    (Solution (isoSize n k) (isoForm n k F).2.1 w ∧
        Pinned (isoSize n k) (isoPinList n k) (isoPins c b) w) ↔
      ∃ x : Fin n → Bool, Solution n F x ∧ (∀ j, ∑ i, (c j i && x i) = b j) ∧
        w = isoExt n k (isoPins c b) x := by
  unfold Solution
  rw [iso_pinned_iff, iso_key hn]
  constructor
  · rintro ⟨hF', hs, hv⟩
    let x : Fin n → Bool := fun i => ext w i
    have hx : ∀ i < n, ext x i = ext w i := fun i hi => by rw [iso_ext_lt x hi]
    refine ⟨x, ?_, fun j => ?_, ?_⟩
    · rw [iso_holds_congr (a' := ext w) fun c hc l hl => hx _ ((hF c hc).2.2 l hl)]
      exact hF'
    · rw [iso_dot hn c b j x, isoSum_congr (g' := ext w) fun t ht => hx t (by omega),
        hs j j.isLt, isoPins_rhs]
    · funext v
      show w v = isoVal n k (isoPins c b) (ext x) v
      rw [← iso_ext_fin w v, isoVal_congr hn hx]
      by_cases hvn : (v : ℕ) < n
      · rw [isoVal_low _ hvn]
      · exact hv v (by omega) v.isLt
  · rintro ⟨x, hx, hs, rfl⟩
    have hlow : ∀ i < n, ext (isoExt n k (isoPins c b) x) i = ext x i :=
      fun i hi => isoExt_low _ x hi
    refine ⟨?_, fun j hj => ?_, fun p hp1 hp2 => ?_⟩
    · rw [iso_holds_congr (a' := ext x) fun c hc l hl => hlow _ ((hF c hc).2.2 l hl)]
      exact hx
    · obtain ⟨j, rfl⟩ : ∃ j' : Fin k, (j' : ℕ) = j := ⟨⟨j, hj⟩, rfl⟩
      rw [isoSum_congr (g' := ext x) fun t ht => hlow t (by omega), ← iso_dot hn c b j x, hs,
        isoPins_rhs]
    · rw [isoExt_val _ x hp2, isoVal_congr hn hlow]

theorem iso_solution {n k : ℕ} {F : CNF} (hn : 1 ≤ n) (hF : Exact3 n F)
    (c : Fin k → Fin n → Bool) (b : Fin k → Bool) (w : Fin (isoForm n k F).1 → Bool) :
    (Solution (isoForm n k F).1 (isoForm n k F).2.1 w ∧
        Pinned (isoForm n k F).1 (isoForm n k F).2.2 (isoPins c b) w) ↔
      ∃ x : Fin n → Bool, Solution n F x ∧ (∀ j, ∑ i, (c j i && x i) = b j) ∧
        w = isoExt n k (isoPins c b) x := by
  exact iso_solution_aux hn hF c b w

theorem iso_unique {n k : ℕ} {F : CNF} (hn : 1 ≤ n) (hF : Exact3 n F)
    (c : Fin k → Fin n → Bool) (b : Fin k → Bool) (x : Fin n → Bool) (hx : Solution n F x)
    (hs : ∀ j, ∑ i, (c j i && x i) = b j)
    (hu : ∀ y : Fin n → Bool, Solution n F y → (∀ j, ∑ i, (c j i && y i) = b j) → y = x) :
    UniquePinned (isoForm n k F).1 (isoForm n k F).2.1 (isoForm n k F).2.2 (isoPins c b)
      (isoExt n k (isoPins c b) x) := by
  have h := (iso_solution hn hF c b (isoExt n k (isoPins c b) x)).2 ⟨x, hx, hs, rfl⟩
  refine ⟨h.1, h.2, fun y hy hp => ?_⟩
  obtain ⟨x', hx', hs', rfl⟩ := (iso_solution hn hF c b y).1 ⟨hy, hp⟩
  rw [hu x' hx' hs']

theorem iso_unsat {n k : ℕ} {F : CNF} (h : ¬ Sat F) (π : ℕ → Bool)
    (w : Fin (isoForm n k F).1 → Bool) :
    ¬ (Solution (isoForm n k F).1 (isoForm n k F).2.1 w ∧
      Pinned (isoForm n k F).1 (isoForm n k F).2.2 π w) := by
  rintro ⟨hw, -⟩
  exact h ⟨ext w, ((iso_holds_form (ext w) n k F).1 hw).1⟩

theorem iso_exact3 {n k : ℕ} {F : CNF} (hn : 1 ≤ n) (hF : Exact3 n F) :
    Exact3 (isoForm n k F).1 (isoForm n k F).2.1 := by
  show Exact3 (isoSize n k) (F ++ (List.range k).flatMap (checkCl n k))
  refine exact3_append (exact3_mono (iso_le_size n k) hF) (exact3_flatMap fun j hj => ?_)
  rw [List.mem_range] at hj
  refine exact3_append (exact3_append (exact3_flatMap fun i hi => ?_)
    (exact3_flatMap fun i hi => ?_)) (exact3_eqCl ?_)
  · rw [List.mem_range] at hi
    have h1 := iso_mul_add_lt hj hi
    have h2 := iso_mul_add_lt hj (show i < 2 * n - 1 by omega)
    apply exact3_andCl
    unfold prodVar coefVar rhsVar isoSize
    omega
  · rw [List.mem_range] at hi
    have h2 := iso_mul_add_lt hj (show n + i < 2 * n - 1 by omega)
    have e1 : sumVar n k j (i + 1) = prodVar n k j (n + i) := by
      rw [sumVar, ite_eq_right (show i + 1 ≠ 0 by omega)]
      congr 1
      omega
    apply exact3_xorCl
    rw [e1]
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · rw [show sumVar n k j 0 = prodVar n k j 0 by rw [sumVar, ite_eq_left rfl]]
      unfold prodVar isoSize
      omega
    · rw [show sumVar n k j i = prodVar n k j (n - 1 + i) by
        rw [sumVar, ite_eq_right (show i ≠ 0 by omega)]]
      unfold prodVar isoSize
      omega
  · have h2 := iso_mul_add_lt hj (show n - 1 + (n - 1) < 2 * n - 1 by omega)
    have h3 := iso_mul_add_lt hj (show 0 < 2 * n - 1 by omega)
    unfold sumVar prodVar rhsVar isoSize
    split_ifs <;> omega

end B0016
