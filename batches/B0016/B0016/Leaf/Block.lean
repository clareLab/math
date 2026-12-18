module

public import B0016.Circuit.Ops
public import B0016.Circuit.Logic
public import B0016.Field.Bin
public import B0016.QueryFormula.Count
public import B0016.Leaf.Identity
public import B0016.Defs.Pivot

@[expose] public section

namespace B0016

open B0016.Statements

theorem bitsNat_eq_sum {d : ℕ} (a : Bits d) :
    bitsNat a = ∑ k : Fin d, if a k then 2 ^ k.val else 0 := by
  rw [Fin.sum_univ_def]
  unfold bitsNat
  generalize List.finRange d = l
  induction l with
  | nil => rfl
  | cons k l ih => simp [ih]

theorem bitsNat_succ {d : ℕ} (a : Bits (d + 1)) :
    bitsNat a = (if a 0 then 1 else 0) + 2 * bitsNat (fun k : Fin d => a k.succ) := by
  rw [bitsNat_eq_sum, bitsNat_eq_sum, Fin.sum_univ_succ, Finset.mul_sum]
  refine congrArg₂ (· + ·) (by simp) (Finset.sum_congr rfl fun k _ => ?_)
  simp only [Fin.val_succ, pow_succ]
  split_ifs <;> ring

theorem testBit_bitsNat {d : ℕ} (a : Bits d) (j : ℕ) : (bitsNat a).testBit j = ext a j := by
  induction d generalizing j with
  | zero =>
    rw [bitsNat_eq_sum]
    simp [ext]
  | succ d ih =>
    cases j with
    | zero =>
      have e : bitsNat a % 2 = if a 0 then 1 else 0 := by
        rw [bitsNat_succ a]
        split_ifs <;> omega
      rw [Nat.testBit_zero, e, ext_of_lt a (Nat.succ_pos d)]
      show _ = a 0
      split_ifs with h <;> simp_all
    | succ j =>
      have e : bitsNat a / 2 = bitsNat (fun k : Fin d => a k.succ) := by
        rw [bitsNat_succ a]
        split_ifs <;> omega
      rw [Nat.testBit_succ, e, ih]
      unfold ext
      by_cases h : j < d
      · rw [dite_eq_left h, dite_eq_left (by omega)]
        rfl
      · rw [dite_eq_right h, dite_eq_right (by omega)]

theorem bitsNat_lt {d : ℕ} (a : Bits d) : bitsNat a < 2 ^ d := by
  induction d with
  | zero =>
    rw [bitsNat_eq_sum]
    simp
  | succ d ih =>
    have := ih (fun k => a k.succ)
    rw [bitsNat_succ a, pow_succ]
    split_ifs <;> omega

theorem natBits_bitsNat {d : ℕ} (a : Bits d) : natBits d (bitsNat a) = a := by
  funext k
  show (bitsNat a).testBit k.val = a k
  rw [testBit_bitsNat, ext_of_lt a k.2]

theorem bitsNat_natBits {d j : ℕ} (h : j < 2 ^ d) : bitsNat (natBits d j) = j := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [testBit_bitsNat]
  by_cases hq : q < d
  · rw [ext_of_lt _ hq]
    rfl
  · rw [ext_of_ge _ (by omega)]
    exact (Nat.testBit_lt_two_pow
      (lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) (by omega)))).symm

theorem bitsNat_fzero (d : ℕ) : bitsNat (fzero d) = 0 := by
  rw [bitsNat_eq_sum]
  simp [fzero]

theorem natBits_zero (d : ℕ) : natBits d 0 = fzero d := by
  funext k
  simp [natBits, fzero]

def tabFun {d : ℕ} (τ : Fin (2 ^ d) → Bool) : Bits d → Bool :=
  fun a => τ ⟨bitsNat a, bitsNat_lt a⟩

theorem tabFun_natBits {d : ℕ} (τ : Fin (2 ^ d) → Bool) (j : ℕ) (hj : j < 2 ^ d) :
    tabFun τ (natBits d j) = τ ⟨j, hj⟩ := by
  unfold tabFun
  congr 1
  exact Fin.ext (bitsNat_natBits hj)

def tabEquiv (d : ℕ) : (Fin (2 ^ d) → Bool) ≃ (Bits d → Bool) where
  toFun := tabFun
  invFun P := fun j => P (natBits d j.val)
  left_inv τ := funext fun j => tabFun_natBits τ j.val j.2
  right_inv P := funext fun a => by
    show P (natBits d (bitsNat a)) = P a
    rw [natBits_bitsNat]

theorem tabEquiv_apply {d : ℕ} (τ : Fin (2 ^ d) → Bool) : tabEquiv d τ = tabFun τ := rfl

def affPt (d : ℕ) (u v t : Bits d) (b : Bool) : Bits d :=
  fadd d u (fmul d t (fadd d v (if b then fone d else fzero d)))

theorem sum_coins_div (A : Approximator) (N : ℕ) (G : CNF) (g : (Fin N → Bool) → ℝ) :
    (∑ c : Fin (coinLen A N G) → Bool, g (A.out N G (List.ofFn c))) / 2 ^ coinLen A N G =
      ∑ y, outProb A N G y * g y := by
  rw [← Finset.sum_fiberwise' Finset.univ (fun c => A.out N G (List.ofFn c)) g,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul, outProb]
  ring

theorem isDistr_outProb (A : Approximator) (N : ℕ) (G : CNF) : IsDistr (outProb A N G) := by
  refine ⟨fun y => div_nonneg (Nat.cast_nonneg _) (by positivity), ?_⟩
  have h := sum_coins_div A N G (fun _ => 1)
  simp only [mul_one] at h
  rw [← h, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast
  exact div_self (by positivity)

noncomputable def replyDistr (A : Approximator) (s n : ℕ) (G : CNF) (pins : List ℕ)
    (z : Fin n → Bits (deg s)) (π : ℕ → Bool) : (Fin (qfVars s n G.length) → Bool) → ℝ :=
  marg₂ (chanDistr fun P : Bits (deg s) → Bool =>
    outProb A (qfVars s n G.length) (qf s n G pins z π P))

theorem replyJoint_eq_coord (A : Approximator) (s n : ℕ) (G : CNF) (pins : List ℕ)
    (z : Fin n → Bits (deg s)) (π : ℕ → Bool) (j : Bits (deg s)) :
    replyJoint A s n G pins z π j =
      coordJoint (chanDistr fun P : Bits (deg s) → Bool =>
        outProb A (qfVars s n G.length) (qf s n G pins z π P)) j := by
  funext p
  simp only [replyJoint, coordJoint, chanDistr, uniform]
  rw [Finset.sum_filter, Finset.sum_div]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
  split_ifs <;> push_cast <;> ring

theorem isDistr_replyJoint (A : Approximator) (s n : ℕ) (G : CNF) (pins : List ℕ)
    (z : Fin n → Bits (deg s)) (π : ℕ → Bool) (j : Bits (deg s)) :
    IsDistr (replyJoint A s n G pins z π j) := by
  rw [replyJoint_eq_coord]
  exact (IsDistr.chanDistr fun P => isDistr_outProb _ _ _).coordJoint j

theorem entropy_replyJoint (A : Approximator) (s n : ℕ) (G : CNF) (pins : List ℕ)
    (z : Fin n → Bits (deg s)) (π : ℕ → Bool) (j : Bits (deg s)) :
    entropy (replyJoint A s n G pins z π j) =
      entropy (replyDistr A s n G pins z π) + 1 - info A s n G pins z π j := by
  rw [info, replyJoint_eq_coord]
  exact entropy_coordJoint_chanDistr (fun P => isDistr_outProb _ _ _) j

theorem sum_joint_mul {d N : ℕ} (K : (Bits d → Bool) → (Fin N → Bool) → ℝ) (j : Bits d)
    (D : ℝ) (Φ : Bool × (Fin N → Bool) → ℝ) :
    ∑ p : Bool × (Fin N → Bool), (∑ P : Bits d → Bool, if P j = p.1 then K P p.2 else 0) / D *
        Φ p =
      (∑ P : Bits d → Bool, ∑ y, K P y * Φ (P j, y)) / D := by
  calc ∑ p : Bool × (Fin N → Bool), (∑ P : Bits d → Bool, if P j = p.1 then K P p.2 else 0) /
          D * Φ p
      = ∑ p : Bool × (Fin N → Bool), ∑ P : Bits d → Bool,
          (if P j = p.1 then K P p.2 * Φ p else 0) / D := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_div, Finset.sum_mul]
        refine Finset.sum_congr rfl fun P _ => ?_
        split_ifs <;> ring
    _ = ∑ P : Bits d → Bool, ∑ p : Bool × (Fin N → Bool),
          (if P j = p.1 then K P p.2 * Φ p else 0) / D := Finset.sum_comm
    _ = ∑ P : Bits d → Bool, (∑ y, K P y * Φ (P j, y)) / D := by
        refine Finset.sum_congr rfl fun P _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_div]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Fintype.sum_bool]
        cases h : P j <;> simp
    _ = (∑ P : Bits d → Bool, ∑ y, K P y * Φ (P j, y)) / D := (Finset.sum_div _ _ _).symm

noncomputable def blockExp {α : Type} {N : ℕ} (J : α → Bool × (Fin N → Bool) → ℝ) :
    List α → (Word → ℝ) → ℝ
  | [], F => F []
  | t :: ts, F => ∑ p, J t p * blockExp J ts (fun z => F ((List.ofFn p.2 ++ [p.1]) ++ z))

section

variable {α : Type} {N : ℕ} (J : α → Bool × (Fin N → Bool) → ℝ)

theorem blockExp_zero (ts : List α) : blockExp J ts (fun _ => 0) = 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [blockExp, ih]

theorem ofFn_snoc_append_eq (p q : Bool × (Fin N → Bool)) (Y Z : Word) :
    (List.ofFn p.2 ++ [p.1]) ++ Y = (List.ofFn q.2 ++ [q.1]) ++ Z ↔ p = q ∧ Y = Z := by
  rw [append_eq_iff (by simp), append_eq_iff (by simp), List.ofFn_inj, List.singleton_inj,
    Prod.ext_iff]
  tauto

theorem blockExp_cons_ind (t : α) (ts : List α) (q : Bool × (Fin N → Bool)) (Y : Word) :
    blockExp J (t :: ts) (fun z => if z = (List.ofFn q.2 ++ [q.1]) ++ Y then 1 else 0) =
      J t q * blockExp J ts (fun z => if z = Y then 1 else 0) := by
  simp only [blockExp]
  rw [Finset.sum_eq_single q]
  · congr 2
    funext z
    simp only [ofFn_snoc_append_eq, true_and]
  · intro p _ hp
    have e : (fun z => if (List.ofFn p.2 ++ [p.1]) ++ z = (List.ofFn q.2 ++ [q.1]) ++ Y then
        (1 : ℝ) else 0) = fun _ => 0 := funext fun z => by
      simp only [ofFn_snoc_append_eq]
      simp [hp]
    rw [e, blockExp_zero, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ q) h

theorem sum_words_zero (g : Word → ℝ) : ∑ y ∈ words 0, g y = g [] := by
  rw [sum_words]
  simp

theorem sum_words_succ (g : Word → ℝ) :
    ∑ y ∈ words (N + 1), g y = ∑ p : Bool × (Fin N → Bool), g (List.ofFn p.2 ++ [p.1]) := by
  rw [sum_words_add, sum_words]
  conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [sum_words, ← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp

theorem sum_blockExp_ind (hJ : ∀ t, ∑ p, J t p = 1) (ts : List α) :
    ∑ Y ∈ words (ts.length * (N + 1)), blockExp J ts (fun z => if z = Y then 1 else 0) = 1 := by
  induction ts with
  | nil =>
    rw [List.length_nil, zero_mul, sum_words_zero]
    simp [blockExp]
  | cons t ts ih =>
    rw [List.length_cons, show (ts.length + 1) * (N + 1) = (N + 1) + ts.length * (N + 1) by ring,
      sum_words_add, sum_words_succ]
    calc ∑ p : Bool × (Fin N → Bool), ∑ Y ∈ words (ts.length * (N + 1)),
          blockExp J (t :: ts) (fun z => if z = (List.ofFn p.2 ++ [p.1]) ++ Y then 1 else 0)
        = ∑ p, J t p * ∑ Y ∈ words (ts.length * (N + 1)),
            blockExp J ts (fun z => if z = Y then 1 else 0) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun Y _ => blockExp_cons_ind J t ts p Y
      _ = 1 := by simp only [ih, mul_one, hJ]

theorem sum_negMulLog_blockExp (hJ : ∀ t, ∑ p, J t p = 1) (ts : List α) :
    ∑ Y ∈ words (ts.length * (N + 1)),
        Real.negMulLog (blockExp J ts (fun z => if z = Y then 1 else 0)) =
      (ts.map fun t => ∑ p, Real.negMulLog (J t p)).sum := by
  induction ts with
  | nil =>
    rw [List.length_nil, zero_mul, sum_words_zero]
    simp [blockExp]
  | cons t ts ih =>
    rw [List.length_cons, show (ts.length + 1) * (N + 1) = (N + 1) + ts.length * (N + 1) by ring,
      sum_words_add, sum_words_succ]
    calc ∑ p : Bool × (Fin N → Bool), ∑ Y ∈ words (ts.length * (N + 1)),
          Real.negMulLog (blockExp J (t :: ts)
            (fun z => if z = (List.ofFn p.2 ++ [p.1]) ++ Y then 1 else 0))
        = ∑ p, (Real.negMulLog (J t p) * ∑ Y ∈ words (ts.length * (N + 1)),
              blockExp J ts (fun z => if z = Y then 1 else 0) +
            J t p * ∑ Y ∈ words (ts.length * (N + 1)),
              Real.negMulLog (blockExp J ts (fun z => if z = Y then 1 else 0))) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun Y _ => ?_
          rw [blockExp_cons_ind, Real.negMulLog_mul]
          ring
      _ = (List.map (fun t => ∑ p, Real.negMulLog (J t p)) (t :: ts)).sum := by
          rw [sum_blockExp_ind J hJ ts, ih, List.map_cons, List.sum_cons,
            Finset.sum_add_distrib]
          simp only [mul_one]
          rw [← Finset.sum_mul, hJ t, one_mul]

end

theorem mul_add_lt {l n k d : ℕ} (hl : l < n) (hk : k < d) : l * d + k < n * d :=
  calc l * d + k < l * d + d := by omega
    _ = (l + 1) * d := by ring
    _ ≤ n * d := Nat.mul_le_mul_right d hl

theorem length_flatMap_range_const {β : Type} (f : ℕ → List β) (d : ℕ) (hf : ∀ l, (f l).length = d)
    (n : ℕ) : ((List.range n).flatMap f).length = n * d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton,
      hf, add_mul, one_mul]

theorem getElem?_flatMap_range {β : Type} (f : ℕ → List β) (d : ℕ)
    (hf : ∀ l, (f l).length = d) (n l k : ℕ) (hl : l < n) (hk : k < d) :
    ((List.range n).flatMap f)[l * d + k]? = (f l)[k]? := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hl with h | h
    · rw [List.getElem?_append_left
          (by rw [length_flatMap_range_const f d hf]; exact mul_add_lt h hk), ih h]
    · subst h
      rw [List.getElem?_append_right (by rw [length_flatMap_range_const f d hf]; omega),
        length_flatMap_range_const f d hf, List.flatMap_singleton, Nat.add_sub_cancel_left]

theorem coefRows_length (S : RandLayout) (d n i : ℕ) (t : Bits d) :
    (coefRows S d n i t).length = n * d :=
  length_flatMap_range_const _ d (fun l => by simp) n

theorem coefRows_getElem? (S : RandLayout) (d n i : ℕ) (t : Bits d) (l k : ℕ) (hl : l < n)
    (hk : k < d) :
    (coefRows S d n i t)[l * d + k]? = some (decide (l = i) && t ⟨k, hk⟩,
      (S.piv0 + l * d + k) :: ((List.finRange d).filter (mulMat d t ⟨k, hk⟩)).map
        fun k' => S.piv1 + l * d + k'.val) := by
  unfold coefRows
  rw [getElem?_flatMap_range _ d (fun l => by simp) n l k hl hk]
  simp [hk]

theorem coefRows_lt (S : RandLayout) (d n i : ℕ) (t : Bits d) (m : ℕ) (h₀ : S.piv0 + n * d ≤ m)
    (h₁ : S.piv1 + n * d ≤ m) : ∀ r ∈ coefRows S d n i t, ∀ j ∈ r.2, j < m := by
  intro r hr j hj
  simp only [coefRows, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_finRange,
    true_and] at hr
  obtain ⟨l, hl, k, rfl⟩ := hr
  simp only [List.mem_cons, List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hj
  rcases hj with rfl | ⟨k', _, rfl⟩
  · have := mul_add_lt hl k.2
    omega
  · have := mul_add_lt hl k'.2
    omega

theorem fmul_fone {d : ℕ} (hd : 1 ≤ d) (t : Bits d) : fmul d t (fone d) = t := by
  have : Fact (1 ≤ d) := ⟨hd⟩
  exact (fmul_eq (gf t) 1).trans (mul_one (gf t))

theorem fmul_fzero {d : ℕ} (hd : 1 ≤ d) (t : Bits d) : fmul d t (fzero d) = fzero d := by
  have : Fact (1 ≤ d) := ⟨hd⟩
  exact (fmul_eq (gf t) 0).trans (mul_zero (gf t))

theorem coefRow_val {d n : ℕ} (x : Word) (S : RandLayout) (i : Fin n) (t : Bits d) (l k : ℕ)
    (hl : l < n) (hk : k < d) :
    ((S.piv0 + l * d + k) :: ((List.finRange d).filter (mulMat d t ⟨k, hk⟩)).map
        fun k' => S.piv1 + l * d + k'.val).foldl (fun acc j => acc ^^ bitAt x j)
      (decide (l = i.val) && t ⟨k, hk⟩) =
      pt d (pivotOf x S.piv0 d n) (pivotOf x S.piv1 d n) i t ⟨l, hl⟩ ⟨k, hk⟩ := by
  have hd : 1 ≤ d := by omega
  apply bitZ_inj
  have hM : ∀ a : Bits d, bitZ (fmul d t a ⟨k, hk⟩) =
      ∑ k', bitZ (mulMat d t ⟨k, hk⟩ k') * bitZ (a k') :=
    fun a => by rw [← matVec_mulMat, bitZ_matVec]
  have hu : fmul d t (unitVec d i ⟨l, hl⟩) ⟨k, hk⟩ = (decide (l = i.val) && t ⟨k, hk⟩) := by
    unfold unitVec
    by_cases h : (⟨l, hl⟩ : Fin n) = i
    · rw [ite_eq_left h, fmul_fone hd, decide_eq_true (congrArg Fin.val h), Bool.true_and]
    · rw [ite_eq_right h, fmul_fzero hd, decide_eq_false (fun e => h (Fin.ext e)),
        Bool.false_and]
      rfl
  have hadd : bitZ (fmul d t (fadd d (pivotOf x S.piv1 d n ⟨l, hl⟩) (unitVec d i ⟨l, hl⟩))
      ⟨k, hk⟩) = bitZ (fmul d t (pivotOf x S.piv1 d n ⟨l, hl⟩) ⟨k, hk⟩) +
        bitZ (fmul d t (unitVec d i ⟨l, hl⟩) ⟨k, hk⟩) := by
    rw [hM, hM, hM, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [← mul_add, ← bitZ_xor]
    rfl
  show _ = bitZ (pivotOf x S.piv0 d n ⟨l, hl⟩ ⟨k, hk⟩ ^^
    fmul d t (fadd d (pivotOf x S.piv1 d n ⟨l, hl⟩) (unitVec d i ⟨l, hl⟩)) ⟨k, hk⟩)
  rw [bitZ_xor, hadd, hu, hM, List.foldl_cons, List.foldl_map,
    foldl_xor_filter (List.finRange d) (mulMat d t ⟨k, hk⟩)
      (fun k' => bitAt x (S.piv1 + l * d + k'.val)),
    bitZ_foldl, ← Fin.sum_univ_def]
  simp only [bitZ_xor, bitZ_and, pivotOf]
  ring

theorem pivotOf_prefix {ρ x : Word} (hx : ∀ q < ρ.length, bitAt x q = bitAt ρ q) (base d n : ℕ)
    (h : base + n * d ≤ ρ.length) : pivotOf x base d n = pivotOf ρ base d n := by
  funext l k
  exact hx _ (by have := mul_add_lt l.2 k.2; omega)

def leafSrcs (S : RandLayout) (d np w₁ : ℕ) (c2 : List ℕ) : List ℕ :=
  [w₁] ++ c2 ++ (List.range np).map (S.pin + ·) ++ (List.range (2 ^ d)).map (w₁ + 1 + ·)

section

variable (S : RandLayout) (d np w₁ : ℕ) (c2 : List ℕ)

theorem leafSrcs_length : (leafSrcs S d np w₁ c2).length = 1 + c2.length + np + 2 ^ d := by
  simp only [leafSrcs, List.length_append, List.length_singleton, List.length_map,
    List.length_range]

theorem leafSrcs_getD_zero : (leafSrcs S d np w₁ c2).getD 0 0 = w₁ := rfl

theorem leafSrcs_getD_coef (q : ℕ) (hq : q < c2.length) :
    (leafSrcs S d np w₁ c2).getD (1 + q) 0 = c2[q] := by
  simp only [leafSrcs, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simp only [List.length_append, List.length_singleton,
      List.length_map, List.length_range]; omega),
    List.getElem?_append_left (by simp only [List.length_append, List.length_singleton]; omega),
    List.getElem?_append_right (by simp only [List.length_singleton]; omega),
    List.length_singleton, Nat.add_sub_cancel_left, List.getElem?_eq_getElem hq,
    Option.getD_some]

theorem leafSrcs_getD_pin (p : ℕ) (hp : p < np) :
    (leafSrcs S d np w₁ c2).getD (1 + c2.length + p) 0 = S.pin + p := by
  simp only [leafSrcs, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simp only [List.length_append, List.length_singleton,
      List.length_map, List.length_range]; omega),
    List.getElem?_append_right (by simp only [List.length_append, List.length_singleton]; omega),
    List.length_append, List.length_singleton, Nat.add_sub_cancel_left,
    List.getElem?_map, List.getElem?_range hp]
  rfl

theorem leafSrcs_getD_tab (j : ℕ) (hj : j < 2 ^ d) :
    (leafSrcs S d np w₁ c2).getD (1 + c2.length + np + j) 0 = w₁ + 1 + j := by
  simp only [leafSrcs, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp only [List.length_append, List.length_singleton,
      List.length_map, List.length_range]; omega),
    List.length_append, List.length_append, List.length_singleton, List.length_map,
    List.length_range, Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_range hj]
  rfl

end

theorem query_guard {n' d : ℕ} (z : Fin n' → Bits d) (π : ℕ → Bool) (P : Bits d → Bool)
    (srcs : List ℕ) (pos : Src → ℕ) (W : Word) (body : List (Clause × Guard))
    (hlt : ∀ q ∈ srcs, q < W.length)
    (hv : ∀ e ∈ body, pos e.2.1 < srcs.length ∧
      bitAt W (srcs.getD (pos e.2.1) 0) = srcVal z π P e.2.1) :
    query (W ++ srcs.map fun q => !bitAt W q)
        (body.map fun e => (e.1, if e.2.2 then srcs.getD (pos e.2.1) 0 else W.length + pos e.2.1)) =
      (body.filter fun e => evalGuard z π P e.2).map Prod.fst := by
  unfold query
  rw [List.filter_map, List.map_map]
  congr 1
  apply List.filter_congr
  intro e he
  have h := guardG_evalGuard z π P srcs pos W hlt e.2 (hv e he).1 (hv e he).2
  rw [guardG_vals srcs W hlt] at h
  exact h

theorem qf_eq (s n : ℕ) (G : CNF) (pins : List ℕ) (z : Fin n → Bits (deg s)) (π : ℕ → Bool)
    (P : Bits (deg s) → Bool) :
    qf s n G pins z π P =
      ((qfBody s n G pins).filter fun e => evalGuard z π P e.2).map Prod.fst :=
  rfl

theorem expect_const_append (A : Approximator) (b : Bool) (gs : List Instr) (w : Word)
    (f : Word → ℝ) : expect A ([Instr.const b] ++ gs) w f = expect A gs (w ++ [b]) f :=
  expect_consts A [b] gs w f

theorem bitAt_append_at (W u : Word) (m j : ℕ) (hm : W.length = m) :
    bitAt (W ++ u) (m + j) = bitAt u j := by
  subst hm
  exact bitAt_append_right W u j

theorem bitAt_append_eq (W u : Word) (m : ℕ) (hm : W.length = m) : bitAt (W ++ u) m = bitAt u 0 :=
  bitAt_append_at W u m 0 hm

theorem bitAt_ofFn_of_lt {K : ℕ} (τ : Fin K → Bool) (j : ℕ) (hj : j < K) :
    bitAt (List.ofFn τ) j = τ ⟨j, hj⟩ := by
  simp [bitAt, List.getD_eq_getElem?_getD, hj]

theorem map_range_bitAt_at (W y : Word) (m N : ℕ) (hm : W.length = m) (hy : y.length = N) :
    (List.range N).map (fun k => bitAt (W ++ y) (m + k)) = y := by
  rw [List.map_congr_left (fun k _ => bitAt_append_at W y m k hm)]
  exact map_range_bitAt_self y N hy

theorem polyEval_mono (p : Polynomial ℕ) {x y : ℕ} (h : x ≤ y) : p.eval x ≤ p.eval y := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul (le_refl _) (Nat.pow_le_pow_left h i)

theorem encCNF_length_le {H H' : CNF} (h : H'.Sublist H) :
    (encCNF H').length ≤ (encCNF H).length := by
  have e : ∀ G : CNF, encCNF G = encNats [G.length] ++ encNats (G.flatMap serClause) :=
    fun G => by simp [encCNF, serCNF, encNats]
  rw [e, e, List.length_append, List.length_append]
  have h1 : (encNats [H'.length]).length ≤ (encNats [H.length]).length := by
    simpa [encNats] using h.length_le
  have h2 : (encNats (H'.flatMap serClause)).length ≤ (encNats (H.flatMap serClause)).length :=
    ((h.flatMap serClause).flatMap _).length_le
  omega

theorem coinLen_query_le (A : Approximator) (q : Polynomial ℕ) (hq : A.coins = q) (N : ℕ)
    (w : Word) (body : List (Clause × ℕ)) :
    coinLen A N (query w body) ≤ blockLen q N (body.map Prod.fst) := by
  unfold coinLen blockLen
  rw [hq]
  refine polyEval_mono q (Nat.add_le_add_left (encCNF_length_le ?_) N)
  exact List.Sublist.map _ List.filter_sublist

theorem expect_ask_one (A : Approximator) (N : ℕ) (body : List (Clause × ℕ)) (r : ℕ) (w : Word)
    (f : Word → ℝ) :
    expect A [Instr.ask N body r] w f =
      f (w ++ List.ofFn (A.out N (query w body) (coinWord A N (query w body) w r))) := rfl

theorem query_append_of_lt (w u : Word) (body : List (Clause × ℕ))
    (hb : ∀ e ∈ body, e.2 < w.length) : query (w ++ u) body = query w body := by
  unfold query
  congr 1
  exact List.filter_congr fun e he => by simp only [bitAt_append_left _ _ _ (hb e he)]

theorem coinWord_eq (A : Approximator) (N : ℕ) (H : CNF) (w : Word)
    (σ : Fin (coinLen A N H) → Bool) (u : Word) :
    coinWord A N H (w ++ (List.ofFn σ ++ u)) w.length = List.ofFn σ := by
  unfold coinWord
  congr 1
  funext i
  rw [bitAt_append_right, bitAt_append_left _ _ _ (by simp), bitAt_ofFn_of_lt σ i.val i.2]

theorem expect_coinAsk (A : Approximator) (N K : ℕ) (body : List (Clause × ℕ)) (w : Word)
    (f : Word → ℝ) (hb : ∀ e ∈ body, e.2 < w.length) (hK : coinLen A N (query w body) ≤ K)
    (hf : ∀ b b' y : Word, b.length = K → b'.length = K → f (w ++ b ++ y) = f (w ++ b' ++ y)) :
    expect A (List.replicate K Instr.coin ++ [Instr.ask N body w.length]) w f =
      ∑ y, outProb A N (query w body) y * f (w ++ List.replicate K false ++ List.ofFn y) := by
  obtain ⟨m, rfl⟩ : ∃ m, K = coinLen A N (query w body) + m :=
    ⟨_, (Nat.add_sub_cancel' hK).symm⟩
  refine Eq.trans ?_ (sum_coins_div A N (query w body) fun y =>
    f (w ++ List.replicate (coinLen A N (query w body) + m) false ++ List.ofFn y))
  rw [show List.replicate (coinLen A N (query w body) + m) Instr.coin =
      List.replicate (coinLen A N (query w body)) Instr.coin ++ List.replicate m Instr.coin from
      List.replicate_add _ _ _,
    List.append_assoc (List.replicate (coinLen A N (query w body)) Instr.coin), expect_coins]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [expect_coins]
  have e : ∀ τ : Fin m → Bool,
      expect A [Instr.ask N body w.length] (w ++ List.ofFn σ ++ List.ofFn τ) f =
        f (w ++ List.replicate (coinLen A N (query w body) + m) false ++
          List.ofFn (A.out N (query w body) (List.ofFn σ))) := by
    intro τ
    rw [expect_ask_one, List.append_assoc w, query_append_of_lt _ _ _ hb, coinWord_eq]
    exact hf _ _ _ (by simp) (by simp)
  rw [Finset.sum_congr rfl fun τ _ => e τ, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

theorem expect_coinAsk_at (A : Approximator) (N K r : ℕ) (body : List (Clause × ℕ)) (w : Word)
    (hr : w.length = r) (f : Word → ℝ) (hb : ∀ e ∈ body, e.2 < w.length)
    (hK : coinLen A N (query w body) ≤ K)
    (hf : ∀ b b' y : Word, b.length = K → b'.length = K → f (w ++ b ++ y) = f (w ++ b' ++ y)) :
    expect A (List.replicate K Instr.coin ++ [Instr.ask N body r]) w f =
      ∑ y, outProb A N (query w body) y * f (w ++ List.replicate K false ++ List.ofFn y) := by
  subst hr
  exact expect_coinAsk A N K body w f hb hK hf

theorem leafBlock_eq (q : Polynomial ℕ) (S : RandLayout) (s n : ℕ) (G : CNF) (pins : List ℕ) (i : ℕ)
    (u v : Bits (deg s)) (b : Bool) (w : ℕ) (t : Bits (deg s)) :
    leafBlock q S s n G pins i u v b w t =
      let c := rowsG w (coefRows S (deg s) n i t)
      let srcs := leafSrcs S (deg s) pins.length (w + c.1.length) c.2
      let wn := w + c.1.length + 1 + 2 ^ deg s
      let K := blockLen q (qfVars s n G.length) ((qfBody s n G pins).map Prod.fst)
      (c.1 ++ [.const true] ++ List.replicate (2 ^ deg s) .coin ++ guardG srcs ++
          List.replicate K .coin ++
          [.ask (qfVars s n G.length) ((qfBody s n G pins).map fun e =>
            (e.1, if e.2.2 then srcs.getD (srcPos (deg s) n pins.length e.2.1) 0
              else wn + srcPos (deg s) n pins.length e.2.1)) (wn + srcs.length)],
        (List.range (qfVars s n G.length)).map (wn + srcs.length + K + ·) ++
          [w + c.1.length + 1 + tagIdx (deg s) u v t b]) :=
  rfl

theorem leafBlock_out_length (q : Polynomial ℕ) (S : RandLayout) (s n : ℕ) (G : CNF) (pins : List ℕ)
    (i : ℕ) (u v : Bits (deg s)) (b : Bool) (w : ℕ) (t : Bits (deg s)) :
    (leafBlock q S s n G pins i u v b w t).2.length = qfVars s n G.length + 1 := by
  rw [leafBlock_eq]
  simp

theorem leafBlock_out_lt (q : Polynomial ℕ) (S : RandLayout) (s n : ℕ) (G : CNF) (pins : List ℕ)
    (i : ℕ) (u v : Bits (deg s)) (b : Bool) (w : ℕ) (t : Bits (deg s)) :
    ∀ o ∈ (leafBlock q S s n G pins i u v b w t).2,
      o < w + instrsWidth (leafBlock q S s n G pins i u v b w t).1 := by
  rw [leafBlock_eq]
  dsimp only
  simp only [instrsWidth_append, instrsWidth_det _ (rowsG_det _ _),
    instrsWidth_det _ (guardG_det _), guardG_length, instrsWidth_replicate_coin, instrsWidth_cons,
    instrsWidth_nil, instrWidth]
  intro o ho
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at ho
  have : tagIdx (deg s) u v t b < 2 ^ deg s := bitsNat_lt _
  rcases ho with ⟨k, hk, rfl⟩ | rfl
  · omega
  · omega

def seqBlocks {β : Type} (g : ℕ → β → List Instr × List ℕ) : List β → ℕ → List Instr × List ℕ
  | [], _ => ([], [])
  | t :: ts, w => ((g w t).1 ++ (seqBlocks g ts (w + instrsWidth (g w t).1)).1,
      (g w t).2 ++ (seqBlocks g ts (w + instrsWidth (g w t).1)).2)

theorem foldl_seqBlocks {β : Type} (g : ℕ → β → List Instr × List ℕ) (ts : List β) :
    ∀ (gs : List Instr) (os : List ℕ) (w : ℕ),
      ts.foldl (fun acc t => (acc.1 ++ (g acc.2.2 t).1, acc.2.1 ++ (g acc.2.2 t).2,
        acc.2.2 + instrsWidth (g acc.2.2 t).1)) (gs, os, w) =
        (gs ++ (seqBlocks g ts w).1, os ++ (seqBlocks g ts w).2,
          w + instrsWidth (seqBlocks g ts w).1) := by
  induction ts with
  | nil =>
    intro gs os w
    simp [seqBlocks, instrsWidth_nil]
  | cons t ts ih =>
    intro gs os w
    simp only [List.foldl_cons]
    rw [ih]
    simp only [seqBlocks, List.append_assoc, instrsWidth_append, Nat.add_assoc]

theorem seqBlocks_out_length {β : Type} (g : ℕ → β → List Instr × List ℕ) (m : ℕ)
    (hg : ∀ w t, (g w t).2.length = m) (ts : List β) :
    ∀ w, (seqBlocks g ts w).2.length = ts.length * m := by
  induction ts with
  | nil =>
    intro w
    simp [seqBlocks]
  | cons t ts ih =>
    intro w
    simp only [seqBlocks, List.length_append, hg, ih, List.length_cons]
    ring

theorem leafS_eq (q : Polynomial ℕ) (S : RandLayout) (s n : ℕ) (G : CNF) (pins : List ℕ) (i : Fin n)
    (u v : Bits (deg s)) (b : Bool) :
    leafS q S s n G pins i u v b =
      ⟨List.replicate S.len .coin ++
          (seqBlocks (leafBlock q S s n G pins i.val u v b) (nonzero (deg s)) S.len).1,
        (seqBlocks (leafBlock q S s n G pins i.val u v b) (nonzero (deg s)) S.len).2⟩ := by
  simp only [leafS]
  rw [foldl_seqBlocks (leafBlock q S s n G pins i.val u v b)]
  simp

noncomputable def leafJoint (A : Approximator) (S : RandLayout) (s n : ℕ) (G : CNF) (pins : List ℕ)
    (i : Fin n) (u v : Bits (deg s)) (b : Bool) (ρ : Word) (t : Bits (deg s)) :
    Bool × (Fin (qfVars s n G.length) → Bool) → ℝ :=
  replyJoint A s n G pins
    (pt (deg s) (pivotOf ρ S.piv0 (deg s) n) (pivotOf ρ S.piv1 (deg s) n) i t)
    (fun k => bitAt ρ (S.pin + k)) (affPt (deg s) u v t b)

theorem sum_replyJoint_mul (A : Approximator) (s n : ℕ) (G : CNF) (pins : List ℕ)
    (z : Fin n → Bits (deg s)) (π : ℕ → Bool) (j : Bits (deg s))
    (Φ : Bool × (Fin (qfVars s n G.length) → Bool) → ℝ) :
    ∑ p, replyJoint A s n G pins z π j p * Φ p =
      (∑ P : Bits (deg s) → Bool, ∑ y,
        outProb A (qfVars s n G.length) (qf s n G pins z π P) y * Φ (P j, y)) /
        2 ^ (2 ^ deg s) := by
  simp only [replyJoint]
  exact sum_joint_mul _ j _ Φ

theorem expect_leafBlock (A : Approximator) (q : Polynomial ℕ) (hq : A.coins = q) (S : RandLayout)
    (s n : ℕ) (G : CNF) (pins : List ℕ) (i : Fin n) (u v : Bits (deg s)) (b : Bool) (ρ x : Word)
    (h₀ : S.piv0 + n * deg s ≤ ρ.length) (h₁ : S.piv1 + n * deg s ≤ ρ.length)
    (hp : S.pin + pins.length ≤ ρ.length) (hx : ∀ q < ρ.length, bitAt x q = bitAt ρ q)
    (hxl : ρ.length ≤ x.length) (t : Bits (deg s)) (H : Word → ℝ) :
    expect A (leafBlock q S s n G pins i.val u v b x.length t).1 x
        (fun x' => H ((leafBlock q S s n G pins i.val u v b x.length t).2.map (bitAt x'))) =
      ∑ p, leafJoint A S s n G pins i u v b ρ t p * H (List.ofFn p.2 ++ [p.1]) := by
  have hn : 1 ≤ n := by
    have := i.2
    omega
  have hD := Nat.two_pow_pos (deg s)
  have hrows := rowsG_bits (coefRows S (deg s) n i.val t) x.length x rfl
    (coefRows_lt S (deg s) n i.val t x.length (by omega) (by omega))
  have hdet := rowsG_det (coefRows S (deg s) n i.val t) x.length
  have hc2 : (rowsG x.length (coefRows S (deg s) n i.val t)).2.length = n * deg s := by
    rw [rowsG_out_length, coefRows_length]
  have hclt := rowsG_out_lt (coefRows S (deg s) n i.val t) x.length
  rw [leafBlock_eq]
  dsimp only
  generalize rowsG x.length (coefRows S (deg s) n i.val t) = c at hrows hdet hc2 hclt ⊢
  generalize hs : leafSrcs S (deg s) pins.length (x.length + c.1.length) c.2 = srcs
  generalize hK : blockLen q (qfVars s n G.length) ((qfBody s n G pins).map Prod.fst) = K
  have hsl : srcs.length = 1 + n * deg s + pins.length + 2 ^ deg s := by
    rw [← hs, leafSrcs_length, hc2]
  have hW2 : (x ++ detVals c.1 x ++ [true]).length = x.length + c.1.length + 1 := by
    simp only [List.length_append, detVals_length_eq _ _ hdet, List.length_singleton]
  simp only [List.append_assoc]
  rw [expect_det_append A c.1 _ x _ hdet, expect_const_append, expect_coins]
  simp only [leafJoint]
  rw [sum_replyJoint_mul]
  congr 1
  rw [← (tabEquiv (deg s)).sum_comp]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [tabEquiv_apply]
  set W3 := x ++ detVals c.1 x ++ [true] ++ List.ofFn τ with hW3def
  have hW3 : W3.length = x.length + c.1.length + 1 + 2 ^ deg s := by
    rw [hW3def, List.length_append, hW2, List.length_ofFn]
  have hlt : ∀ q ∈ srcs, q < W3.length := by
    rw [hW3, ← hs]
    intro q hq
    simp only [leafSrcs, List.mem_append, List.mem_singleton, List.mem_map,
      List.mem_range] at hq
    rcases hq with ((rfl | hq) | ⟨p', hp', rfl⟩) | ⟨j, hj, rfl⟩
    · omega
    · have := hclt q hq
      omega
    · omega
    · omega
  have hW1 : ∀ q < x.length + c.1.length, bitAt W3 q = bitAt (x ++ detVals c.1 x) q :=
    fun q hq => by
      rw [hW3def, bitAt_append_left _ _ _ (by rw [hW2]; omega),
        bitAt_append_left _ _ _ (by rw [List.length_append, detVals_length_eq _ _ hdet]; omega)]
  have hv : ∀ e ∈ qfBody s n G pins, srcPos (deg s) n pins.length e.2.1 < srcs.length ∧
      bitAt W3 (srcs.getD (srcPos (deg s) n pins.length e.2.1) 0) =
        srcVal (pt (deg s) (pivotOf ρ S.piv0 (deg s) n) (pivotOf ρ S.piv1 (deg s) n) i t)
          (fun k => bitAt ρ (S.pin + k)) (tabFun τ) e.2.1 := by
    intro e he
    have hg := qfBody_guardOk G pins hn e he
    obtain ⟨cl, src, bb⟩ := e
    dsimp only at hg ⊢
    cases src with
    | one =>
      refine ⟨show 0 < srcs.length by omega, ?_⟩
      show bitAt W3 (srcs.getD 0 0) = true
      rw [← hs, leafSrcs_getD_zero, hW3def, bitAt_append_left _ _ _ (by rw [hW2]; omega),
        bitAt_append_eq _ _ _ (by rw [List.length_append, detVals_length_eq _ _ hdet])]
      rfl
    | coef l k =>
      simp only [GuardOk] at hg
      obtain ⟨hl, hk⟩ := hg
      have hq : l * deg s + k < c.2.length := by
        rw [hc2]
        exact mul_add_lt hl hk
      have hpos : srcPos (deg s) n pins.length (Src.coef l k) = 1 + (l * deg s + k) := by
        rw [srcPos, ite_eq_left ⟨hl, hk⟩, Nat.add_assoc]
      refine ⟨by rw [hpos, hsl]; omega, ?_⟩
      rw [hpos, ← hs, leafSrcs_getD_coef _ _ _ _ _ _ hq, hW1 _ (hclt _ (List.getElem_mem hq))]
      have h1 := congrArg (fun L => L[l * deg s + k]?) hrows
      simp only [List.getElem?_map, List.getElem?_eq_getElem hq,
        coefRows_getElem? S (deg s) n i.val t l k hl hk, Option.map_some] at h1
      rw [Option.some.inj h1, coefRow_val x S i t l k hl hk, pivotOf_prefix hx _ _ _ h₀,
        pivotOf_prefix hx _ _ _ h₁, srcVal, dite_eq_left ⟨hl, hk⟩]
    | pin p =>
      simp only [GuardOk] at hg
      have hpos : srcPos (deg s) n pins.length (Src.pin p) = 1 + c.2.length + p := by
        rw [srcPos, ite_eq_left hg, hc2]
      refine ⟨by rw [hpos, hsl, hc2]; omega, ?_⟩
      show bitAt W3 (srcs.getD (srcPos (deg s) n pins.length (Src.pin p)) 0) =
        bitAt ρ (S.pin + p)
      rw [hpos, ← hs, leafSrcs_getD_pin _ _ _ _ _ _ hg, hW1 _ (by omega),
        bitAt_append_left _ _ _ (by omega), hx _ (by omega)]
    | tab j =>
      simp only [GuardOk] at hg
      have hpos : srcPos (deg s) n pins.length (Src.tab j) =
          1 + c.2.length + pins.length + j := by
        rw [srcPos, ite_eq_left hg, hc2]
      refine ⟨by rw [hpos, hsl, hc2]; omega, ?_⟩
      show bitAt W3 (srcs.getD (srcPos (deg s) n pins.length (Src.tab j)) 0) =
        tabFun τ (natBits (deg s) j)
      rw [hpos, ← hs, leafSrcs_getD_tab _ _ _ _ _ _ hg, hW3def, bitAt_append_at _ _ _ _ hW2,
        bitAt_ofFn_of_lt τ j hg, tabFun_natBits τ j hg]
  have hW4 : (W3 ++ srcs.map fun q => !bitAt W3 q).length = W3.length + srcs.length := by simp
  have htag : tagIdx (deg s) u v t b < 2 ^ deg s := bitsNat_lt _
  rw [← hW3, expect_guardG A srcs _ _ _ hlt, expect_coinAsk_at A _ _ _ _ _ hW4 _ ?hb ?hK ?hf,
    query_guard _ _ (tabFun τ) srcs (srcPos (deg s) n pins.length) W3 (qfBody s n G pins) hlt hv,
    ← qf_eq]
  · refine Finset.sum_congr rfl fun y _ => congrArg (_ * ·) (congrArg H ?_)
    have hW5 : (W3 ++ srcs.map (fun q => !bitAt W3 q) ++ List.replicate K false).length =
        W3.length + srcs.length + K := by
      rw [List.length_append, hW4, List.length_replicate]
    rw [List.map_append, List.map_map, List.map_singleton]
    refine congrArg₂ (· ++ ·) (map_range_bitAt_at _ _ _ _ hW5 List.length_ofFn)
      (congrArg (fun a => [a]) ?_)
    rw [bitAt_append_left (W3 ++ srcs.map (fun q => !bitAt W3 q) ++ List.replicate K false) _ _
        (by rw [hW5]; omega),
      bitAt_append_left (W3 ++ srcs.map (fun q => !bitAt W3 q)) _ _ (by rw [hW4]; omega),
      bitAt_append_left W3 _ _ (by omega), hW3def, bitAt_append_at _ _ _ _ hW2,
      bitAt_ofFn_of_lt τ _ htag]
    rfl
  case hb =>
    intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    have hpos := (hv e' he').1
    rw [hW4]
    dsimp only
    split_ifs
    · exact Nat.lt_add_right _ (getD_lt_of_lt srcs _ _ hlt hpos)
    · exact Nat.add_lt_add_left hpos _
  case hK =>
    rw [← hK]
    refine (coinLen_query_le A q hq _ _ _).trans_eq ?_
    simp [List.map_map, Function.comp_def]
  case hf =>
    intro b₁ b₂ z hb₁ hb₂
    have e₁ : (W3 ++ srcs.map (fun q => !bitAt W3 q) ++ b₁).length =
        W3.length + srcs.length + K := by
      rw [List.length_append, hW4, hb₁]
    have e₂ : (W3 ++ srcs.map (fun q => !bitAt W3 q) ++ b₂).length =
        W3.length + srcs.length + K := by
      rw [List.length_append, hW4, hb₂]
    refine congrArg H (List.map_congr_left fun o ho => ?_)
    simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at ho
    rcases ho with ⟨k, hk, rfl⟩ | rfl
    · rw [bitAt_append_at _ _ _ _ e₁, bitAt_append_at _ _ _ _ e₂]
    · have h4 : x.length + c.1.length + 1 + tagIdx (deg s) u v t b <
          (W3 ++ srcs.map (fun q => !bitAt W3 q)).length := by
        rw [hW4]
        omega
      rw [bitAt_append_left (W3 ++ srcs.map (fun q => !bitAt W3 q) ++ b₁) z _
          (by rw [e₁]; omega),
        bitAt_append_left (W3 ++ srcs.map (fun q => !bitAt W3 q) ++ b₂) z _
          (by rw [e₂]; omega),
        bitAt_append_left _ b₁ _ h4, bitAt_append_left _ b₂ _ h4]

theorem map_bitAt_append (os : List ℕ) (W u : Word) (h : ∀ o ∈ os, o < W.length) :
    os.map (bitAt (W ++ u)) = os.map (bitAt W) :=
  List.map_congr_left fun o ho => bitAt_append_left W u o (h o ho)

theorem expect_leafBlocks (A : Approximator) (q : Polynomial ℕ) (hq : A.coins = q) (S : RandLayout)
    (s n : ℕ) (G : CNF) (pins : List ℕ) (i : Fin n) (u v : Bits (deg s)) (b : Bool) (ρ : Word)
    (h₀ : S.piv0 + n * deg s ≤ ρ.length) (h₁ : S.piv1 + n * deg s ≤ ρ.length)
    (hp : S.pin + pins.length ≤ ρ.length) (ts : List (Bits (deg s))) :
    ∀ x : Word, (∀ q < ρ.length, bitAt x q = bitAt ρ q) → ρ.length ≤ x.length →
      ∀ F : Word → ℝ,
        expect A (seqBlocks (leafBlock q S s n G pins i.val u v b) ts x.length).1 x
            (fun x' => F ((seqBlocks (leafBlock q S s n G pins i.val u v b) ts x.length).2.map
              (bitAt x'))) =
          blockExp (leafJoint A S s n G pins i u v b ρ) ts F := by
  induction ts with
  | nil =>
    intro x _ _ F
    rfl
  | cons t ts ih =>
    intro x hx hxl F
    simp only [seqBlocks]
    rw [expect_append]
    have hout := leafBlock_out_lt q S s n G pins i.val u v b x.length t
    rw [expect_congr A _ x _ (fun x' => blockExp (leafJoint A S s n G pins i u v b ρ) ts
      (fun z => F ((leafBlock q S s n G pins i.val u v b x.length t).2.map (bitAt x') ++ z))) ?_]
    · exact expect_leafBlock A q hq S s n G pins i u v b ρ x h₀ h₁ hp hx hxl t
        (fun o => blockExp (leafJoint A S s n G pins i u v b ρ) ts (fun z => F (o ++ z)))
    · intro w hw
      have hlen : x.length + instrsWidth (leafBlock q S s n G pins i.val u v b x.length t).1 =
          (x ++ w).length := by
        rw [List.length_append, hw]
      rw [hlen, ← ih (x ++ w)
        (fun q hq => by rw [bitAt_append_left _ _ _ (by omega), hx q hq])
        (by rw [List.length_append]; omega)]
      refine expect_congr A _ _ _ _ fun w' _ => ?_
      rw [List.map_append,
        map_bitAt_append _ (x ++ w) w' (fun o ho => by rw [← hlen]; exact hout o ho)]

theorem prob_fixS_leafS (A : Approximator) (q : Polynomial ℕ) (hq : A.coins = q) (S : RandLayout)
    (s n : ℕ) (G : CNF) (pins : List ℕ) (i : Fin n) (u v : Bits (deg s)) (b : Bool) (ρ : Word)
    (hρ : ρ.length = S.len)
    (h₀ : S.piv0 + n * deg s ≤ S.len) (h₁ : S.piv1 + n * deg s ≤ S.len)
    (hp : S.pin + pins.length ≤ S.len) (Y : Word) :
    prob A (fixS ρ (leafS q S s n G pins i u v b)) Y =
      blockExp (leafJoint A S s n G pins i u v b ρ) (nonzero (deg s))
        (fun z => if z = Y then 1 else 0) := by
  rw [prob_fixS, leafS_eq]
  dsimp only
  rw [List.drop_left' (by rw [List.length_replicate, hρ])]
  have := expect_leafBlocks A q hq S s n G pins i u v b ρ (by omega) (by omega) (by omega)
    (nonzero (deg s)) ρ (fun _ _ => rfl) le_rfl (fun z => if z = Y then 1 else 0)
  rw [hρ] at this
  exact this

theorem nonzero_eq (d : ℕ) :
    nonzero d = (List.range (2 ^ d - 1)).map fun j => natBits d (j + 1) := by
  unfold nonzero
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ d = m + 1 := ⟨2 ^ d - 1, by have := Nat.two_pow_pos d; omega⟩
  rw [hm, List.range_succ_eq_map, List.tail_cons, List.map_map, Nat.add_sub_cancel]
  rfl

theorem nonzero_nodup (d : ℕ) : (nonzero d).Nodup := by
  rw [nonzero_eq]
  refine List.Nodup.map_on (fun a ha b hb h => ?_) List.nodup_range
  rw [List.mem_range] at ha hb
  have := congrArg bitsNat h
  rw [bitsNat_natBits (by omega), bitsNat_natBits (by omega)] at this
  omega

theorem nonzero_toFinset (d : ℕ) :
    (nonzero d).toFinset = Finset.univ.filter (fun t : Bits d => t ≠ fzero d) := by
  ext t
  simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and, nonzero_eq,
    List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩ h
    have := congrArg bitsNat h
    rw [bitsNat_natBits (by omega), bitsNat_fzero] at this
    omega
  · intro h
    have h0 : bitsNat t ≠ 0 := fun e => h (by rw [← natBits_bitsNat t, e, natBits_zero])
    have := bitsNat_lt t
    exact ⟨bitsNat t - 1, by omega, by rw [Nat.sub_add_cancel (by omega), natBits_bitsNat]⟩

theorem sEnt_leaf (A : Approximator) (q : Polynomial ℕ) (hq : A.coins = q) (S : RandLayout)
    (s n : ℕ) (G : CNF) (pins : List ℕ) (i : Fin n) (u v : Bits (deg s)) (b : Bool) (ρ : Word)
    (hρ : ρ.length = S.len)
    (h₀ : S.piv0 + n * deg s ≤ S.len) (h₁ : S.piv1 + n * deg s ≤ S.len)
    (hp : S.pin + pins.length ≤ S.len) :
    sEnt A (fixS ρ (leafS q S s n G pins i u v b)) =
      ∑ t ∈ Finset.univ.filter (fun t : Bits (deg s) => t ≠ fzero (deg s)),
          (entropy (replyDistr A s n G pins
            (pt (deg s) (pivotOf ρ S.piv0 (deg s) n) (pivotOf ρ S.piv1 (deg s) n) i t)
            (fun k => bitAt ρ (S.pin + k))) + 1) -
        score A s n G pins (pivotOf ρ S.piv0 (deg s) n) (pivotOf ρ S.piv1 (deg s) n)
          (fun k => bitAt ρ (S.pin + k)) i u v b := by
  have hlen : (fixS ρ (leafS q S s n G pins i u v b)).out.length =
      (nonzero (deg s)).length * (qfVars s n G.length + 1) := by
    rw [fixS_out, leafS_eq]
    exact seqBlocks_out_length _ _ (fun w t => leafBlock_out_length q S s n G pins i.val u v b w t)
      _ _
  rw [sEnt_eq, hlen]
  simp only [prob_fixS_leafS A q hq S s n G pins i u v b ρ hρ h₀ h₁ hp]
  rw [← Finset.sum_div,
    sum_negMulLog_blockExp (leafJoint A S s n G pins i u v b ρ)
      (fun t => (isDistr_replyJoint A s n G pins _ _ _).2),
    ← List.sum_toFinset _ (nonzero_nodup _), nonzero_toFinset, Finset.sum_div, score,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← entropy_eq_sum_div]
  exact entropy_replyJoint A s n G pins _ _ _

end B0016
