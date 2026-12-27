module

public import B0144.CycleConstants

@[expose] public section

open Finset

namespace B0144

open Statements

def maxSum : List (ℤ × ℤ) → ℤ
  | [] => 0
  | g :: gs => max g.1 g.2 + maxSum gs

def choiceSum : List (ℤ × ℤ) → List Bool → ℤ
  | g :: gs, x :: l => (if x then g.2 else g.1) + choiceSum gs l
  | _, _ => 0

def advanceRule (x : Bool) (r : ℤ × List (ℤ × ℤ)) : ℤ × List (ℤ × ℤ) :=
  match r.2 with
  | [] => r
  | g :: gs => (r.1 + if x then g.2 else g.1, gs)

def branchSearch : ℕ → List (ℤ × List (ℤ × ℤ)) → Bool
  | 0, rules => rules.any fun r => decide (r.1 ≤ 0)
  | n + 1, rules => rules.any (fun r => decide (r.1 + maxSum r.2 ≤ 0)) ||
      (branchSearch n (rules.map (advanceRule false)) &&
        branchSearch n (rules.map (advanceRule true)))

theorem choiceSum_le_maxSum : ∀ (gs : List (ℤ × ℤ)) (l : List Bool),
    l.length = gs.length → choiceSum gs l ≤ maxSum gs
  | [], [], _ => le_rfl
  | g :: gs, x :: l, h => by
    have ih := choiceSum_le_maxSum gs l (by simpa using h)
    have : (if x then g.2 else g.1) ≤ max g.1 g.2 := by
      cases x
      · exact le_max_left _ _
      · exact le_max_right _ _
    simp only [choiceSum, maxSum]
    linarith
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem branchSearch_sound : ∀ (n : ℕ) (rules : List (ℤ × List (ℤ × ℤ))),
    branchSearch n rules = true → (∀ r ∈ rules, r.2.length = n) →
    ∀ l : List Bool, l.length = n → ∃ r ∈ rules, r.1 + choiceSum r.2 l ≤ 0
  | 0, rules, h, _, l, hl => by
    simp only [branchSearch, List.any_eq_true, decide_eq_true_eq] at h
    obtain ⟨r, hr, hle⟩ := h
    refine ⟨r, hr, ?_⟩
    rw [List.length_eq_zero_iff.mp hl]
    obtain ⟨K, gs⟩ := r
    cases gs <;> simpa [choiceSum] using hle
  | n + 1, rules, h, hlen, l, hl => by
    simp only [branchSearch, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true,
      decide_eq_true_eq] at h
    rcases h with ⟨r, hr, hle⟩ | ⟨h0, h1⟩
    · refine ⟨r, hr, ?_⟩
      have := choiceSum_le_maxSum r.2 l (by rw [hl, hlen r hr])
      linarith
    · obtain ⟨x, l', rfl⟩ : ∃ x l', l = x :: l' := by
        cases l with
        | nil => simp at hl
        | cons x l' => exact ⟨x, l', rfl⟩
      have hl' : l'.length = n := by simpa using hl
      have key : ∀ (y : Bool), branchSearch n (rules.map (advanceRule y)) = true →
          ∃ r ∈ rules, r.1 + choiceSum r.2 (y :: l') ≤ 0 := by
        intro y hy
        have hlen' : ∀ r ∈ rules.map (advanceRule y), r.2.length = n := by
          intro r hr
          obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
          obtain ⟨K, gs⟩ := r0
          have := hlen _ hr0
          cases gs with
          | nil => simp at this
          | cons g gs => simpa [advanceRule] using this
        obtain ⟨r, hr, hle⟩ := branchSearch_sound n _ hy hlen' l' hl'
        obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
        refine ⟨r0, hr0, ?_⟩
        obtain ⟨K, gs⟩ := r0
        have := hlen _ hr0
        cases gs with
        | nil => simp at this
        | cons g gs =>
          simp only [advanceRule] at hle
          simp only [choiceSum]
          linarith
      cases x
      · exact key false h0
      · exact key true h1

def succMod (k i : ℕ) : ℕ := (i + 1) % k

def predMod (k i : ℕ) : ℕ := (i + k - 1) % k

def runBack (k : ℕ) (lab : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, v => v
  | n + 1, v => if lab (predMod k v) then runBack k lab n (predMod k v) else v

def rotationTable (k : ℕ) (lab : ℕ → Bool) : List ℕ :=
  (List.range k).map fun v => if lab v then succMod k v else runBack k lab k v

def pairList : ℕ → List (ℕ × ℕ)
  | 0 => []
  | k + 1 => pairList k ++ (List.range k).map fun i => (i, k)

def pairIndex (i j : ℕ) : ℕ := j * (j - 1) / 2 + i

def codeBit (b x y : ℕ) : Bool :=
  if x = y then false else if x < y then b.testBit (pairIndex x y) else b.testBit (pairIndex y x)

def mismatch (a x : Bool) : ℤ := if a = x then 0 else 1

def pairTerm (k b : ℕ) (α μ p : ℤ) (R R' : ℕ → ℕ) (i j : ℕ) (a : Bool) : ℤ :=
  2 * α * (mismatch a (codeBit b i j) + mismatch a (codeBit b (succMod k i) (succMod k j))) +
    2 * μ * (mismatch a (codeBit b (R i) (R j)) + mismatch a (codeBit b (R' i) (R' j))) -
    2 * p * (mismatch a (codeBit b i (succMod k j)) + mismatch a (codeBit b j (succMod k i)))

def diagonalCount (k b : ℕ) : ℤ :=
  ((List.range k).map fun i => if codeBit b i (succMod k i) then (1 : ℤ) else 0).sum

def ruleData (k b : ℕ) (α μ p : ℤ) (lab lab' : ℕ → Bool) : ℤ × List (ℤ × ℤ) :=
  let t := rotationTable k lab
  let t' := rotationTable k lab'
  (-(2 * p) * diagonalCount k b, (pairList k).map fun ij =>
    (pairTerm k b α μ p (fun v => t.getD v 0) (fun v => t'.getD v 0) ij.1 ij.2 false,
      pairTerm k b α μ p (fun v => t.getD v 0) (fun v => t'.getD v 0) ij.1 ij.2 true))

def ruleList (k b : ℕ) (α₀ α μ p : ℤ) (zs : List ℕ) : List (ℤ × List (ℤ × ℤ)) :=
  ruleData k b α₀ 0 p (Nat.testBit 0) (fun i => !Nat.testBit 0 i) ::
    zs.map fun z => ruleData k b α μ p (Nat.testBit z) (fun i => !Nat.testBit z i)

def checkCode (k b : ℕ) (α₀ α μ p : ℤ) (zs : List ℕ) : Bool :=
  branchSearch (pairList k).length (ruleList k b α₀ α μ p zs)

def RuleCover (k b : ℕ) (α₀ α μ p : ℤ) (zs : List ℕ) : Prop :=
  ∀ l : List Bool, l.length = (pairList k).length →
    ∃ r ∈ ruleList k b α₀ α μ p zs, r.1 + choiceSum r.2 l ≤ 0

theorem ruleCover_of_checkCode {k b : ℕ} {α₀ α μ p : ℤ} {zs : List ℕ}
    (h : checkCode k b α₀ α μ p zs = true) : RuleCover k b α₀ α μ p zs := by
  have h' : branchSearch (pairList k).length (ruleList k b α₀ α μ p zs) = true := h
  have hlen : ∀ r ∈ ruleList k b α₀ α μ p zs, r.2.length = (pairList k).length := by
    intro r hr
    simp only [ruleList, List.mem_cons, List.mem_map] at hr
    rcases hr with rfl | ⟨z, _, rfl⟩ <;> simp [ruleData]
  intro l hl
  exact branchSearch_sound _ _ h' hlen l hl

def checkList (k : ℕ) (α₀ α μ p : ℤ) : ℕ → ℕ → List (ℕ × List ℕ) → Bool
  | 0, _, _ => true
  | n + 1, b, [] => checkCode k b α₀ α μ p [] && checkList k α₀ α μ p n (b + 1) []
  | n + 1, b, g :: hs => bif g.1 == b then
      checkCode k b α₀ α μ p (g.2.map (· % 2 ^ k)) && checkList k α₀ α μ p n (b + 1) hs
    else checkCode k b α₀ α μ p [] && checkList k α₀ α μ p n (b + 1) (g :: hs)

theorem checkList_sound (k : ℕ) (α₀ α μ p : ℤ) :
    ∀ n b₀ hs, checkList k α₀ α μ p n b₀ hs = true →
      ∀ b, b₀ ≤ b → b < b₀ + n → ∃ zs : List ℕ, (∀ z ∈ zs, z < 2 ^ k) ∧
        RuleCover k b α₀ α μ p zs
  | 0, _, _, _, _, h1, h2 => by omega
  | n + 1, b₀, [], h, b, h1, h2 => by
    simp only [checkList, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact ⟨[], by simp, ruleCover_of_checkCode h.1⟩
    · exact checkList_sound k α₀ α μ p n (b₀ + 1) [] h.2 b hlt (by omega)
  | n + 1, b₀, g :: hs, h, b, h1, h2 => by
    simp only [checkList] at h
    cases hc : (g.1 == b₀) <;>
      simp only [hc, Bool.cond_true, Bool.cond_false, Bool.and_eq_true] at h
    · rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · exact ⟨[], by simp, ruleCover_of_checkCode h.1⟩
      · exact checkList_sound k α₀ α μ p n (b₀ + 1) _ h.2 b hlt (by omega)
    · rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · refine ⟨g.2.map (· % 2 ^ k), fun z hz => ?_, ruleCover_of_checkCode h.1⟩
        obtain ⟨z', _, rfl⟩ := List.mem_map.mp hz
        exact Nat.mod_lt _ (by positivity)
      · exact checkList_sound k α₀ α μ p n (b₀ + 1) _ h.2 b hlt (by omega)

def encodeBits : List Bool → ℕ
  | [] => 0
  | x :: l => 2 * encodeBits l + if x then 1 else 0

theorem testBit_encodeBits : ∀ (l : List Bool) (t : ℕ),
    (encodeBits l).testBit t = (l[t]?).getD false
  | [], t => by simp [encodeBits]
  | x :: l, 0 => by
    cases x <;> simp [encodeBits, Nat.testBit_zero]
  | x :: l, t + 1 => by
    rw [Nat.testBit_add_one, List.getElem?_cons_succ, ← testBit_encodeBits l t]
    congr 1
    simp only [encodeBits]
    split_ifs <;> omega

theorem encodeBits_lt : ∀ l : List Bool, encodeBits l < 2 ^ l.length
  | [] => by simp [encodeBits]
  | x :: l => by
    have := encodeBits_lt l
    simp only [encodeBits, List.length_cons, pow_succ]
    split_ifs <;> omega

theorem list_sum_range (f : ℕ → ℤ) : ∀ n, ((List.range n).map f).sum = ∑ i ∈ range n, f i
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, list_sum_range f n, sum_range_succ]
    simp

theorem sum_range_sq_eq (F : ℕ → ℕ → ℤ) : ∀ k, ∑ i ∈ range k, ∑ j ∈ range k, F i j =
    ∑ i ∈ range k, F i i + ((pairList k).map fun ij => F ij.1 ij.2 + F ij.2 ij.1).sum
  | 0 => by simp [pairList]
  | k + 1 => by
    have ih := sum_range_sq_eq F k
    simp only [sum_range_succ, sum_add_distrib, pairList, List.map_append, List.sum_append,
      List.map_map]
    have e : ((List.range k).map ((fun ij : ℕ × ℕ => F ij.1 ij.2 + F ij.2 ij.1) ∘
        fun i => (i, k))).sum = ∑ i ∈ range k, F i k + ∑ i ∈ range k, F k i := by
      rw [← sum_add_distrib, ← list_sum_range]
      rfl
    rw [e]
    linarith

theorem choiceSum_map {X : Type*} (ps : List X) (g : X → ℤ × ℤ) (a : X → Bool) :
    choiceSum (ps.map g) (ps.map a) = (ps.map fun x => if a x then (g x).2 else (g x).1).sum := by
  induction ps with
  | nil => rfl
  | cons x ps ih => simp [choiceSum, ih]

theorem codeBit_comm (b x y : ℕ) : codeBit b x y = codeBit b y x := by
  unfold codeBit
  split_ifs <;> first | rfl | omega

theorem codeBit_self (b x : ℕ) : codeBit b x x = false := by simp [codeBit]

theorem abs_ite_sub_ite (u v : Bool) :
    |(if u then (1 : ℝ) else 0) - (if v then 1 else 0)| = ((mismatch u v : ℤ) : ℝ) := by
  cases u <;> cases v <;> simp [mismatch]

theorem val_add_one_eq {k : ℕ} [NeZero k] (x : ZMod k) : (x + 1).val = succMod k x.val := by
  rw [ZMod.val_add, ZMod.val_one_eq_one_mod, succMod, Nat.add_mod_mod]

theorem sum_zmod_eq_sum_range {k : ℕ} [NeZero k] (F : ℕ → ℝ) :
    ∑ x : ZMod k, F x.val = ∑ i ∈ range k, F i :=
  calc ∑ x : ZMod k, F x.val = ∑ u ∈ range k, F (u : ZMod k).val :=
        (sum_range_natCast (ℓ := k) (fun x : ZMod k => F x.val)).symm
    _ = _ := sum_congr rfl fun i hi => by rw [ZMod.val_cast_of_lt (mem_range.mp hi)]

theorem ite_true_false (f : Bool → ℤ) (x : Bool) : (if x then f true else f false) = f x := by
  cases x <;> rfl

variable {k : ℕ} [NeZero k]

theorem rule_identity (A B : ZMod k → ZMod k → ℝ) (b : ℕ)
    (hb : ∀ x y : ZMod k, B x y = if codeBit b x.val y.val then 1 else 0)
    (a : ℕ → ℕ → Bool) (ha : ∀ x y : ZMod k, A x y = if a x.val y.val then 1 else 0)
    (haSymm : ∀ i j, a i j = a j i) (haDiag : ∀ i, a i i = false) (α μ p : ℤ)
    (lab lab' : ℕ → Bool) (R R' : ZMod k → ZMod k)
    (hR : ∀ x, (R x).val = (rotationTable k lab).getD x.val 0)
    (hR' : ∀ x, (R' x).val = (rotationTable k lab').getD x.val 0) :
    (α : ℝ) * (shiftCost A B 0 0 + shiftCost A B 1 1) +
        μ * (rotationCost A B R + rotationCost A B R') - 2 * p * shiftCost A B 0 1 =
      (((ruleData k b α μ p lab lab').1 +
        choiceSum (ruleData k b α μ p lab lab').2 ((pairList k).map fun ij => a ij.1 ij.2) : ℤ)
          : ℝ) := by
  set τ : ℕ → ℕ → ℤ := fun i j =>
    α * (mismatch (a i j) (codeBit b i j) +
      mismatch (a i j) (codeBit b (succMod k i) (succMod k j))) +
    μ * (mismatch (a i j) (codeBit b ((rotationTable k lab).getD i 0)
        ((rotationTable k lab).getD j 0)) +
      mismatch (a i j) (codeBit b ((rotationTable k lab').getD i 0)
        ((rotationTable k lab').getD j 0))) -
    2 * p * mismatch (a i j) (codeBit b i (succMod k j)) with hτ
  have step1 : (α : ℝ) * (shiftCost A B 0 0 + shiftCost A B 1 1) +
      μ * (rotationCost A B R + rotationCost A B R') - 2 * p * shiftCost A B 0 1 =
      ∑ x : ZMod k, ∑ y : ZMod k, ((τ x.val y.val : ℤ) : ℝ) := by
    simp only [shiftCost, rotationCost, add_zero, mul_add, mul_sum, ← sum_add_distrib,
      ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [ha, hb, hb, hb, hb, hb, val_add_one_eq, val_add_one_eq, hR, hR, hR', hR',
      abs_ite_sub_ite, abs_ite_sub_ite, abs_ite_sub_ite, abs_ite_sub_ite, abs_ite_sub_ite]
    simp only [hτ]
    push_cast
    ring
  have step2 : ∑ x : ZMod k, ∑ y : ZMod k, ((τ x.val y.val : ℤ) : ℝ) =
      ∑ i ∈ range k, ∑ j ∈ range k, ((τ i j : ℤ) : ℝ) :=
    calc ∑ x : ZMod k, ∑ y : ZMod k, ((τ x.val y.val : ℤ) : ℝ) =
        ∑ i ∈ range k, ∑ y : ZMod k, ((τ i y.val : ℤ) : ℝ) :=
          sum_zmod_eq_sum_range (fun i => ∑ y : ZMod k, ((τ i y.val : ℤ) : ℝ))
      _ = _ := sum_congr rfl fun i _ => sum_zmod_eq_sum_range (fun j => ((τ i j : ℤ) : ℝ))
  have step3 : ∑ i ∈ range k, ∑ j ∈ range k, ((τ i j : ℤ) : ℝ) =
      ((∑ i ∈ range k, ∑ j ∈ range k, τ i j : ℤ) : ℝ) := by
    push_cast
    rfl
  have hdiag : ∀ i, τ i i = -(2 * p) * (if codeBit b i (succMod k i) then 1 else 0) := by
    intro i
    simp only [hτ, haDiag, codeBit_self]
    cases codeBit b i (succMod k i) <;> simp [mismatch]
  have hpair : ∀ i j, τ i j + τ j i = pairTerm k b α μ p (fun v => (rotationTable k lab).getD v 0)
      (fun v => (rotationTable k lab').getD v 0) i j (a i j) := by
    intro i j
    simp only [hτ, pairTerm]
    rw [haSymm j i, codeBit_comm b j i, codeBit_comm b (succMod k j) (succMod k i),
      codeBit_comm b ((rotationTable k lab).getD j 0) ((rotationTable k lab).getD i 0),
      codeBit_comm b ((rotationTable k lab').getD j 0) ((rotationTable k lab').getD i 0)]
    ring
  rw [step1, step2, step3, sum_range_sq_eq τ k]
  congr 1
  simp only [ruleData, hdiag, hpair, choiceSum_map, diagonalCount, list_sum_range, mul_sum,
    ite_true_false]

theorem exists_code (hidx : ∀ i j, i < j → j < k → (pairList k)[pairIndex i j]? = some (i, j))
    (B : ZMod k → ZMod k → ℝ) (hB : IsAdjacencyMatrix B) :
    ∃ b < 2 ^ (pairList k).length,
      ∀ x y : ZMod k, B x y = if codeBit b x.val y.val then 1 else 0 := by
  classical
  obtain ⟨l, hl⟩ : ∃ l, l = (pairList k).map fun ij =>
      decide (B (ij.1 : ZMod k) (ij.2 : ZMod k) = 1) := ⟨_, rfl⟩
  have hlt : encodeBits l < 2 ^ (pairList k).length := by
    have h := encodeBits_lt l
    rw [hl, List.length_map] at h
    rw [hl]
    exact h
  refine ⟨encodeBits l, hlt, fun x y => ?_⟩
  have hval : ∀ x y : ZMod k, x.val < y.val → codeBit (encodeBits l) x.val y.val =
      decide (B x y = 1) := by
    intro x y hxy
    have hne : x.val ≠ y.val := hxy.ne
    simp [codeBit, hne, hxy, testBit_encodeBits, hl, hidx x.val y.val hxy (ZMod.val_lt y)]
  have h01 : ∀ x y, B x y = if decide (B x y = 1) then 1 else 0 := by
    intro x y
    rcases hB.1 x y with h | h <;> simp [h]
  rcases lt_trichotomy x.val y.val with h | h | h
  · rw [hval x y h, ← h01]
  · have : x = y := ZMod.val_injective k h
    subst this
    rw [codeBit_self, hB.2.2]
    simp
  · rw [codeBit_comm, hval y x h, hB.2.1 x y, ← h01]

theorem forms_of_check
    (hidx : ∀ i j, i < j → j < k → (pairList k)[pairIndex i j]? = some (i, j))
    (hrot : ∀ z < 2 ^ k, ∀ x : ZMod k,
      (runRotation (Equiv.addRight 1) (fun y => z.testBit y.val) x).val =
        (rotationTable k (Nat.testBit z)).getD x.val 0 ∧
      (runRotation (Equiv.addRight 1) (fun y => !z.testBit y.val) x).val =
        (rotationTable k (fun i => !Nat.testBit z i)).getD x.val 0)
    (α₀ α μ p : ℤ)
    (hcheck : ∀ b < 2 ^ (pairList k).length, ∃ zs : List ℕ, (∀ z ∈ zs, z < 2 ^ k) ∧
      RuleCover k b α₀ α μ p zs)
    (A B : ZMod k → ZMod k → ℝ) (hA : IsAdjacencyMatrix A) (hB : IsAdjacencyMatrix B) :
    (α₀ : ℝ) * (shiftCost A B 0 0 + shiftCost A B 1 1) - 2 * p * shiftCost A B 0 1 ≤ 0 ∨
      ∃ ζ : ZMod k → Bool, (α : ℝ) * (shiftCost A B 0 0 + shiftCost A B 1 1) +
        μ * (rotationCost A B (runRotation (Equiv.addRight 1) ζ) +
          rotationCost A B (runRotation (Equiv.addRight 1) (fun i => !ζ i))) -
        2 * p * shiftCost A B 0 1 ≤ 0 := by
  classical
  obtain ⟨b, hbk, hb⟩ := exists_code hidx B hB
  obtain ⟨zs, hz, hcb⟩ := hcheck b hbk
  set a : ℕ → ℕ → Bool := fun i j => decide (A (i : ZMod k) (j : ZMod k) = 1)
  have ha : ∀ x y : ZMod k, A x y = if a x.val y.val then 1 else 0 := by
    intro x y
    simp only [a, ZMod.natCast_zmod_val]
    rcases hA.1 x y with h | h <;> simp [h]
  have haSymm : ∀ i j, a i j = a j i := fun i j => by simp only [a, hA.2.1]
  have haDiag : ∀ i, a i i = false := fun i => by simp [a, hA.2.2]
  obtain ⟨r, hr, hle⟩ := hcb ((pairList k).map fun ij => a ij.1 ij.2) (by simp)
  simp only [ruleList, List.mem_cons, List.mem_map] at hr
  rcases hr with rfl | ⟨z, hzmem, rfl⟩
  · left
    have h0 := hrot 0 (by positivity)
    have e := rule_identity A B b hb a ha haSymm haDiag α₀ 0 p (Nat.testBit 0)
      (fun i => !Nat.testBit 0 i) _ _ (fun x => (h0 x).1) (fun x => (h0 x).2)
    have hle' : (((ruleData k b α₀ 0 p (Nat.testBit 0) (fun i => !Nat.testBit 0 i)).1 +
        choiceSum (ruleData k b α₀ 0 p (Nat.testBit 0) (fun i => !Nat.testBit 0 i)).2
          ((pairList k).map fun ij => a ij.1 ij.2) : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hle
    rw [← e] at hle'
    simpa using hle'
  · right
    have h0 := hrot z (hz z hzmem)
    refine ⟨fun y => z.testBit y.val, ?_⟩
    have e := rule_identity A B b hb a ha haSymm haDiag α μ p (Nat.testBit z)
      (fun i => !Nat.testBit z i) _ _ (fun x => (h0 x).1) (fun x => (h0 x).2)
    have hle' : (((ruleData k b α μ p (Nat.testBit z) (fun i => !Nat.testBit z i)).1 +
        choiceSum (ruleData k b α μ p (Nat.testBit z) (fun i => !Nat.testBit z i)).2
          ((pairList k).map fun ij => a ij.1 ij.2) : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hle
    rw [← e] at hle'
    exact hle'

theorem cycleCondition_of_forms {A B : ZMod k → ZMod k → ℝ} {p q : ℕ} (hq : 0 < q)
    (h : ((2 * q - p : ℤ) : ℝ) * (shiftCost A B 0 0 + shiftCost A B 1 1) -
        2 * (p : ℤ) * shiftCost A B 0 1 ≤ 0 ∨
      ∃ ζ : ZMod k → Bool, ((3 * q - 2 * p : ℤ) : ℝ) * (shiftCost A B 0 0 + shiftCost A B 1 1) +
        ((p - q : ℤ) : ℝ) * (rotationCost A B (runRotation (Equiv.addRight 1) ζ) +
          rotationCost A B (runRotation (Equiv.addRight 1) (fun i => !ζ i))) -
        2 * (p : ℤ) * shiftCost A B 0 1 ≤ 0) :
    CycleCondition ((p : ℝ) / q) A B := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hX : meanShiftCost A B = (shiftCost A B 0 0 + shiftCost A B 1 1) / 2 := rfl
  rcases h with h | ⟨ζ, h⟩
  · left
    push_cast at h
    rw [div_mul_eq_mul_div, le_div_iff₀ hqr, hX]
    linarith
  · right
    refine ⟨ζ, ?_⟩
    push_cast at h
    have hW : meanRotationCost A B ζ = (rotationCost A B (runRotation (Equiv.addRight 1) ζ) +
        rotationCost A B (runRotation (Equiv.addRight 1) (fun i => !ζ i))) / 2 := rfl
    have key : (p : ℝ) / q * (meanShiftCost A B + shiftCost A B 0 1) -
        ((3 - (p : ℝ) / q) * meanShiftCost A B + ((p : ℝ) / q - 1) * meanRotationCost A B ζ) =
        -(((3 * q - 2 * p) * (shiftCost A B 0 0 + shiftCost A B 1 1) +
          (p - q) * (rotationCost A B (runRotation (Equiv.addRight 1) ζ) +
            rotationCost A B (runRotation (Equiv.addRight 1) (fun i => !ζ i))) -
          2 * p * shiftCost A B 0 1)) * (1 / (2 * q)) := by
      rw [hW, hX]
      have hq0 : (q : ℝ) ≠ 0 := hqr.ne'
      field_simp
      ring
    have : 0 ≤ -(((3 * q - 2 * p) * (shiftCost A B 0 0 + shiftCost A B 1 1) +
          (p - q) * (rotationCost A B (runRotation (Equiv.addRight 1) ζ) +
            rotationCost A B (runRotation (Equiv.addRight 1) (fun i => !ζ i))) -
          2 * p * shiftCost A B 0 1)) * (1 / (2 * q)) :=
      mul_nonneg (by linarith) (by positivity)
    linarith

theorem separatedCycleCondition_of_forms {A B : ZMod k → ZMod k → ℝ} {p q : ℕ} (hq : 0 < q)
    (h : ((2 * q - p : ℤ) : ℝ) * (shiftCost A B 0 0 + shiftCost A B 1 1) -
        2 * (p : ℤ) * shiftCost A B 0 1 ≤ 0 ∨
      ∃ ζ : ZMod k → Bool, ((4 * q - 3 * p : ℤ) : ℝ) * (shiftCost A B 0 0 + shiftCost A B 1 1) +
        ((2 * (p - q) : ℤ) : ℝ) * (rotationCost A B (runRotation (Equiv.addRight 1) ζ) +
          rotationCost A B (runRotation (Equiv.addRight 1) (fun i => !ζ i))) -
        2 * (p : ℤ) * shiftCost A B 0 1 ≤ 0) :
    SeparatedCycleCondition ((p : ℝ) / q) A B := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hX : meanShiftCost A B = (shiftCost A B 0 0 + shiftCost A B 1 1) / 2 := rfl
  rcases h with h | ⟨ζ, h⟩
  · left
    push_cast at h
    rw [div_mul_eq_mul_div, le_div_iff₀ hqr, hX]
    linarith
  · right
    refine ⟨ζ, ?_⟩
    push_cast at h
    have hW : meanRotationCost A B ζ = (rotationCost A B (runRotation (Equiv.addRight 1) ζ) +
        rotationCost A B (runRotation (Equiv.addRight 1) (fun i => !ζ i))) / 2 := rfl
    have key : (p : ℝ) / q * (meanShiftCost A B + shiftCost A B 0 1) -
        (2 * (2 - (p : ℝ) / q) * meanShiftCost A B +
          2 * ((p : ℝ) / q - 1) * meanRotationCost A B ζ) =
        -(((4 * q - 3 * p) * (shiftCost A B 0 0 + shiftCost A B 1 1) +
          2 * (p - q) * (rotationCost A B (runRotation (Equiv.addRight 1) ζ) +
            rotationCost A B (runRotation (Equiv.addRight 1) (fun i => !ζ i))) -
          2 * p * shiftCost A B 0 1)) * (1 / (2 * q)) := by
      rw [hW, hX]
      have hq0 : (q : ℝ) ≠ 0 := hqr.ne'
      field_simp
      ring
    have : 0 ≤ -(((4 * q - 3 * p) * (shiftCost A B 0 0 + shiftCost A B 1 1) +
          2 * (p - q) * (rotationCost A B (runRotation (Equiv.addRight 1) ζ) +
            rotationCost A B (runRotation (Equiv.addRight 1) (fun i => !ζ i))) -
          2 * p * shiftCost A B 0 1)) * (1 / (2 * q)) :=
      mul_nonneg (by linarith) (by positivity)
    linarith

def conditionCheck (k p q : ℕ) (hs : List (ℕ × List ℕ)) : Bool :=
  checkList k (2 * q - p) (3 * q - 2 * p) (p - q) p (2 ^ (pairList k).length) 0 hs

def separatedCheck (k p q : ℕ) (hs : List (ℕ × List ℕ)) : Bool :=
  checkList k (2 * q - p) (4 * q - 3 * p) (2 * (p - q)) p (2 ^ (pairList k).length) 0 hs

theorem cycleCondition_of_conditionCheck
    (hidx : ∀ i j, i < j → j < k → (pairList k)[pairIndex i j]? = some (i, j))
    (hrot : ∀ z < 2 ^ k, ∀ x : ZMod k,
      (runRotation (Equiv.addRight 1) (fun y => z.testBit y.val) x).val =
        (rotationTable k (Nat.testBit z)).getD x.val 0 ∧
      (runRotation (Equiv.addRight 1) (fun y => !z.testBit y.val) x).val =
        (rotationTable k (fun i => !Nat.testBit z i)).getD x.val 0)
    (p q : ℕ) (hs : List (ℕ × List ℕ)) (hq : 0 < q) (h : conditionCheck k p q hs = true)
    (A B : ZMod k → ZMod k → ℝ) (hA : IsAdjacencyMatrix A) (hB : IsAdjacencyMatrix B) :
    CycleCondition ((p : ℝ) / q) A B :=
  cycleCondition_of_forms hq (forms_of_check hidx hrot _ _ _ _
    (fun b hb => checkList_sound k _ _ _ _ _ 0 hs h b (Nat.zero_le b) (by omega)) A B hA hB)

theorem separatedCycleCondition_of_separatedCheck
    (hidx : ∀ i j, i < j → j < k → (pairList k)[pairIndex i j]? = some (i, j))
    (hrot : ∀ z < 2 ^ k, ∀ x : ZMod k,
      (runRotation (Equiv.addRight 1) (fun y => z.testBit y.val) x).val =
        (rotationTable k (Nat.testBit z)).getD x.val 0 ∧
      (runRotation (Equiv.addRight 1) (fun y => !z.testBit y.val) x).val =
        (rotationTable k (fun i => !Nat.testBit z i)).getD x.val 0)
    (p q : ℕ) (hs : List (ℕ × List ℕ)) (hq : 0 < q) (h : separatedCheck k p q hs = true)
    (A B : ZMod k → ZMod k → ℝ) (hA : IsAdjacencyMatrix A) (hB : IsAdjacencyMatrix B) :
    SeparatedCycleCondition ((p : ℝ) / q) A B :=
  separatedCycleCondition_of_forms hq (forms_of_check hidx hrot _ _ _ _
    (fun b hb => checkList_sound k _ _ _ _ _ 0 hs h b (Nat.zero_le b) (by omega)) A B hA hB)

end B0144
