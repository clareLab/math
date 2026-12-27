module

public import B0144.BitSlicedArithmetic
public import B0144.CycleCertificate

@[expose] public section

namespace B0144

open Statements

def pairBit (b x y : ℕ) : ℕ := if codeBit b x y then 1 else 0

def maxLeft (k b α μ p : ℕ) (R R' : ℕ → ℕ) (i j : ℕ) : ℕ :=
  α * (pairBit b i j + pairBit b (succMod k i) (succMod k j)) +
    μ * (pairBit b (R i) (R j) + pairBit b (R' i) (R' j)) +
    p * ((1 - pairBit b i (succMod k j)) + (1 - pairBit b j (succMod k i)))

def maxRight (k b α μ p : ℕ) (R R' : ℕ → ℕ) (i j : ℕ) : ℕ :=
  α * ((1 - pairBit b i j) + (1 - pairBit b (succMod k i) (succMod k j))) +
    μ * ((1 - pairBit b (R i) (R j)) + (1 - pairBit b (R' i) (R' j))) +
    p * (pairBit b i (succMod k j) + pairBit b j (succMod k i))

def maxTerm (k b α μ p : ℕ) (R R' : ℕ → ℕ) (i j : ℕ) : ℕ :=
  max (maxLeft k b α μ p R R' i j) (maxRight k b α μ p R R' i j)

def maxTermSum (k b α μ p : ℕ) (R R' : ℕ → ℕ) : ℕ :=
  ((pairList k).map fun ij => maxTerm k b α μ p R R' ij.1 ij.2).sum

def diagonalBits (k b : ℕ) : ℕ :=
  ((List.range k).map fun i => pairBit b i (succMod k i)).sum

def MaxTermTest (k b α μ p : ℕ) (R R' : ℕ → ℕ) : Prop :=
  maxTermSum k b α μ p R R' ≤ p * diagonalBits k b + 2 * p * (pairList k).length

theorem pairTerm_false (k b α μ p : ℕ) (R R' : ℕ → ℕ) (i j : ℕ) :
    pairTerm k b α μ p R R' i j false = 2 * (maxLeft k b α μ p R R' i j : ℤ) - 4 * p := by
  unfold pairTerm maxLeft pairBit
  generalize codeBit b i j = x1
  generalize codeBit b (succMod k i) (succMod k j) = x2
  generalize codeBit b (R i) (R j) = x3
  generalize codeBit b (R' i) (R' j) = x4
  generalize codeBit b i (succMod k j) = x5
  generalize codeBit b j (succMod k i) = x6
  cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> cases x5 <;> cases x6 <;>
    simp [mismatch] <;> ring

theorem pairTerm_true (k b α μ p : ℕ) (R R' : ℕ → ℕ) (i j : ℕ) :
    pairTerm k b α μ p R R' i j true = 2 * (maxRight k b α μ p R R' i j : ℤ) - 4 * p := by
  unfold pairTerm maxRight pairBit
  generalize codeBit b i j = x1
  generalize codeBit b (succMod k i) (succMod k j) = x2
  generalize codeBit b (R i) (R j) = x3
  generalize codeBit b (R' i) (R' j) = x4
  generalize codeBit b i (succMod k j) = x5
  generalize codeBit b j (succMod k i) = x6
  cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> cases x5 <;> cases x6 <;>
    simp [mismatch] <;> ring

theorem pairTerm_le_maxTerm (k b α μ p : ℕ) (R R' : ℕ → ℕ) (i j : ℕ) (a : Bool) :
    pairTerm k b α μ p R R' i j a ≤ 2 * (maxTerm k b α μ p R R' i j : ℤ) - 4 * p := by
  have hl : (maxLeft k b α μ p R R' i j : ℤ) ≤ maxTerm k b α μ p R R' i j :=
    Nat.cast_le.mpr (le_max_left _ _)
  have hr : (maxRight k b α μ p R R' i j : ℤ) ≤ maxTerm k b α μ p R R' i j :=
    Nat.cast_le.mpr (le_max_right _ _)
  cases a
  · rw [pairTerm_false]
    linarith
  · rw [pairTerm_true]
    linarith

theorem choiceSum_le {X : Type*} (g : X → ℤ × ℤ) (c : X → ℤ)
    (hg : ∀ x, (g x).1 ≤ c x ∧ (g x).2 ≤ c x) :
    ∀ (ps : List X) (l : List Bool), l.length = ps.length →
      choiceSum (ps.map g) l ≤ (ps.map c).sum
  | [], [], _ => le_rfl
  | x :: ps, a :: l, h => by
    have ih := choiceSum_le g c hg ps l (by simpa using h)
    have : (if a then (g x).2 else (g x).1) ≤ c x := by
      cases a
      · exact (hg x).1
      · exact (hg x).2
    simp only [List.map_cons, choiceSum, List.sum_cons]
    linarith
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem sum_map_two_mul_sub {X : Type*} (f : X → ℕ) (p : ℕ) :
    ∀ ps : List X, (ps.map fun x => 2 * (f x : ℤ) - 4 * p).sum =
      2 * ((ps.map f).sum : ℕ) - 4 * p * ps.length
  | [] => by simp
  | x :: ps => by
    rw [List.map_cons, List.sum_cons, sum_map_two_mul_sub f p ps, List.map_cons, List.sum_cons,
      List.length_cons]
    push_cast
    ring

theorem diagonalCount_eq (k b : ℕ) : diagonalCount k b = (diagonalBits k b : ℤ) := by
  unfold diagonalCount diagonalBits
  rw [Nat.cast_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, pairBit]
  split_ifs <;> simp

theorem rule_le_of_maxTermTest {k b α μ p : ℕ} {lab lab' : ℕ → Bool}
    (h : MaxTermTest k b α μ p (fun v => (rotationTable k lab).getD v 0)
      (fun v => (rotationTable k lab').getD v 0))
    (l : List Bool) (hl : l.length = (pairList k).length) :
    (ruleData k b α μ p lab lab').1 + choiceSum (ruleData k b α μ p lab lab').2 l ≤ 0 := by
  simp only [ruleData]
  set R : ℕ → ℕ := fun v => (rotationTable k lab).getD v 0
  set R' : ℕ → ℕ := fun v => (rotationTable k lab').getD v 0
  have hc := choiceSum_le
    (fun ij : ℕ × ℕ => (pairTerm k b α μ p R R' ij.1 ij.2 false,
      pairTerm k b α μ p R R' ij.1 ij.2 true))
    (fun ij => 2 * (maxTerm k b α μ p R R' ij.1 ij.2 : ℤ) - 4 * p)
    (fun ij => ⟨pairTerm_le_maxTerm k b α μ p R R' ij.1 ij.2 false,
      pairTerm_le_maxTerm k b α μ p R R' ij.1 ij.2 true⟩)
    (pairList k) l hl
  rw [sum_map_two_mul_sub] at hc
  rw [diagonalCount_eq]
  have ht : (maxTermSum k b α μ p R R' : ℤ) ≤
      p * diagonalBits k b + 2 * p * (pairList k).length := by exact_mod_cast h
  unfold maxTermSum at ht
  linarith

theorem ruleCover_of_maxTermTest {k b α₀ α μ p : ℕ} {zs : List ℕ}
    (h : MaxTermTest k b α₀ 0 p (fun v => (rotationTable k (Nat.testBit 0)).getD v 0)
        (fun v => (rotationTable k (fun i => !Nat.testBit 0 i)).getD v 0) ∨
      ∃ z ∈ zs, MaxTermTest k b α μ p (fun v => (rotationTable k (Nat.testBit z)).getD v 0)
        (fun v => (rotationTable k (fun i => !Nat.testBit z i)).getD v 0)) :
    RuleCover k b α₀ α μ p zs := by
  intro l hl
  rcases h with h | ⟨z, hz, h⟩
  · refine ⟨_, List.mem_cons_self, ?_⟩
    have := rule_le_of_maxTermTest h l hl
    simpa using this
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_map_of_mem hz), rule_le_of_maxTermTest h l hl⟩

def lowPlane (t : ℕ) : ℕ → ℕ
  | 0 => 0
  | S + 1 => lowPlane t S ||| ((bif t == S then 2 ^ 2 ^ S - 1 else lowPlane t S) <<< 2 ^ S)

theorem testBit_lowPlane (t : ℕ) :
    ∀ S y, (lowPlane t S).testBit y = (decide (y < 2 ^ S) && y.testBit t)
  | 0, y => by
    by_cases hy : y < 1
    · obtain rfl : y = 0 := by omega
      simp [lowPlane]
    · simp [lowPlane, hy]
  | S + 1, y => by
    have hpow : 2 ^ (S + 1) = 2 ^ S + 2 ^ S := by rw [pow_succ]; ring
    simp only [lowPlane, Nat.testBit_or, Nat.testBit_shiftLeft, testBit_lowPlane t S]
    by_cases hy : y < 2 ^ S
    · have h2 : y < 2 ^ (S + 1) := by omega
      simp [hy, h2, show ¬ 2 ^ S ≤ y by omega]
    · obtain ⟨x, rfl⟩ : ∃ x, y = 2 ^ S + x := ⟨y - 2 ^ S, by omega⟩
      have hx : 2 ^ S + x - 2 ^ S = x := by omega
      rw [hx]
      by_cases hx2 : x < 2 ^ S
      · have h2 : 2 ^ S + x < 2 ^ (S + 1) := by omega
        cases ht : (t == S)
        · have htS : t ≠ S := by simpa using ht
          rcases Nat.lt_or_gt_of_ne htS with hlt | hgt
          · rw [Nat.testBit_two_pow_add_gt hlt]
            simp [hy, h2, hx2, testBit_lowPlane t S]
          · have hle : 2 ^ (S + 1) ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) hgt
            rw [Nat.testBit_lt_two_pow (show 2 ^ S + x < 2 ^ t by omega)]
            simp [testBit_lowPlane t S, Nat.testBit_lt_two_pow (show x < 2 ^ t by omega)]
        · obtain rfl : t = S := beq_iff_eq.mp ht
          rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hx2]
          simp [hy, h2, hx2]
      · have h2 : ¬ 2 ^ S + x < 2 ^ (S + 1) := by omega
        cases ht : (t == S) <;>
          simp [hy, h2, hx2, Nat.testBit_two_pow_sub_one, testBit_lowPlane t S]

def chunkPlane (S h t : ℕ) : ℕ :=
  if t < S then lowPlane t S else bif h.testBit (t - S) then 2 ^ 2 ^ S - 1 else 0

theorem testBit_chunkPlane {S y : ℕ} (hy : y < 2 ^ S) (h t : ℕ) :
    (chunkPlane S h t).testBit y = (2 ^ S * h + y).testBit t := by
  rw [Nat.testBit_two_pow_mul_add h hy]
  unfold chunkPlane
  by_cases ht : t < S
  · simp [ht, testBit_lowPlane, hy]
  · cases hb : h.testBit (t - S) <;> simp [ht, hy]

def slicedPair (S h x y : ℕ) : ℕ :=
  if x = y then 0 else if x < y then chunkPlane S h (pairIndex x y)
    else chunkPlane S h (pairIndex y x)

theorem bitIndicator_slicedPair {S pos : ℕ} (hpos : pos < 2 ^ S) (h x y : ℕ) :
    bitIndicator (slicedPair S h x y) pos = pairBit (2 ^ S * h + pos) x y := by
  unfold slicedPair pairBit codeBit bitIndicator
  by_cases hxy : x = y
  · simp [hxy]
  · by_cases hlt : x < y
    · simp [hxy, hlt, testBit_chunkPlane hpos]
    · simp [hxy, hlt, testBit_chunkPlane hpos]

theorem bitIndicator_xor_code {S pos : ℕ} (hpos : pos < 2 ^ S) (x : ℕ) :
    bitIndicator (x ^^^ (2 ^ 2 ^ S - 1)) pos = 1 - bitIndicator x pos := by
  unfold bitIndicator
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  cases x.testBit pos <;> simp [hpos]

def slicedLinear (α μ p x₁ x₂ x₃ x₄ x₅ x₆ : ℕ) : List ℕ :=
  addPlanes 0 (addPlanes 0 (scalePlanes (binaryDigits 8 α) (addPlanes 0 [x₁] [x₂]))
      (scalePlanes (binaryDigits 8 μ) (addPlanes 0 [x₃] [x₄])))
    (scalePlanes (binaryDigits 8 p) (addPlanes 0 [x₅] [x₆]))

theorem bitValue_slicedLinear {α μ p : ℕ} (hα : α < 2 ^ 8) (hμ : μ < 2 ^ 8) (hp : p < 2 ^ 8)
    (x₁ x₂ x₃ x₄ x₅ x₆ pos : ℕ) :
    bitValue (slicedLinear α μ p x₁ x₂ x₃ x₄ x₅ x₆) pos =
      α * (bitIndicator x₁ pos + bitIndicator x₂ pos) +
        μ * (bitIndicator x₃ pos + bitIndicator x₄ pos) +
        p * (bitIndicator x₅ pos + bitIndicator x₆ pos) := by
  simp only [slicedLinear, bitValue_addPlanes, bitValue_scalePlanes_binaryDigits hα,
    bitValue_scalePlanes_binaryDigits hμ, bitValue_scalePlanes_binaryDigits hp, bitValue,
    bitIndicator_zero]
  ring

def maxPlanes (M : ℕ) (u v : List ℕ) : List ℕ := selectPlanes (comparisonPlane M u v) u v

theorem bitValue_maxPlanes {M pos : ℕ} (hM : M.testBit pos = true) (u v : List ℕ) :
    bitValue (maxPlanes M u v) pos = max (bitValue u pos) (bitValue v pos) := by
  rw [maxPlanes, bitValue_selectPlanes, testBit_comparisonPlane_of_testBit hM]
  by_cases h : bitValue u pos ≤ bitValue v pos
  · simp [h]
  · simp [h]
    omega

def slicedMaxTerm (k S h α μ p : ℕ) (R R' : ℕ → ℕ) (i j : ℕ) : List ℕ :=
  maxPlanes (2 ^ 2 ^ S - 1)
    (slicedLinear α μ p (slicedPair S h i j) (slicedPair S h (succMod k i) (succMod k j))
      (slicedPair S h (R i) (R j)) (slicedPair S h (R' i) (R' j))
      (slicedPair S h i (succMod k j) ^^^ (2 ^ 2 ^ S - 1))
      (slicedPair S h j (succMod k i) ^^^ (2 ^ 2 ^ S - 1)))
    (slicedLinear α μ p (slicedPair S h i j ^^^ (2 ^ 2 ^ S - 1))
      (slicedPair S h (succMod k i) (succMod k j) ^^^ (2 ^ 2 ^ S - 1))
      (slicedPair S h (R i) (R j) ^^^ (2 ^ 2 ^ S - 1))
      (slicedPair S h (R' i) (R' j) ^^^ (2 ^ 2 ^ S - 1))
      (slicedPair S h i (succMod k j)) (slicedPair S h j (succMod k i)))

theorem testBit_code {S pos : ℕ} (hpos : pos < 2 ^ S) : (2 ^ 2 ^ S - 1).testBit pos = true := by
  rw [Nat.testBit_two_pow_sub_one]
  simp [hpos]

theorem bitValue_slicedMaxTerm {k S h α μ p pos : ℕ} (hpos : pos < 2 ^ S) (hα : α < 2 ^ 8)
    (hμ : μ < 2 ^ 8) (hp : p < 2 ^ 8) (R R' : ℕ → ℕ) (i j : ℕ) :
    bitValue (slicedMaxTerm k S h α μ p R R' i j) pos =
      maxTerm k (2 ^ S * h + pos) α μ p R R' i j := by
  rw [slicedMaxTerm, bitValue_maxPlanes (testBit_code hpos), bitValue_slicedLinear hα hμ hp,
    bitValue_slicedLinear hα hμ hp]
  simp only [bitIndicator_xor_code hpos, bitIndicator_slicedPair hpos]
  rfl

def planeSum : List (List ℕ) → List ℕ
  | [] => []
  | v :: vs => addPlanes 0 v (planeSum vs)

theorem bitValue_planeSum (pos : ℕ) :
    ∀ vs : List (List ℕ), bitValue (planeSum vs) pos = (vs.map fun v => bitValue v pos).sum
  | [] => rfl
  | v :: vs => by
    rw [planeSum, bitValue_addPlanes, bitValue_planeSum pos vs, bitIndicator_zero, List.map_cons,
      List.sum_cons]
    omega

def maxTermPlane (k S h α μ p : ℕ) (R R' : ℕ → ℕ) : ℕ :=
  comparisonPlane (2 ^ 2 ^ S - 1)
    (planeSum ((pairList k).map fun ij => slicedMaxTerm k S h α μ p R R' ij.1 ij.2))
    (addPlanes 0 (scalePlanes (binaryDigits 8 p)
        (planeSum ((List.range k).map fun i => [slicedPair S h i (succMod k i)])))
      (scalePlanes (binaryDigits 16 (2 * p * (pairList k).length)) [2 ^ 2 ^ S - 1]))

theorem testBit_maxTermPlane {k S h α μ p pos : ℕ} (hpos : pos < 2 ^ S) (hα : α < 2 ^ 8)
    (hμ : μ < 2 ^ 8) (hp : p < 2 ^ 8) (hP : 2 * p * (pairList k).length < 2 ^ 16)
    (R R' : ℕ → ℕ) (hc : (maxTermPlane k S h α μ p R R').testBit pos = true) :
    MaxTermTest k (2 ^ S * h + pos) α μ p R R' := by
  rw [maxTermPlane, testBit_comparisonPlane_of_testBit (testBit_code hpos)] at hc
  have hc' := of_decide_eq_true hc
  rw [bitValue_planeSum, bitValue_addPlanes, bitValue_scalePlanes_binaryDigits hp,
    bitValue_scalePlanes_binaryDigits hP, bitValue_planeSum, bitIndicator_zero, List.map_map,
    List.map_map] at hc'
  simp only [Function.comp_def, bitValue_slicedMaxTerm hpos hα hμ hp, bitValue,
    bitIndicator_slicedPair hpos] at hc'
  simp only [bitIndicator, testBit_code hpos] at hc'
  unfold MaxTermTest maxTermSum diagonalBits
  simpa using hc'

def ruleTable (k : ℕ) (lab : ℕ → Bool) : ℕ → ℕ := fun v => (rotationTable k lab).getD v 0

def chunkCheck (k S h α₀ α μ p : ℕ) (zs : List ℕ) (rs : List (ℕ × List ℕ)) : Bool :=
  zs.all (fun z => decide (z < 2 ^ k)) &&
    rs.all (fun r => checkCode k (2 ^ S * h + r.1) α₀ α μ p (r.2.map (· % 2 ^ k))) &&
    (((2 ^ 2 ^ S - 1) &&& (maxTermPlane k S h α₀ 0 p (ruleTable k (Nat.testBit 0))
        (ruleTable k fun i => !Nat.testBit 0 i) |||
      (zs.map fun z => maxTermPlane k S h α μ p (ruleTable k (Nat.testBit z))
        (ruleTable k fun i => !Nat.testBit z i)).foldr (· ||| ·) 0 |||
      (rs.map fun r => 2 ^ r.1).foldr (· ||| ·) 0)) == 2 ^ 2 ^ S - 1)

def ChunkCovered (k S h α₀ α μ p : ℕ) : Prop :=
  ∀ pos < 2 ^ S, ∃ zs : List ℕ, (∀ z ∈ zs, z < 2 ^ k) ∧
    RuleCover k (2 ^ S * h + pos) α₀ α μ p zs

theorem testBit_foldr_lor (pos : ℕ) :
    ∀ l : List ℕ, (l.foldr (· ||| ·) 0).testBit pos = true → ∃ x ∈ l, x.testBit pos = true
  | [], h => by simp at h
  | x :: l, h => by
    rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨x, List.mem_cons_self, h⟩
    · obtain ⟨y, hy, h'⟩ := testBit_foldr_lor pos l h
      exact ⟨y, List.mem_cons_of_mem _ hy, h'⟩

theorem chunkCovered_of_check {k S h α₀ α μ p : ℕ} {zs : List ℕ} {rs : List (ℕ × List ℕ)}
    (hcheck : chunkCheck k S h α₀ α μ p zs rs = true) (hα₀ : α₀ < 2 ^ 8) (hα : α < 2 ^ 8)
    (hμ : μ < 2 ^ 8) (hp : p < 2 ^ 8) (hP : 2 * p * (pairList k).length < 2 ^ 16) :
    ChunkCovered k S h α₀ α μ p := by
  intro pos hpos
  simp only [chunkCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hcheck
  obtain ⟨⟨hz, hr⟩, hc⟩ := hcheck
  have hbit := congrArg (fun n => n.testBit pos) hc
  simp only [Nat.testBit_and, testBit_code hpos, Bool.true_and, Nat.testBit_or,
    Bool.or_eq_true] at hbit
  rcases hbit with (hb | hb) | hb
  · exact ⟨zs, hz, ruleCover_of_maxTermTest
      (Or.inl (testBit_maxTermPlane hpos hα₀ (by norm_num) hp hP _ _ hb))⟩
  · obtain ⟨x, hx, hxb⟩ := testBit_foldr_lor pos _ hb
    obtain ⟨z, hzm, rfl⟩ := List.mem_map.mp hx
    exact ⟨zs, hz, ruleCover_of_maxTermTest
      (Or.inr ⟨z, hzm, testBit_maxTermPlane hpos hα hμ hp hP _ _ hxb⟩)⟩
  · obtain ⟨x, hx, hxb⟩ := testBit_foldr_lor pos _ hb
    obtain ⟨r, hrm, rfl⟩ := List.mem_map.mp hx
    simp only [Nat.testBit_two_pow, decide_eq_true_eq] at hxb
    refine ⟨r.2.map (· % 2 ^ k), fun z hz' => ?_, ?_⟩
    · obtain ⟨z', _, rfl⟩ := List.mem_map.mp hz'
      exact Nat.mod_lt _ (by positivity)
    · have hm := hr r hrm
      rw [hxb] at hm
      exact ruleCover_of_checkCode hm

def chunkRange (k S α₀ α μ p : ℕ) : ℕ → List (List ℕ × List (ℕ × List ℕ)) → Bool
  | _, [] => true
  | c, d :: ds => chunkCheck k S c α₀ α μ p d.1 d.2 && chunkRange k S α₀ α μ p (c + 1) ds

theorem chunkRange_sound {k S α₀ α μ p : ℕ} (hα₀ : α₀ < 2 ^ 8) (hα : α < 2 ^ 8)
    (hμ : μ < 2 ^ 8) (hp : p < 2 ^ 8) (hP : 2 * p * (pairList k).length < 2 ^ 16) :
    ∀ (ds : List (List ℕ × List (ℕ × List ℕ))) (c₀ : ℕ), chunkRange k S α₀ α μ p c₀ ds = true →
      ∀ c, c₀ ≤ c → c < c₀ + ds.length → ChunkCovered k S c α₀ α μ p
  | [], _, _, c, h1, h2 => by
    simp only [List.length_nil, Nat.add_zero] at h2
    omega
  | d :: ds, c₀, h, c, h1, h2 => by
    simp only [chunkRange, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact chunkCovered_of_check h.1 hα₀ hα hμ hp hP
    · refine chunkRange_sound hα₀ hα hμ hp hP ds (c₀ + 1) h.2 c hlt ?_
      simp only [List.length_cons] at h2
      omega

theorem forall_lt_add_of {P : ℕ → Prop} {n m : ℕ} (h : ∀ c < n, P c)
    (h' : ∀ c, n ≤ c → c < n + m → P c) : ∀ c < n + m, P c := fun c hc =>
  if hcn : c < n then h c hcn else h' c (by omega) hc

theorem forall_lt_of_eq {P : ℕ → Prop} {n m : ℕ} (h : ∀ c < n, P c) (e : n = m) :
    ∀ c < m, P c := e ▸ h

theorem forall_lt_zero (P : ℕ → Prop) : ∀ c < 0, P c := fun c hc => absurd hc (Nat.not_lt_zero c)

theorem forall_of_chunkRange {k S α₀ α μ p : ℕ} (hα₀ : α₀ < 2 ^ 8) (hα : α < 2 ^ 8)
    (hμ : μ < 2 ^ 8) (hp : p < 2 ^ 8) (hP : 2 * p * (pairList k).length < 2 ^ 16) {n : ℕ}
    (h : ∀ c < n, ChunkCovered k S c α₀ α μ p) (ds : List (List ℕ × List (ℕ × List ℕ)))
    (hds : chunkRange k S α₀ α μ p n ds = true) :
    ∀ c < n + ds.length, ChunkCovered k S c α₀ α μ p :=
  forall_lt_add_of h (chunkRange_sound hα₀ hα hμ hp hP ds n hds)

theorem forall_range_self (P : ℕ → Prop) (a : ℕ) : ∀ c, a ≤ c → c < a → P c :=
  fun _ h1 h2 => absurd (lt_of_le_of_lt h1 h2) (lt_irrefl a)

theorem forall_range_succ {P : ℕ → Prop} {a b : ℕ} (h : ∀ c, a ≤ c → c < b → P c) (h' : P b) :
    ∀ c, a ≤ c → c < b + 1 → P c := by
  intro c h1 h2
  by_cases hc : c < b
  · exact h c h1 hc
  · obtain rfl : c = b := by omega
    exact h'

theorem forall_range_append {P : ℕ → Prop} {a b d : ℕ} (h : ∀ c, a ≤ c → c < b → P c)
    (h' : ∀ c, b ≤ c → c < d → P c) : ∀ c, a ≤ c → c < d → P c := by
  intro c h1 h2
  by_cases hc : c < b
  · exact h c h1 hc
  · exact h' c (by omega) h2

theorem cover_of_chunks {k S α₀ α μ p : ℕ} (hS : S ≤ (pairList k).length)
    (h : ∀ c < 2 ^ ((pairList k).length - S), ChunkCovered k S c α₀ α μ p) :
    ∀ b < 2 ^ (pairList k).length, ∃ zs : List ℕ, (∀ z ∈ zs, z < 2 ^ k) ∧
      RuleCover k b α₀ α μ p zs := by
  intro b hb
  have hpow : 2 ^ (pairList k).length = 2 ^ S * 2 ^ ((pairList k).length - S) := by
    rw [← pow_add, Nat.add_sub_cancel' hS]
  have hS0 : 0 < 2 ^ S := by positivity
  have hq : b / 2 ^ S < 2 ^ ((pairList k).length - S) := by
    rw [Nat.div_lt_iff_lt_mul hS0, mul_comm, ← hpow]
    exact hb
  have := h (b / 2 ^ S) hq (b % 2 ^ S) (Nat.mod_lt _ hS0)
  rwa [Nat.div_add_mod] at this

variable {k : ℕ} [NeZero k]

theorem cycleCondition_of_chunks
    (hidx : ∀ i j, i < j → j < k → (pairList k)[pairIndex i j]? = some (i, j))
    (hrot : ∀ z < 2 ^ k, ∀ x : ZMod k,
      (runRotation (Equiv.addRight 1) (fun y => z.testBit y.val) x).val =
        (rotationTable k (Nat.testBit z)).getD x.val 0 ∧
      (runRotation (Equiv.addRight 1) (fun y => !z.testBit y.val) x).val =
        (rotationTable k (fun i => !Nat.testBit z i)).getD x.val 0)
    {S α₀ α μ p q : ℕ} (hq : 0 < q) (h₀ : (α₀ : ℤ) = 2 * q - p) (h₁ : (α : ℤ) = 3 * q - 2 * p)
    (h₂ : (μ : ℤ) = p - q) (hS : S ≤ (pairList k).length)
    (hcov : ∀ c < 2 ^ ((pairList k).length - S), ChunkCovered k S c α₀ α μ p)
    (A B : ZMod k → ZMod k → ℝ) (hA : IsAdjacencyMatrix A) (hB : IsAdjacencyMatrix B) :
    CycleCondition ((p : ℝ) / q) A B := by
  refine cycleCondition_of_forms hq ?_
  rw [← h₀, ← h₁, ← h₂]
  exact forms_of_check hidx hrot α₀ α μ p (cover_of_chunks hS hcov) A B hA hB

end B0144
