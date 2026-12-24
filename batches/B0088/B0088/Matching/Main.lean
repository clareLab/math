module

public import B0088.Statements.Main
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Star.BigOperators
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Lattice.Nat

@[expose] public section

namespace B0088

open Finset Matrix

def blockPairing (I x : ℕ) : ℕ :=
  if x / 4 < I then (if x % 2 = 0 then x + 1 else x - 1)
  else if x % 4 < 2 then x + 2 else x - 2

theorem blockPairing_spec (I x : ℕ) :
    (x / 4 < I ∧ (x % 2 = 0 → blockPairing I x = x + 1) ∧
      (x % 2 = 1 → blockPairing I x = x - 1)) ∨
    (I ≤ x / 4 ∧ (x % 4 < 2 → blockPairing I x = x + 2) ∧
      (2 ≤ x % 4 → blockPairing I x = x - 2)) := by
  unfold blockPairing
  split_ifs <;> omega

theorem blockPairing_involutive (I x : ℕ) : blockPairing I (blockPairing I x) = x := by
  have h1 := blockPairing_spec I x
  have h2 := blockPairing_spec I (blockPairing I x)
  omega

theorem blockPairing_ne (I x : ℕ) : blockPairing I x ≠ x := by
  have h := blockPairing_spec I x
  omega

theorem blockPairing_lt {m I x : ℕ} (hx : x < 4 * (m + 1)) : blockPairing I x < 4 * (m + 1) := by
  have h := blockPairing_spec I x
  omega

theorem blockPairing_comm (I J x : ℕ) :
    blockPairing I (blockPairing J x) = blockPairing J (blockPairing I x) := by
  have h1 := blockPairing_spec I x
  have h2 := blockPairing_spec J x
  have h3 := blockPairing_spec I (blockPairing J x)
  have h4 := blockPairing_spec J (blockPairing I x)
  omega

theorem blockPairing_middle {I J K : ℕ} (hIJ : I < J) (hJK : J < K) (x : ℕ) :
    blockPairing J x = blockPairing I x ∨ blockPairing J x = blockPairing K x := by
  have h1 := blockPairing_spec I x
  have h2 := blockPairing_spec J x
  have h3 := blockPairing_spec K x
  omega

def blockInvolution (m I : ℕ) : Equiv.Perm (Fin (4 * (m + 1))) :=
  Function.Involutive.toPerm (fun x => ⟨blockPairing I x, blockPairing_lt x.2⟩)
    fun x => Fin.ext (blockPairing_involutive I x)

theorem blockInvolution_involutive (m I : ℕ) (x : Fin (4 * (m + 1))) :
    blockInvolution m I (blockInvolution m I x) = x :=
  Fin.ext (blockPairing_involutive I x)

def matchingFamily (m : ℕ) (i : Fin m) : Matrix (Fin (4 * (m + 1))) (Fin (4 * (m + 1))) ℝ :=
  matchingLaplacian (blockInvolution m (i.val + 1))

section General

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem matchingLaplacian_mulVec (τ : Equiv.Perm X) (y : X → ℝ) (x : X) :
    (matchingLaplacian τ *ᵥ y) x = y x - y (τ x) := by
  rw [matchingLaplacian, sub_mulVec, one_mulVec]
  simp [mulVec, dotProduct]

theorem quadratic_matchingLaplacian (τ : Equiv.Perm X) (hτ : ∀ x, τ (τ x) = x) (y : X → ℝ) :
    y ⬝ᵥ (matchingLaplacian τ *ᵥ y) = 2⁻¹ * ∑ x, (y x - y (τ x)) ^ 2 := by
  have h1 : y ⬝ᵥ (matchingLaplacian τ *ᵥ y) = ∑ x, y x * (y x - y (τ x)) := by
    simp only [dotProduct, matchingLaplacian_mulVec]
  have h2 : ∑ x, y x * (y x - y (τ x)) = ∑ x, y (τ x) * (y (τ x) - y x) := by
    rw [← Equiv.sum_comp τ (fun x => y x * (y x - y (τ x)))]
    simp only [hτ]
  have h3 : ∑ x, (y x - y (τ x)) ^ 2 =
      ∑ x, y x * (y x - y (τ x)) + ∑ x, y (τ x) * (y (τ x) - y x) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [h1, h3, ← h2]
  ring

omit [Fintype X] in
theorem isHermitian_matchingLaplacian (τ : Equiv.Perm X) (hτ : ∀ x, τ (τ x) = x) :
    (matchingLaplacian τ).IsHermitian := by
  refine IsHermitian.ext fun x y => ?_
  have h : τ y = x ↔ τ x = y := ⟨fun h => by rw [← h, hτ], fun h => by rw [← h, hτ]⟩
  simp only [matchingLaplacian, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply,
    star_trivial, h, eq_comm (a := y)]

theorem posSemidef_matchingLaplacian (τ : Equiv.Perm X) (hτ : ∀ x, τ (τ x) = x) :
    (matchingLaplacian τ).PosSemidef :=
  PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_matchingLaplacian τ hτ) fun y => by
    rw [star_trivial, quadratic_matchingLaplacian τ hτ]
    positivity

theorem matchingLaplacian_mul_comm (τ σ : Equiv.Perm X) (h : ∀ x, τ (σ x) = σ (τ x)) :
    matchingLaplacian τ * matchingLaplacian σ = matchingLaplacian σ * matchingLaplacian τ := by
  have hm : ∀ α β : Equiv.Perm X,
      (of fun x y => if α x = y then (1 : ℝ) else 0) * (of fun x y => if β x = y then 1 else 0) =
        of fun x y => if β (α x) = y then 1 else 0 := fun α β => by
    ext x y
    rw [Matrix.mul_apply, Finset.sum_eq_single (α x)]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · intro hx
      exact absurd (mem_univ _) hx
  have hc : (of fun x y => if σ (τ x) = y then (1 : ℝ) else 0) =
      of fun x y => if τ (σ x) = y then 1 else 0 := by
    ext x y
    rw [of_apply, of_apply, h]
  simp only [matchingLaplacian, sub_mul, mul_sub, one_mul, mul_one, hm, hc]
  abel

omit [DecidableEq X] in
theorem quadratic_sum_smul {ι : Type*} (s : Finset ι) (c : ι → ℝ) (A : ι → Matrix X X ℝ)
    (y : X → ℝ) : y ⬝ᵥ ((∑ i ∈ s, c i • A i) *ᵥ y) = ∑ i ∈ s, c i * (y ⬝ᵥ (A i *ᵥ y)) := by
  simp only [sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul]

omit [DecidableEq X] in
theorem quadratic_sum {ι : Type*} (s : Finset ι) (A : ι → Matrix X X ℝ) (y : X → ℝ) :
    y ⬝ᵥ ((∑ i ∈ s, A i) *ᵥ y) = ∑ i ∈ s, y ⬝ᵥ (A i *ᵥ y) := by
  simp only [sum_mulVec, dotProduct_sum]

omit [DecidableEq X] in
theorem not_posSemidef_sub_smul {A B : Matrix X X ℝ} {α : ℝ} (hα : 0 < α) (y : X → ℝ)
    (hA : y ⬝ᵥ (A *ᵥ y) = 0) (hB : 0 < y ⬝ᵥ (B *ᵥ y)) : ¬(A - α • B).PosSemidef := by
  intro h
  have h1 := h.dotProduct_mulVec_nonneg y
  rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul,
    hA] at h1
  nlinarith

end General

variable {m : ℕ}

theorem quadratic_matchingFamily (i : Fin m) (y : Fin (4 * (m + 1)) → ℝ) :
    y ⬝ᵥ (matchingFamily m i *ᵥ y) =
      2⁻¹ * ∑ x, (y x - y (blockInvolution m (i.val + 1) x)) ^ 2 :=
  quadratic_matchingLaplacian _ (blockInvolution_involutive m _) y

theorem isHermitian_matchingFamily (i : Fin m) : (matchingFamily m i).IsHermitian :=
  isHermitian_matchingLaplacian _ (blockInvolution_involutive m _)

theorem posSemidef_matchingFamily (i : Fin m) : (matchingFamily m i).PosSemidef :=
  posSemidef_matchingLaplacian _ (blockInvolution_involutive m _)

noncomputable def blockSignHalf (b x : ℕ) : ℝ :=
  if x / 4 = b then (if x % 4 < 2 then 1 else -1) else 0

noncomputable def blockSignParity (b x : ℕ) : ℝ :=
  if x / 4 = b then (if x % 2 = 0 then 1 else -1) else 0

noncomputable def blockVectorHalf (m b : ℕ) : Fin (4 * (m + 1)) → ℝ :=
  fun x => blockSignHalf b x.val

noncomputable def blockVectorParity (m b : ℕ) : Fin (4 * (m + 1)) → ℝ :=
  fun x => blockSignParity b x.val

noncomputable def blockWeight (m b : ℕ) : ℝ :=
  ∑ x : Fin (4 * (m + 1)), if x.val / 4 = b then 4 else 0

theorem sq_sub_blockSignHalf (b I x : ℕ) :
    (blockSignHalf b x - blockSignHalf b (blockPairing I x)) ^ 2 =
      if b < I then 0 else (if x / 4 = b then 4 else 0) := by
  have h := blockPairing_spec I x
  generalize blockPairing I x = z at h ⊢
  unfold blockSignHalf
  split_ifs <;> first | omega | norm_num

theorem sq_sub_blockSignParity (b I x : ℕ) :
    (blockSignParity b x - blockSignParity b (blockPairing I x)) ^ 2 =
      if b < I then (if x / 4 = b then 4 else 0) else 0 := by
  have h := blockPairing_spec I x
  generalize blockPairing I x = z at h ⊢
  unfold blockSignParity
  split_ifs <;> first | omega | norm_num

theorem sq_sub_blockVectorHalf (b I : ℕ) (x : Fin (4 * (m + 1))) :
    (blockVectorHalf m b x - blockVectorHalf m b (blockInvolution m I x)) ^ 2 =
      if b < I then 0 else (if x.val / 4 = b then 4 else 0) :=
  sq_sub_blockSignHalf b I x.val

theorem sq_sub_blockVectorParity (b I : ℕ) (x : Fin (4 * (m + 1))) :
    (blockVectorParity m b x - blockVectorParity m b (blockInvolution m I x)) ^ 2 =
      if b < I then (if x.val / 4 = b then 4 else 0) else 0 :=
  sq_sub_blockSignParity b I x.val

theorem blockWeight_pos {b : ℕ} (hb : b ≤ m) : 0 < blockWeight m b := by
  have hx : 4 * b < 4 * (m + 1) := by omega
  have h4 : 4 * b / 4 = b := by omega
  refine lt_of_lt_of_le ?_ (single_le_sum
    (f := fun x : Fin (4 * (m + 1)) => if x.val / 4 = b then (4 : ℝ) else 0)
    (fun x _ => by split_ifs <;> norm_num) (mem_univ ⟨4 * b, hx⟩))
  simp [h4]

theorem quadratic_blockVectorHalf (i : Fin m) (b : ℕ) :
    blockVectorHalf m b ⬝ᵥ (matchingFamily m i *ᵥ blockVectorHalf m b) =
      if b < i.val + 1 then 0 else 2⁻¹ * blockWeight m b := by
  rw [quadratic_matchingFamily]
  simp only [sq_sub_blockVectorHalf]
  by_cases h : b < i.val + 1
  · simp [h]
  · simp only [h, ite_false, blockWeight]

theorem quadratic_blockVectorParity (i : Fin m) (b : ℕ) :
    blockVectorParity m b ⬝ᵥ (matchingFamily m i *ᵥ blockVectorParity m b) =
      if b < i.val + 1 then 2⁻¹ * blockWeight m b else 0 := by
  rw [quadratic_matchingFamily]
  simp only [sq_sub_blockVectorParity]
  by_cases h : b < i.val + 1
  · simp only [h, ite_true, blockWeight]
  · simp [h]

theorem sum_range_ite_lt (c : ℝ) (k n : ℕ) :
    ∑ j ∈ range n, (if k < j + 1 then 0 else c) = c * (min n k : ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    by_cases h : k < n + 1
    · rw [show min (n + 1) k = min n k by omega]
      simp [h]
    · rw [show min (n + 1) k = min n k + 1 by omega]
      simp only [h, ite_false, Nat.cast_add, Nat.cast_one]
      ring

theorem sum_ite_lt {k : ℕ} (hk : k ≤ m) (c : ℝ) :
    ∑ i : Fin m, (if k < i.val + 1 then 0 else c) = c * k := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if k < j + 1 then 0 else c) m,
    sum_range_ite_lt c k m, show min m k = k by omega]

theorem posSemidef_of_lt_of_lt {T : Finset (Fin m)} {i j k : Fin m} (hi : i ∈ T) (hk : k ∈ T)
    (hij : i < j) (hjk : j < k) {α : ℝ} (hα1 : α ≤ 1) :
    ((∑ l ∈ T.erase j, matchingFamily m l) - α • matchingFamily m j).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun y => ?_
  · refine IsHermitian.sub ?_ ((isHermitian_matchingFamily j).smul (star_trivial α))
    rw [isHermitian_iff_isSelfAdjoint]
    exact isSelfAdjoint_sum _ fun l _ =>
      isHermitian_iff_isSelfAdjoint.mp (isHermitian_matchingFamily l)
  · rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul,
      quadratic_sum]
    have hq0 : ∀ l, 0 ≤ y ⬝ᵥ (matchingFamily m l *ᵥ y) := fun l => by
      have := (posSemidef_matchingFamily l).dotProduct_mulVec_nonneg y
      rwa [star_trivial] at this
    have hij' : i.val < j.val := Fin.lt_def.mp hij
    have hjk' : j.val < k.val := Fin.lt_def.mp hjk
    have hsum : y ⬝ᵥ (matchingFamily m i *ᵥ y) + y ⬝ᵥ (matchingFamily m k *ᵥ y) ≤
        ∑ l ∈ T.erase j, y ⬝ᵥ (matchingFamily m l *ᵥ y) := by
      rw [← sum_pair (f := fun l => y ⬝ᵥ (matchingFamily m l *ᵥ y))
        (ne_of_lt (hij.trans hjk))]
      refine sum_le_sum_of_subset_of_nonneg ?_ fun l _ _ => hq0 l
      intro l hl
      simp only [mem_insert, mem_singleton] at hl
      rcases hl with rfl | rfl
      · exact mem_erase.mpr ⟨hij.ne, hi⟩
      · exact mem_erase.mpr ⟨hjk.ne', hk⟩
    have hmid : y ⬝ᵥ (matchingFamily m j *ᵥ y) ≤
        y ⬝ᵥ (matchingFamily m i *ᵥ y) + y ⬝ᵥ (matchingFamily m k *ᵥ y) := by
      simp only [quadratic_matchingFamily]
      rw [← mul_add, ← sum_add_distrib]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (by norm_num)
      rcases blockPairing_middle (show i.val + 1 < j.val + 1 by omega)
        (show j.val + 1 < k.val + 1 by omega) x.val with h | h
      · have e : blockInvolution m (j.val + 1) x = blockInvolution m (i.val + 1) x := Fin.ext h
        rw [e]
        nlinarith [sq_nonneg (y x - y (blockInvolution m (k.val + 1) x))]
      · have e : blockInvolution m (j.val + 1) x = blockInvolution m (k.val + 1) x := Fin.ext h
        rw [e]
        nlinarith [sq_nonneg (y x - y (blockInvolution m (i.val + 1) x))]
    have := hq0 j
    nlinarith

theorem connectivityThresholdConstant_mem_Ioc : connectivityThresholdConstant ∈ Set.Ioc 0 1 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 7 / 3 by norm_num)
  have hs0 := Real.sqrt_nonneg (7 / 3 : ℝ)
  unfold connectivityThresholdConstant
  rw [Set.mem_Ioc]
  constructor <;> nlinarith

theorem connectivityParameter_matchingFamily (hm : 2 ≤ m) :
    connectivityParameter connectivityThresholdConstant (matchingFamily m) = 3 := by
  obtain ⟨hα0, hα1⟩ := connectivityThresholdConstant_mem_Ioc
  have h3 : 3 ∈ {k : ℕ | ∀ T : Finset (Fin m), k ≤ T.card → ∃ i ∈ T,
      ((∑ j ∈ T.erase i, matchingFamily m j) -
        connectivityThresholdConstant • matchingFamily m i).PosSemidef} := by
    intro T hT
    have hTne : T.Nonempty := card_pos.mp (by omega)
    have hik : T.min' hTne < T.max' hTne := min'_lt_max'_of_card T (by omega)
    have hk' : T.max' hTne ∈ T.erase (T.min' hTne) := mem_erase.mpr ⟨hik.ne', max'_mem T hTne⟩
    have hc : ((T.erase (T.min' hTne)).erase (T.max' hTne)).card = T.card - 2 := by
      rw [card_erase_of_mem hk', card_erase_of_mem (min'_mem T hTne)]
      omega
    obtain ⟨j, hj⟩ : ((T.erase (T.min' hTne)).erase (T.max' hTne)).Nonempty :=
      card_pos.mp (by omega)
    simp only [mem_erase] at hj
    have hij : T.min' hTne < j := lt_of_le_of_ne (min'_le T j hj.2.2) (Ne.symm hj.2.1)
    have hjk : j < T.max' hTne := lt_of_le_of_ne (le_max' T j hj.2.2) hj.1
    exact ⟨j, hj.2.2, posSemidef_of_lt_of_lt (min'_mem T hTne) (max'_mem T hTne) hij hjk
      hα1⟩
  unfold connectivityParameter
  refine le_antisymm (Nat.sInf_le h3) (le_csInf ⟨3, h3⟩ fun k hk => ?_)
  rcases Nat.lt_or_ge k 3 with hlt | hge
  · exfalso
    set a : Fin m := ⟨0, by omega⟩
    set b : Fin m := ⟨1, by omega⟩
    have hab : a ≠ b := fun h => absurd (congrArg Fin.val h) (by simp [a, b])
    obtain ⟨i, hi, hpsd⟩ := hk {a, b} (by rw [card_pair_eq_two_iff.mpr hab]; omega)
    have hb1 : 1 ≤ m := by omega
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with hi | hi <;> rw [hi] at hpsd
    · rw [erase_insert (notMem_singleton.mpr hab), sum_singleton] at hpsd
      refine not_posSemidef_sub_smul hα0 (blockVectorHalf m 1) ?_ ?_ hpsd
      · rw [quadratic_blockVectorHalf]
        simp [b]
      · rw [quadratic_blockVectorHalf]
        simp only [a, show ¬(1 < 0 + 1) by omega, ite_false]
        have := blockWeight_pos (m := m) hb1
        linarith
    · rw [pair_comm, erase_insert (notMem_singleton.mpr hab.symm), sum_singleton] at hpsd
      refine not_posSemidef_sub_smul hα0 (blockVectorParity m 1) ?_ ?_ hpsd
      · rw [quadratic_blockVectorParity]
        simp [a]
      · rw [quadratic_blockVectorParity]
        simp only [b, show 1 < 1 + 1 by omega, ite_true]
        have := blockWeight_pos (m := m) hb1
        linarith
  · exact hge

theorem card_support_ge (hm : 2 ≤ m) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (μ : Fin m → ℝ)
    (hlow : ((∑ i, μ i • matchingFamily m i) - (1 - ε) • (∑ i, matchingFamily m i)).PosSemidef)
    (hup : ((1 + ε) • (∑ i, matchingFamily m i) - ∑ i, μ i • matchingFamily m i).PosSemidef) :
    Real.log m / Real.log (2 / (1 - ε)) ≤ ((univ.filter fun i => μ i ≠ 0).card : ℝ) := by
  set S : ℕ → Finset (Fin m) := fun b => univ.filter fun i => μ i ≠ 0 ∧ i.val + 1 ≤ b with hS
  have hsumμ : ∀ (b : ℕ) (c : ℝ),
      ∑ i, μ i * (if b < i.val + 1 then 0 else c) = c * ∑ i ∈ S b, μ i := by
    intro b c
    rw [hS, sum_filter, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases h1 : b < i.val + 1
    · simp [h1, show ¬(i.val + 1 ≤ b) by omega]
    · by_cases h2 : μ i = 0
      · simp [h2]
      · simp only [h1, h2, ite_false, show i.val + 1 ≤ b by omega, ne_eq, not_false_eq_true,
          and_self, ite_true]
        ring
  have hF : ∀ b : ℕ, 1 ≤ b → b ≤ m →
      (1 - ε) * b ≤ ∑ i ∈ S b, μ i ∧ ∑ i ∈ S b, μ i ≤ (1 + ε) * b := by
    intro b hb1 hbm
    have hw := blockWeight_pos (m := m) hbm
    have h1 := hlow.dotProduct_mulVec_nonneg (blockVectorHalf m b)
    have h2 := hup.dotProduct_mulVec_nonneg (blockVectorHalf m b)
    rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul,
      quadratic_sum_smul, quadratic_sum] at h1 h2
    simp only [quadratic_blockVectorHalf] at h1 h2
    rw [hsumμ, sum_ite_lt hbm] at h1 h2
    constructor
    · nlinarith
    · nlinarith
  have hε1' : 0 < 1 - ε := by linarith
  set l : ℝ := 2 / (1 - ε) with hl
  have hlm : (1 - ε) * l = 2 := by rw [hl]; field_simp
  have hl1 : 1 ≤ l := by nlinarith
  have hl1' : 1 < l := by nlinarith
  have hne : ∀ b : ℕ, 1 ≤ b → b ≤ m → (S b).Nonempty := by
    intro b hb1 hbm
    rw [nonempty_iff_ne_empty]
    intro h
    have := (hF b hb1 hbm).1
    rw [h, sum_empty] at this
    have : (0 : ℝ) < (1 - ε) * b := mul_pos hε1' (by exact_mod_cast hb1)
    linarith
  have claim : ∀ b : ℕ, 1 ≤ b → b ≤ m → (b : ℝ) ≤ l ^ (S b).card := by
    intro b
    induction b using Nat.strong_induction_on with
    | _ b ih =>
    intro hb1 hbm
    have hFl := (hF b hb1 hbm).1
    set i₀ := (S b).max' (hne b hb1 hbm)
    have hi₀S : i₀ ∈ S b := max'_mem _ _
    have hi₀' := (mem_filter.mp hi₀S).2
    have hSb : S b = S (i₀.val + 1) := by
      ext i
      simp only [hS, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        have : i ≤ i₀ := le_max' _ i (mem_filter.mpr ⟨mem_univ _, h1, h2⟩)
        exact ⟨h1, by rw [Fin.le_def] at this; omega⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by omega⟩
    have hFu := (hF (i₀.val + 1) (by omega) (by omega)).2
    rw [← hSb] at hFu
    push_cast at hFu
    have hc1 : 1 ≤ (S b).card := card_pos.mpr (hne b hb1 hbm)
    rcases Nat.eq_zero_or_pos i₀.val with h0 | h0
    · rw [h0] at hFu
      have hll : l ≤ l ^ (S b).card := le_self_pow₀ hl1 (by omega)
      have h2 : (1 - ε) * b < (1 - ε) * l := by
        rw [hlm]
        push_cast at hFu
        linarith
      have := lt_of_mul_lt_mul_left h2 hε1'.le
      linarith
    · have ih' := ih i₀.val (by omega) h0 (by omega)
      have hS' : S (i₀.val + 1) = insert i₀ (S i₀.val) := by
        ext i
        simp only [hS, mem_filter, mem_univ, true_and, mem_insert]
        constructor
        · rintro ⟨h1, h2⟩
          by_cases h : i = i₀
          · exact Or.inl h
          · refine Or.inr ⟨h1, ?_⟩
            have : i.val ≠ i₀.val := fun e => h (Fin.ext e)
            omega
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨hi₀'.1, le_rfl⟩
          · exact ⟨h1, by omega⟩
      have hnot : i₀ ∉ S i₀.val := by
        simp [hS]
      have hcard : (S b).card = (S i₀.val).card + 1 := by
        rw [hSb, hS', card_insert_of_notMem hnot]
      have hc' : 1 ≤ (S i₀.val).card := card_pos.mpr (hne _ h0 (by omega))
      have hLl : l ≤ l ^ (S i₀.val).card := le_self_pow₀ hl1 (by omega)
      rw [hcard, pow_succ]
      have e1 : 2 ≤ (1 - ε) * l ^ (S i₀.val).card := by
        have := mul_le_mul_of_nonneg_left hLl hε1'.le
        linarith
      have e2 : (1 - ε) * (l ^ (S i₀.val).card * l) = 2 * l ^ (S i₀.val).card := by
        rw [mul_comm (l ^ _) l, ← mul_assoc, hlm]
      have e3 := mul_le_mul_of_nonneg_left ih' (by linarith : (0 : ℝ) ≤ 1 + ε)
      have h1 : (1 - ε) * b ≤ (1 - ε) * (l ^ (S i₀.val).card * l) := by
        rw [e2]
        nlinarith
      exact le_of_mul_le_mul_left h1 hε1'
  have hmain := claim m (by omega) le_rfl
  have hsub : S m ⊆ univ.filter fun i => μ i ≠ 0 := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.1⟩
  have hpow : l ^ (S m).card ≤ l ^ (univ.filter fun i => μ i ≠ 0).card :=
    pow_le_pow_right₀ hl1 (card_le_card hsub)
  have hlog : 0 < Real.log l := Real.log_pos hl1'
  rw [div_le_iff₀ hlog]
  calc Real.log m ≤ Real.log (l ^ (univ.filter fun i => μ i ≠ 0).card) :=
        Real.log_le_log (by exact_mod_cast (show 0 < m by omega)) (hmain.trans hpow)
    _ = _ := Real.log_pow _ _

theorem connectivity_threshold_fails : Statements.ConnectivityThresholdFails := by
  intro m hm
  refine ⟨matchingFamily m, fun i => ⟨blockInvolution m (i.val + 1),
    blockInvolution_involutive m _, fun x h => blockPairing_ne _ _ (congrArg Fin.val h), rfl⟩,
    fun i j => matchingLaplacian_mul_comm _ _ fun x => Fin.ext (blockPairing_comm _ _ x.val),
    connectivityParameter_matchingFamily hm,
    fun ε hε0 hε1 μ _ hlow hup => card_support_ge hm hε0 hε1 μ hlow hup⟩

end B0088
