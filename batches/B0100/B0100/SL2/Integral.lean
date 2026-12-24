module

public import B0100.SL2.BinaryIcosahedral
public import B0100.PermutationModule
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0100

open Matrix

section DoubleCosets

variable {G : Type} [Group G]

open Classical in
noncomputable def doubleCosetIndicator (A B : Subgroup G) (d g : G) : ℤ :=
  if ∃ a ∈ A, ∃ b ∈ B, g = a * d * b then 1 else 0

theorem doubleCosetIndicator_biInvariant [Fintype G] (A B : Subgroup G) (d : G) :
    BiInvariant A B (doubleCosetIndicator A B d) := by
  intro a ha b hb g
  unfold doubleCosetIndicator
  congr 1
  apply propext
  constructor
  · rintro ⟨a', ha', b', hb', he⟩
    refine ⟨a⁻¹ * a', A.mul_mem (A.inv_mem ha) ha', b' * b⁻¹, B.mul_mem hb' (B.inv_mem hb), ?_⟩
    have : g = a⁻¹ * (a * g * b) * b⁻¹ := by group
    rw [this, he]
    group
  · rintro ⟨a', ha', b', hb', he⟩
    refine ⟨a * a', A.mul_mem ha ha', b' * b, B.mul_mem hb' hb, ?_⟩
    rw [he]
    group

theorem doubleCoset_inv_mul_iff (A B : Subgroup G) (d g v : G) :
    (∃ a ∈ A, ∃ b ∈ B, g⁻¹ * v = a * d * b) ↔
      ∃ h ∈ B, (g : G ⧸ A) = ((v * h * d⁻¹ : G) : G ⧸ A) := by
  constructor
  · rintro ⟨a, ha, b, hb, he⟩
    refine ⟨b⁻¹, B.inv_mem hb, ?_⟩
    rw [QuotientGroup.eq]
    have : v = g * (a * d * b) := by rw [← he]; group
    rw [this]
    simpa [mul_assoc] using ha
  · rintro ⟨h, hh, he⟩
    rw [QuotientGroup.eq] at he
    refine ⟨g⁻¹ * (v * h * d⁻¹), he, h⁻¹, B.inv_mem hh, ?_⟩
    group

theorem coe_mul_left_eq_iff (A : Subgroup G) (v x x' : G) :
    ((v * x : G) : G ⧸ A) = ((v * x' : G) : G ⧸ A) ↔ (x : G ⧸ A) = (x' : G ⧸ A) := by
  rw [QuotientGroup.eq, QuotientGroup.eq]
  simp [mul_assoc]

open Classical in
theorem indicator_exists_eq_sum (A : Subgroup G) (N : ℕ) (a w : ℕ → G) (T : Finset ℕ)
    (hcover : ∀ i < N, ∃ t ∈ T, (a i : G ⧸ A) = (w t : G ⧸ A))
    (hmem : ∀ t ∈ T, ∃ i < N, (w t : G ⧸ A) = (a i : G ⧸ A))
    (hdist : ∀ t ∈ T, ∀ t' ∈ T, (w t : G ⧸ A) = (w t' : G ⧸ A) → t = t') (y : G ⧸ A)
    {inst : Decidable (∃ i < N, y = (a i : G ⧸ A))} :
    (@ite ℤ (∃ i < N, y = (a i : G ⧸ A)) inst 1 0) =
      ∑ t ∈ T, if y = (w t : G ⧸ A) then 1 else 0 := by
  by_cases hy : ∃ t ∈ T, y = (w t : G ⧸ A)
  · obtain ⟨t₀, ht₀, rfl⟩ := hy
    obtain ⟨i, hi, he⟩ := hmem t₀ ht₀
    rw [ite_eq_left ⟨i, hi, he⟩, Finset.sum_eq_single t₀]
    · simp
    · intro t ht hne
      rw [ite_eq_right]
      intro h
      exact hne (hdist t ht t₀ ht₀ h.symm)
    · intro h
      exact absurd ht₀ h
  · push Not at hy
    rw [Finset.sum_eq_zero fun t ht => ite_eq_right (hy t ht), ite_eq_right]
    rintro ⟨i, hi, rfl⟩
    obtain ⟨t, ht, he⟩ := hcover i hi
    exact hy t ht he

end DoubleCosets

section Coefficients

theorem ite_one_zero_congr {P Q : Prop} {hP : Decidable P} [Decidable Q] (h : P ↔ Q) :
    (@ite ℤ P hP 1 0) = if Q then 1 else 0 := by
  by_cases hq : Q
  · rw [ite_eq_left (h.mpr hq), ite_eq_left hq]
  · rw [ite_eq_right (fun hp => hq (h.mp hp)), ite_eq_right hq]

open Classical in
theorem sum_mul_eq_apply_zero (φ : ℕ → ℤ) (σ : ℕ → ℕ → ℕ) (c : ℕ → ℕ → ℤ) (M : ℕ)
    (hσ : ∀ t < 11, ∀ s < 41, σ t s < M)
    (hcoef : ∀ b < M, (∑ t ∈ Finset.range 11, ∑ s ∈ Finset.range 41,
      if σ t s = b then c t s else 0) = if b = 0 then 1 else 0) :
    ∑ t ∈ Finset.range 11, ∑ s ∈ Finset.range 41, c t s * φ (σ t s) = φ 0 := by
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) (hσ 0 (by norm_num) 0 (by norm_num))
  have step : ∀ t ∈ Finset.range 11, ∀ s ∈ Finset.range 41, c t s * φ (σ t s) =
      ∑ b ∈ Finset.range M, (if σ t s = b then c t s else 0) * φ b := by
    intro t ht s hs
    rw [Finset.sum_eq_single (σ t s)]
    · simp
    · intro b _ hb
      rw [ite_eq_right (Ne.symm hb), zero_mul]
    · intro h
      exact absurd (Finset.mem_range.mpr (hσ t (Finset.mem_range.mp ht) s
        (Finset.mem_range.mp hs))) h
  calc ∑ t ∈ Finset.range 11, ∑ s ∈ Finset.range 41, c t s * φ (σ t s)
      = ∑ t ∈ Finset.range 11, ∑ s ∈ Finset.range 41, ∑ b ∈ Finset.range M,
          (if σ t s = b then c t s else 0) * φ b :=
        Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun s hs => step t ht s hs
    _ = ∑ t ∈ Finset.range 11, ∑ b ∈ Finset.range M, ∑ s ∈ Finset.range 41,
          (if σ t s = b then c t s else 0) * φ b :=
        Finset.sum_congr rfl fun t _ => Finset.sum_comm
    _ = ∑ b ∈ Finset.range M, ∑ t ∈ Finset.range 11, ∑ s ∈ Finset.range 41,
          (if σ t s = b then c t s else 0) * φ b := Finset.sum_comm
    _ = ∑ b ∈ Finset.range M, (if b = 0 then 1 else 0) * φ b := by
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [← hcoef b (Finset.mem_range.mp hb), Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_mul]
    _ = φ 0 := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro b _ hb
          rw [ite_eq_right hb, zero_mul]
        · intro h
          exact absurd (Finset.mem_range.mpr hM) h

theorem cond_beq_eq_ite (x b : ℕ) (A B : ℤ) :
    cond (Nat.beq x b) A B = if x = b then A else B := by
  cases h : Nat.beq x b
  · rw [ite_eq_right (Nat.ne_of_beq_eq_false h)]
    rfl
  · rw [ite_eq_left (Nat.eq_of_beq_eq_true h)]
    rfl

end Coefficients

section BinaryIcosahedralPair

local notation "SL₂" => SpecialLinearGroup (Fin 2) (ZMod 29)

noncomputable def doubleCosetElement (l : ℕ) : SL₂ := ofCode (doubleCosetRep l)

theorem representativesValid_spec :
    (∀ l < 4, codeValid (doubleCosetRep l) = true) ∧
      (∀ b < leftClassCount, codeValid (leftClassRep b) = true) ∧
      (∀ b < rightClassCount, codeValid (rightClassRep b) = true) := by
  have h := representativesValid_eq
  simp only [representativesValid, Bool.and_eq_true, allBelow_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem encode_doubleCosetElement {l : ℕ} (hl : l < 4) :
    encode (doubleCosetElement l) = doubleCosetRep l :=
  encode_ofCode (representativesValid_spec.1 l hl)

theorem rightRep_lt {t : ℕ} (ht : t < 11) : entry rightCosetReps 7 t < 120 := by
  have h := (allBelow_eq_true _ _).mp rightDistinct_eq t ht
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  exact h.1

theorem leftRep_lt {s : ℕ} (hs : s < 41) : entry leftCosetReps 7 s < 120 := by
  have h := (allBelow_eq_true _ _).mp leftDistinct_eq s hs
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  exact h.1

theorem rightBlock_lt (t : ℕ) : 3 * rightBlock t < 4 := by
  unfold rightBlock
  cases Nat.blt t 6 <;> decide

theorem leftBlock_lt (s : ℕ) : leftBlock s < 4 := by
  unfold leftBlock
  cases Nat.blt s 6 <;> cases Nat.blt s 26 <;> cases Nat.blt s 36 <;> decide

noncomputable def rightElement (t : ℕ) : SL₂ :=
  elementOf (entry rightCosetReps 7 t) * (doubleCosetElement (3 * rightBlock t))⁻¹

noncomputable def leftElement (s : ℕ) : SL₂ :=
  diagAut (elementOf (entry leftCosetReps 7 s)) * doubleCosetElement (leftBlock s)

theorem encode_rightElement {t : ℕ} (ht : t < 11) : encode (rightElement t) = rightRep t := by
  rw [rightElement, encode_mul, encode_inv, encode_elementOf (rightRep_lt ht),
    encode_doubleCosetElement (rightBlock_lt t), rightRep]

theorem encode_leftElement {s : ℕ} (hs : s < 41) : encode (leftElement s) = leftRep s := by
  rw [leftElement, encode_mul, encode_diagAut, encode_elementOf (leftRep_lt hs),
    encode_doubleCosetElement (leftBlock_lt s), leftRep]

theorem rightBlock_of_lt {t : ℕ} (ht : t < 6) : rightBlock t = 0 := by
  simp [rightBlock, ht]

theorem rightBlock_of_ge {t : ℕ} (ht : 6 ≤ t) : rightBlock t = 1 := by
  simp [rightBlock, Nat.not_lt.mpr ht]

theorem leftBlock_eq {s : ℕ} :
    leftBlock s = if s < 6 then 0 else if s < 26 then 1 else if s < 36 then 2 else 3 := by
  unfold leftBlock
  by_cases h1 : s < 6
  · simp [h1]
  · by_cases h2 : s < 26
    · simp [h1, h2]
    · by_cases h3 : s < 36
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]

theorem mem_binaryIcosahedral₂_iff' (g : SL₂) :
    g ∈ binaryIcosahedral₂ ↔ ∃ i < 120, diagAut (elementOf i) = g := by
  constructor
  · intro hg
    rw [binaryIcosahedral₂_eq, Subgroup.mem_map_equiv] at hg
    obtain ⟨i, hi, he⟩ := exists_elementOf hg
    exact ⟨i, hi, by rw [he]; simp⟩
  · rintro ⟨i, hi, rfl⟩
    rw [binaryIcosahedral₂_eq]
    exact ⟨elementOf i, elementOf_mem hi, rfl⟩

open Classical in
theorem rightIndicator_eq (b : ℕ) (hb : b < 2) (v g : SL₂) :
    doubleCosetIndicator binaryIcosahedral₂ binaryIcosahedral₁ (doubleCosetElement (3 * b))
        (g⁻¹ * v) = ∑ t ∈ Finset.Ico (rightStart b) (rightStart (b + 1)),
      if (g : SL₂ ⧸ binaryIcosahedral₂) = ((v * rightElement t : SL₂) : SL₂ ⧸ binaryIcosahedral₂)
      then 1 else 0 := by
  classical
  have hcov := (allBelow_eq_true _ _).mp rightCoverCorrect_eq b hb
  have hstart : ∀ t ∈ Finset.Ico (rightStart b) (rightStart (b + 1)),
      t < 11 ∧ rightBlock t = b := by
    intro t ht
    rw [Finset.mem_Ico] at ht
    interval_cases b
    · change 0 ≤ t ∧ t < 6 at ht
      exact ⟨by omega, rightBlock_of_lt (by omega)⟩
    · change 6 ≤ t ∧ t < 11 at ht
      exact ⟨by omega, rightBlock_of_ge (by omega)⟩
  unfold doubleCosetIndicator
  have e1 : (∃ a ∈ binaryIcosahedral₂, ∃ c ∈ binaryIcosahedral₁,
      g⁻¹ * v = a * doubleCosetElement (3 * b) * c) ↔
      ∃ i < 120, (g : SL₂ ⧸ binaryIcosahedral₂) =
        ((v * (elementOf i * (doubleCosetElement (3 * b))⁻¹) : SL₂) :
          SL₂ ⧸ binaryIcosahedral₂) := by
    rw [doubleCoset_inv_mul_iff]
    constructor
    · rintro ⟨h, hh, he⟩
      obtain ⟨i, hi, rfl⟩ := exists_elementOf hh
      exact ⟨i, hi, by rw [he, mul_assoc]⟩
    · rintro ⟨i, hi, he⟩
      exact ⟨elementOf i, elementOf_mem hi, by rw [he, mul_assoc]⟩
  rw [ite_one_zero_congr e1]
  apply indicator_exists_eq_sum
  · intro i hi
    have := (allBelow_eq_true _ _).mp hcov i hi
    simp only [Bool.and_eq_true, Nat.blt_eq] at this
    obtain ⟨hlt, hmem⟩ := this
    refine ⟨rightStart b + entry rightCosetCover 3 (120 * b + i), ?_, ?_⟩
    · rw [Finset.mem_Ico]
      omega
    · rw [coe_mul_left_eq_iff, eq_comm, QuotientGroup.eq, mem_binaryIcosahedral₂_iff,
        encode_mul, encode_inv, encode_mul, encode_inv, encode_elementOf hi,
        encode_doubleCosetElement (by omega)]
      have ht := (hstart (rightStart b + entry rightCosetCover 3 (120 * b + i))
        (by rw [Finset.mem_Ico]; omega)).1
      rw [encode_rightElement ht]
      exact hmem
  · intro t ht
    obtain ⟨ht11, hbt⟩ := hstart t ht
    refine ⟨entry rightCosetReps 7 t, rightRep_lt ht11, ?_⟩
    rw [rightElement, hbt]
  · intro t ht t' ht' he
    obtain ⟨ht11, -⟩ := hstart t ht
    obtain ⟨ht11', -⟩ := hstart t' ht'
    rw [coe_mul_left_eq_iff, QuotientGroup.eq, mem_binaryIcosahedral₂_iff, encode_mul, encode_inv,
      encode_rightElement ht11, encode_rightElement ht11'] at he
    have := (allBelow_eq_true _ _).mp ((Bool.and_eq_true _ _).mp
      ((allBelow_eq_true _ _).mp rightDistinct_eq t ht11)).2 t' ht11'
    simp only [Bool.or_eq_true, Nat.beq_eq, he, Bool.not_true, Bool.false_eq_true,
      or_false] at this
    exact this

open Classical in
theorem leftIndicator_eq (b : ℕ) (hb : b < 4) (u g : SL₂) :
    doubleCosetIndicator binaryIcosahedral₁ binaryIcosahedral₂ (doubleCosetElement b)⁻¹
        (g⁻¹ * u) = ∑ s ∈ Finset.Ico (leftStart b) (leftStart (b + 1)),
      if (g : SL₂ ⧸ binaryIcosahedral₁) = ((u * leftElement s : SL₂) : SL₂ ⧸ binaryIcosahedral₁)
      then 1 else 0 := by
  classical
  have hcov := (allBelow_eq_true _ _).mp leftCoverCorrect_eq b hb
  have hstart : ∀ s ∈ Finset.Ico (leftStart b) (leftStart (b + 1)),
      s < 41 ∧ leftBlock s = b := by
    intro s hs
    rw [Finset.mem_Ico] at hs
    rw [leftBlock_eq]
    interval_cases b
    · change 0 ≤ s ∧ s < 6 at hs
      refine ⟨by omega, ?_⟩
      split_ifs <;> omega
    · change 6 ≤ s ∧ s < 26 at hs
      refine ⟨by omega, ?_⟩
      split_ifs <;> omega
    · change 26 ≤ s ∧ s < 36 at hs
      refine ⟨by omega, ?_⟩
      split_ifs <;> omega
    · change 36 ≤ s ∧ s < 41 at hs
      refine ⟨by omega, ?_⟩
      split_ifs <;> omega
  unfold doubleCosetIndicator
  have e1 : (∃ a ∈ binaryIcosahedral₁, ∃ c ∈ binaryIcosahedral₂,
      g⁻¹ * u = a * (doubleCosetElement b)⁻¹ * c) ↔
      ∃ i < 120, (g : SL₂ ⧸ binaryIcosahedral₁) =
        ((u * (diagAut (elementOf i) * doubleCosetElement b) : SL₂) :
          SL₂ ⧸ binaryIcosahedral₁) := by
    rw [doubleCoset_inv_mul_iff]
    constructor
    · rintro ⟨h, hh, he⟩
      obtain ⟨i, hi, rfl⟩ := (mem_binaryIcosahedral₂_iff' h).mp hh
      exact ⟨i, hi, by rw [he, inv_inv, mul_assoc]⟩
    · rintro ⟨i, hi, he⟩
      exact ⟨diagAut (elementOf i), (mem_binaryIcosahedral₂_iff' _).mpr ⟨i, hi, rfl⟩,
        by rw [he, inv_inv, mul_assoc]⟩
  rw [ite_one_zero_congr e1]
  apply indicator_exists_eq_sum
  · intro i hi
    have := (allBelow_eq_true _ _).mp hcov i hi
    simp only [Bool.and_eq_true, Nat.blt_eq] at this
    obtain ⟨hlt, hmem⟩ := this
    refine ⟨leftStart b + entry leftCosetCover 5 (120 * b + i), ?_, ?_⟩
    · rw [Finset.mem_Ico]
      omega
    · have hs := (hstart (leftStart b + entry leftCosetCover 5 (120 * b + i))
        (by rw [Finset.mem_Ico]; omega)).1
      rw [coe_mul_left_eq_iff, eq_comm, QuotientGroup.eq, mem_binaryIcosahedral₁_iff,
        encode_mul, encode_inv, encode_mul, encode_diagAut, encode_elementOf hi,
        encode_doubleCosetElement hb, encode_leftElement hs]
      exact hmem
  · intro s hs
    obtain ⟨hs41, hbs⟩ := hstart s hs
    refine ⟨entry leftCosetReps 7 s, leftRep_lt hs41, ?_⟩
    rw [leftElement, hbs]
  · intro s hs s' hs' he
    obtain ⟨hs41, -⟩ := hstart s hs
    obtain ⟨hs41', -⟩ := hstart s' hs'
    rw [coe_mul_left_eq_iff, QuotientGroup.eq, mem_binaryIcosahedral₁_iff, encode_mul,
      encode_inv, encode_leftElement hs41, encode_leftElement hs41'] at he
    have := (allBelow_eq_true _ _).mp ((Bool.and_eq_true _ _).mp
      ((allBelow_eq_true _ _).mp leftDistinct_eq s hs41)).2 s' hs41'
    simp only [Bool.or_eq_true, Nat.beq_eq, he, Bool.not_true, Bool.false_eq_true,
      or_false] at this
    exact this

noncomputable def rightFunction (g : SL₂) : ℤ :=
  doubleCosetIndicator binaryIcosahedral₂ binaryIcosahedral₁ (doubleCosetElement 0) g -
    doubleCosetIndicator binaryIcosahedral₂ binaryIcosahedral₁ (doubleCosetElement 3) g

noncomputable def leftFunction (g : SL₂) : ℤ :=
  doubleCosetIndicator binaryIcosahedral₁ binaryIcosahedral₂ (doubleCosetElement 0)⁻¹ g -
    doubleCosetIndicator binaryIcosahedral₁ binaryIcosahedral₂ (doubleCosetElement 1)⁻¹ g +
    doubleCosetIndicator binaryIcosahedral₁ binaryIcosahedral₂ (doubleCosetElement 2)⁻¹ g +
    doubleCosetIndicator binaryIcosahedral₁ binaryIcosahedral₂ (doubleCosetElement 3)⁻¹ g

theorem rightFunction_biInvariant :
    BiInvariant binaryIcosahedral₂ binaryIcosahedral₁ rightFunction := by
  intro a ha c hc g
  simp only [rightFunction, doubleCosetIndicator_biInvariant _ _ _ a ha c hc g]

theorem leftFunction_biInvariant :
    BiInvariant binaryIcosahedral₁ binaryIcosahedral₂ leftFunction := by
  intro a ha c hc g
  simp only [leftFunction, doubleCosetIndicator_biInvariant _ _ _ a ha c hc g]

open Classical in
theorem rightFunction_eq (v g : SL₂) : rightFunction (g⁻¹ * v) =
    ∑ t ∈ Finset.range 11, rightSign t *
      if (g : SL₂ ⧸ binaryIcosahedral₂) = ((v * rightElement t : SL₂) : SL₂ ⧸ binaryIcosahedral₂)
      then 1 else 0 := by
  have h0 := rightIndicator_eq 0 (by norm_num) v g
  have h1 := rightIndicator_eq 1 (by norm_num) v g
  have e0 : rightStart 0 = 0 := rfl
  have e1 : rightStart (0 + 1) = 6 := rfl
  have e2 : rightStart (1 + 1) = 11 := rfl
  rw [e0, e1] at h0
  rw [e1, e2] at h1
  rw [rightFunction, show doubleCosetElement 0 = doubleCosetElement (3 * 0) from rfl, h0,
    show doubleCosetElement 3 = doubleCosetElement (3 * 1) from rfl, h1,
    ← Finset.sum_range_add_sum_Ico _ (by norm_num : 6 ≤ 11), Finset.range_eq_Ico]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.mem_Ico] at ht
    split_ifs <;> simp [rightSign, show t < 6 by omega]
  · refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.mem_Ico] at ht
    split_ifs <;> simp [rightSign, show ¬t < 6 by omega]

open Classical in
theorem leftFunction_eq (u g : SL₂) : leftFunction (g⁻¹ * u) =
    ∑ s ∈ Finset.range 41, leftSign s *
      if (g : SL₂ ⧸ binaryIcosahedral₁) = ((u * leftElement s : SL₂) : SL₂ ⧸ binaryIcosahedral₁)
      then 1 else 0 := by
  have e0 : leftStart 0 = 0 := rfl
  have e1 : leftStart (0 + 1) = 6 := rfl
  have e2 : leftStart (1 + 1) = 26 := rfl
  have e3 : leftStart (2 + 1) = 36 := rfl
  have e4 : leftStart (3 + 1) = 41 := rfl
  have h0 := leftIndicator_eq 0 (by norm_num) u g
  have h1 := leftIndicator_eq 1 (by norm_num) u g
  have h2 := leftIndicator_eq 2 (by norm_num) u g
  have h3 := leftIndicator_eq 3 (by norm_num) u g
  rw [e0, e1] at h0
  rw [e1, e2] at h1
  rw [e2, e3] at h2
  rw [e3, e4] at h3
  rw [leftFunction, h0, h1, h2, h3,
    ← Finset.sum_range_add_sum_Ico _ (by norm_num : 36 ≤ 41),
    ← Finset.sum_range_add_sum_Ico _ (by norm_num : 26 ≤ 36),
    ← Finset.sum_range_add_sum_Ico _ (by norm_num : 6 ≤ 26), Finset.range_eq_Ico]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  congr 1
  congr 1
  · refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.mem_Ico] at hs
    split_ifs <;> simp [leftSign, show s < 6 by omega]
  · refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.mem_Ico] at hs
    split_ifs <;> simp [leftSign, show ¬s < 6 by omega, show ¬26 ≤ s by omega]
  · refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.mem_Ico] at hs
    split_ifs <;> simp [leftSign, show 26 ≤ s by omega]
  · refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.mem_Ico] at hs
    split_ifs <;> simp [leftSign, show 26 ≤ s by omega]

theorem leftClass_spec :
    (∀ t < 11, ∀ s < 41, leftClass t s < leftClassCount ∧
      (((rightElement t * leftElement s : SL₂) : SL₂ ⧸ binaryIcosahedral₁) =
        (ofCode (leftClassRep (leftClass t s)) : SL₂ ⧸ binaryIcosahedral₁))) ∧
      ofCode (leftClassRep 0) = 1 := by
  have h := leftClassesCorrect_eq
  simp only [leftClassesCorrect, Bool.and_eq_true, Nat.beq_eq, allBelow_eq_true,
    Nat.blt_eq] at h
  obtain ⟨h0, h⟩ := h
  refine ⟨fun t ht s hs => ⟨(h t ht s hs).1, ?_⟩, ?_⟩
  · rw [QuotientGroup.eq, mem_binaryIcosahedral₁_iff, encode_mul, encode_inv, encode_mul,
      encode_rightElement ht, encode_leftElement hs,
      encode_ofCode (representativesValid_spec.2.1 _ (h t ht s hs).1)]
    exact (h t ht s hs).2
  · rw [h0]
    exact encode_injective (by rw [encode_ofCode (by decide), encode_one])

theorem rightClass_spec :
    (∀ t < 11, ∀ s < 41, rightClass t s < rightClassCount ∧
      (((leftElement s * rightElement t : SL₂) : SL₂ ⧸ binaryIcosahedral₂) =
        (ofCode (rightClassRep (rightClass t s)) : SL₂ ⧸ binaryIcosahedral₂))) ∧
      ofCode (rightClassRep 0) = 1 := by
  have h := rightClassesCorrect_eq
  simp only [rightClassesCorrect, Bool.and_eq_true, Nat.beq_eq, allBelow_eq_true,
    Nat.blt_eq] at h
  obtain ⟨h0, h⟩ := h
  refine ⟨fun t ht s hs => ⟨(h t ht s hs).1, ?_⟩, ?_⟩
  · rw [QuotientGroup.eq, mem_binaryIcosahedral₂_iff, encode_mul, encode_inv, encode_mul,
      encode_rightElement ht, encode_leftElement hs,
      encode_ofCode (representativesValid_spec.2.2 _ (h t ht s hs).1)]
    exact (h t ht s hs).2
  · rw [h0]
    exact encode_injective (by rw [encode_ofCode (by decide), encode_one])

open Classical in
theorem leftCoefficients_sum :
    ∀ b < leftClassCount, (∑ t ∈ Finset.range 11, ∑ s ∈ Finset.range 41,
      if leftClass t s = b then rightSign t * leftSign s else 0) = if b = 0 then 1 else 0 := by
  have h := leftCoefficients_eq
  rw [leftCoefficients, allBelow_eq_true] at h
  intro b hb
  have := of_decide_eq_true (h b hb)
  simp only [sumBelow_eq, cond_beq_eq_ite] at this
  exact this

open Classical in
theorem rightCoefficients_sum :
    ∀ b < rightClassCount, (∑ t ∈ Finset.range 11, ∑ s ∈ Finset.range 41,
      if rightClass t s = b then rightSign t * leftSign s else 0) = if b = 0 then 1 else 0 := by
  have h := rightCoefficients_eq
  rw [rightCoefficients, allBelow_eq_true] at h
  intro b hb
  have := of_decide_eq_true (h b hb)
  simp only [sumBelow_eq, cond_beq_eq_ite] at this
  exact this

theorem integrallyEquivalent_binaryIcosahedral :
    IntegrallyEquivalent binaryIcosahedral₁ binaryIcosahedral₂ := by
  classical
  rw [integrallyEquivalent_iff_matrix]
  let k := cosetKernel binaryIcosahedral₂ binaryIcosahedral₁ rightFunction
  let k' := cosetKernel binaryIcosahedral₁ binaryIcosahedral₂ leftFunction
  have hk := cosetKernel_smul rightFunction_biInvariant
  have hk' := cosetKernel_smul leftFunction_biInvariant
  have hcol : ∀ z : SL₂ ⧸ binaryIcosahedral₂, k z ((1 : SL₂) : SL₂ ⧸ binaryIcosahedral₁) =
      ∑ t ∈ Finset.range 11, rightSign t *
        if z = ((rightElement t : SL₂) : SL₂ ⧸ binaryIcosahedral₂) then 1 else 0 := by
    intro z
    induction z using QuotientGroup.induction_on with
    | H g =>
    simp only [k]
    rw [cosetKernel_mk rightFunction_biInvariant, rightFunction_eq 1 g]
    simp only [one_mul]
  have hcol' : ∀ x : SL₂ ⧸ binaryIcosahedral₁, k' x ((1 : SL₂) : SL₂ ⧸ binaryIcosahedral₂) =
      ∑ s ∈ Finset.range 41, leftSign s *
        if x = ((leftElement s : SL₂) : SL₂ ⧸ binaryIcosahedral₁) then 1 else 0 := by
    intro x
    induction x using QuotientGroup.induction_on with
    | H g =>
    simp only [k']
    rw [cosetKernel_mk leftFunction_biInvariant, leftFunction_eq 1 g]
    simp only [one_mul]
  refine ⟨k, k', hk, hk', ?_, ?_⟩
  · apply eq_one_of_column _ _ (mul_smul_invariant k k' hk hk')
    intro y
    induction y using QuotientGroup.induction_on with
    | H g =>
    rw [Matrix.mul_apply]
    simp_rw [hcol, Finset.mul_sum]
    rw [Finset.sum_comm]
    have e : ∀ t ∈ Finset.range 11, (∑ z : SL₂ ⧸ binaryIcosahedral₂,
        k' (g : SL₂ ⧸ binaryIcosahedral₁) z * (rightSign t *
          if z = ((rightElement t : SL₂) : SL₂ ⧸ binaryIcosahedral₂) then 1 else 0)) =
        ∑ s ∈ Finset.range 41, (rightSign t * leftSign s) *
          if (g : SL₂ ⧸ binaryIcosahedral₁) = (ofCode (leftClassRep (leftClass t s)) :
            SL₂ ⧸ binaryIcosahedral₁) then 1 else 0 := by
      intro t ht
      rw [Finset.sum_eq_single ((rightElement t : SL₂) : SL₂ ⧸ binaryIcosahedral₂)]
      · simp only [k', ↓reduceIte, mul_one]
        rw [cosetKernel_mk leftFunction_biInvariant, leftFunction_eq,
          mul_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [(leftClass_spec.1 t (Finset.mem_range.mp ht) s (Finset.mem_range.mp hs)).2]
        ring
      · intro z _ hz
        rw [ite_eq_right hz, mul_zero, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_congr rfl e]
    have := sum_mul_eq_apply_zero (fun b => if (g : SL₂ ⧸ binaryIcosahedral₁) =
        (ofCode (leftClassRep b) : SL₂ ⧸ binaryIcosahedral₁) then 1 else 0) leftClass
      (fun t s => rightSign t * leftSign s) leftClassCount
      (fun t ht s hs => (leftClass_spec.1 t ht s hs).1) leftCoefficients_sum
    rw [this, leftClass_spec.2]
  · apply eq_one_of_column _ _ (mul_smul_invariant k' k hk' hk)
    intro y
    induction y using QuotientGroup.induction_on with
    | H g =>
    rw [Matrix.mul_apply]
    simp_rw [hcol', Finset.mul_sum]
    rw [Finset.sum_comm]
    have e : ∀ s ∈ Finset.range 41, (∑ x : SL₂ ⧸ binaryIcosahedral₁,
        k (g : SL₂ ⧸ binaryIcosahedral₂) x * (leftSign s *
          if x = ((leftElement s : SL₂) : SL₂ ⧸ binaryIcosahedral₁) then 1 else 0)) =
        ∑ t ∈ Finset.range 11, (rightSign t * leftSign s) *
          if (g : SL₂ ⧸ binaryIcosahedral₂) = (ofCode (rightClassRep (rightClass t s)) :
            SL₂ ⧸ binaryIcosahedral₂) then 1 else 0 := by
      intro s hs
      rw [Finset.sum_eq_single ((leftElement s : SL₂) : SL₂ ⧸ binaryIcosahedral₁)]
      · simp only [k, ↓reduceIte, mul_one]
        rw [cosetKernel_mk rightFunction_biInvariant, rightFunction_eq,
          mul_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [(rightClass_spec.1 t (Finset.mem_range.mp ht) s (Finset.mem_range.mp hs)).2]
        ring
      · intro x _ hx
        rw [ite_eq_right hx, mul_zero, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_congr rfl e, Finset.sum_comm]
    have := sum_mul_eq_apply_zero (fun b => if (g : SL₂ ⧸ binaryIcosahedral₂) =
        (ofCode (rightClassRep b) : SL₂ ⧸ binaryIcosahedral₂) then 1 else 0) rightClass
      (fun t s => rightSign t * leftSign s) rightClassCount
      (fun t ht s hs => (rightClass_spec.1 t ht s hs).1) rightCoefficients_sum
    rw [this, rightClass_spec.2]

end BinaryIcosahedralPair

end B0100
