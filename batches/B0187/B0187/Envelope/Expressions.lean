module

public import B0187.Envelope.Completion
public import Mathlib.RingTheory.FreeRing

@[expose] public section

namespace B0187

noncomputable section

open Finsupp Statements

universe u

variable {A : Type u} [Ring A]

def evaluation (β : ℕ → A) : FreeRing (Fin 4 ⊕ A) →+* Operator A :=
  FreeRing.lift (Sum.elim (generatorFamily β) scalar)

def truncationHom (β : ℕ → A) (m : ℕ) :
    FreeRing (Fin 4 ⊕ A) →+* Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) A :=
  FreeRing.lift (Sum.elim (truncationFamily β m) fun a => Matrix.diagonal fun _ => a)

theorem closure_le_range_evaluation (β : ℕ → A) :
    Subring.closure (envelopeGenerators β ∪ Set.range (scalar : A → Operator A)) ≤
      (evaluation β).range := by
  refine Subring.closure_le.2 (Set.union_subset ?_ ?_)
  · intro G hG
    obtain ⟨i, rfl⟩ := (mem_envelopeGenerators_iff β G).1 hG
    exact ⟨FreeRing.of (Sum.inl i), by simp [evaluation]⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨FreeRing.of (Sum.inr a), by simp [evaluation]⟩

def AgreeOnResidueClass (m : ℕ) (F : Operator A) (Y : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) A)
    (j : Fin (2 ^ m)) : Prop :=
  ∀ y : ℤ, (2 : ℤ) ^ m ∣ 3 * (y - j) + 1 →
    F (single y 1) = unitMap (levelUnit m) (scalar : A →+* Operator A) Y (single y 1)

def exceptions (m : ℕ) (F : Operator A) (Y : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) A) :
    Finset (Fin (2 ^ m)) := by
  classical
  exact Finset.univ.filter fun j => ¬ AgreeOnResidueClass m F Y j

def rowSupport {n : ℕ} (Y : Matrix (Fin n) (Fin n) A) (i : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j => Y i j ≠ 0

theorem mem_exceptions {m : ℕ} {F : Operator A} {Y : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) A}
    {j : Fin (2 ^ m)} : j ∈ exceptions m F Y ↔ ¬ AgreeOnResidueClass m F Y j := by
  classical
  simp [exceptions]

theorem mem_rowSupport {n : ℕ} {Y : Matrix (Fin n) (Fin n) A} {i j : Fin n} :
    j ∈ rowSupport Y i ↔ Y i j ≠ 0 := by
  classical
  simp [rowSupport]

theorem card_rowSupport_add_le {n : ℕ} (Y Y' : Matrix (Fin n) (Fin n) A) (i : Fin n) :
    (rowSupport (Y + Y') i).card ≤ (rowSupport Y i).card + (rowSupport Y' i).card := by
  classical
  refine (Finset.card_le_card fun j hj => ?_).trans (Finset.card_union_le _ _)
  rw [mem_rowSupport] at hj
  rw [Finset.mem_union, mem_rowSupport, mem_rowSupport]
  by_contra h
  push Not at h
  exact hj (by simp [h.1, h.2])

theorem rowSupport_mul_subset {n : ℕ} (Y Y' : Matrix (Fin n) (Fin n) A) (i : Fin n) :
    rowSupport (Y * Y') i ⊆ (rowSupport Y i).biUnion fun k => rowSupport Y' k := by
  classical
  intro j hj
  rw [mem_rowSupport, Matrix.mul_apply] at hj
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  refine Finset.mem_biUnion.2 ⟨k, mem_rowSupport.2 fun h => hk (by simp [h]),
    mem_rowSupport.2 fun h => hk (by simp [h])⟩

theorem card_rowSupport_mul_le {n : ℕ} (Y Y' : Matrix (Fin n) (Fin n) A) (R R' : ℕ)
    (hY : ∀ i, (rowSupport Y i).card ≤ R) (hY' : ∀ i, (rowSupport Y' i).card ≤ R') (i : Fin n) :
    (rowSupport (Y * Y') i).card ≤ R * R' := by
  classical
  refine (Finset.card_le_card (rowSupport_mul_subset Y Y' i)).trans
    (Finset.card_biUnion_le.trans ?_)
  calc ∑ k ∈ rowSupport Y i, (rowSupport Y' k).card ≤ ∑ _k ∈ rowSupport Y i, R' :=
        Finset.sum_le_sum fun k _ => hY' k
    _ = (rowSupport Y i).card * R' := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ R * R' := Nat.mul_le_mul_right _ (hY i)

theorem agreeOnResidueClass_add {m : ℕ} {F F' : Operator A}
    {Y Y' : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) A}
    {j : Fin (2 ^ m)} (h : AgreeOnResidueClass m F Y j) (h' : AgreeOnResidueClass m F' Y' j) :
    AgreeOnResidueClass m (F + F') (Y + Y') j := by
  intro y hy
  have e := IsMatrixUnitSystem.unitMap_add (e := levelUnit m) (φ := (scalar : A →+* Operator A))
    Y Y'
  rw [LinearMap.add_apply, h y hy, h' y hy, e, LinearMap.add_apply]

theorem agreeOnResidueClass_mul {m : ℕ} {F F' : Operator A}
    {Y Y' : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) A}
    {j : Fin (2 ^ m)} (h' : AgreeOnResidueClass m F' Y' j)
    (h : ∀ i, Y' i j ≠ 0 → AgreeOnResidueClass m F Y i) :
    AgreeOnResidueClass m (F * F') (Y * Y') j := by
  intro y hy
  rw [(isMatrixUnitSystem_levelUnit (A := A) m).unitMap_mul, mul_apply_eq_comp,
    mul_apply_eq_comp, h' y hy, unitMap_levelUnit_single m Y' hy, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : Y' i j = 0
  · simp [hi]
  · rw [Operator.apply_single, h i hi (y + ((i : ℤ) - j)) (by
      rw [show 3 * (y + ((i : ℤ) - j) - i) + 1 = 3 * (y - j) + 1 by ring]
      exact hy), ← Operator.apply_single]

theorem card_rowSupport_truncation_le_one (m : ℕ) (d : ℤ → ℤ) (c : ℤ → A)
    (hinj : ∀ (i j j' : Fin (2 ^ m)), ((i : ℕ) : ℤ) = j + d (classRep m j) →
      c (classRep m j) ≠ 0 → ((i : ℕ) : ℤ) = j' + d (classRep m j') →
        c (classRep m j') ≠ 0 → j = j') (i : Fin (2 ^ m)) :
    (rowSupport (truncation m d c) i).card ≤ 1 := by
  classical
  rw [Finset.card_le_one]
  intro j hj j' hj'
  rw [mem_rowSupport] at hj hj'
  simp only [truncation, Matrix.of_apply] at hj hj'
  split_ifs at hj hj' with h₁ h₂
  · exact hinj i j j' h₁ hj h₂ hj'
  all_goals first | exact absurd rfl hj | exact absurd rfl hj'

theorem shift_class_mod {m v : ℕ} {x : ℤ} {j : Fin (2 ^ m)}
    (hx : (2 : ℤ) ^ m ∣ 3 * (x - j) + 1) (hs : IsShiftClass v x) (hv : v + 2 ≤ m) :
    (2 : ℤ) ^ (v + 2) ∣ ((j : ℕ) : ℤ) + 2 ^ (v + 1) - 3 * 2 ^ v := by
  have h₁ : (2 : ℤ) ^ (v + 2) ∣ 3 * (x - j) + 1 := (pow_dvd_pow 2 hv).trans hx
  have h₂ := dvd_sub hs h₁
  rw [show 3 * (x - 2 ^ v) + 1 - (3 * (x - j) + 1) = 3 * (((j : ℕ) : ℤ) - 2 ^ v) by ring]
    at h₂
  have h₃ := (isCoprime_three_two_pow _).symm.dvd_of_dvd_mul_left h₂
  rw [show ((j : ℕ) : ℤ) + 2 ^ (v + 1) - 3 * 2 ^ v = ((j : ℕ) : ℤ) - 2 ^ v by ring]
  exact h₃

theorem valuation_eq_of_mod {v v' : ℕ} {i : ℤ} (h : (2 : ℤ) ^ (v + 2) ∣ i - 3 * 2 ^ v)
    (h' : (2 : ℤ) ^ (v' + 2) ∣ i - 3 * 2 ^ v') : v = v' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have a₁ : (2 : ℤ) ^ (v + 1) ∣ i - 3 * 2 ^ v' :=
      (pow_dvd_pow 2 (by omega)).trans h'
    have a₂ : (2 : ℤ) ^ (v + 1) ∣ 3 * 2 ^ v' :=
      dvd_mul_of_dvd_right (pow_dvd_pow 2 (by omega)) 3
    have a₃ : (2 : ℤ) ^ (v + 1) ∣ i - 3 * 2 ^ v := (pow_dvd_pow 2 (by omega)).trans h
    have a₄ := dvd_sub (dvd_add a₁ a₂) a₃
    rw [show i - 3 * 2 ^ v' + 3 * 2 ^ v' - (i - 3 * 2 ^ v) = 3 * 2 ^ v by ring] at a₄
    exact not_two_mul_pow_dvd_three_mul_pow v a₄
  · have a₁ : (2 : ℤ) ^ (v' + 1) ∣ i - 3 * 2 ^ v :=
      (pow_dvd_pow 2 (by omega)).trans h
    have a₂ : (2 : ℤ) ^ (v' + 1) ∣ 3 * 2 ^ v :=
      dvd_mul_of_dvd_right (pow_dvd_pow 2 (by omega)) 3
    have a₃ : (2 : ℤ) ^ (v' + 1) ∣ i - 3 * 2 ^ v' := (pow_dvd_pow 2 (by omega)).trans h'
    have a₄ := dvd_sub (dvd_add a₁ a₂) a₃
    rw [show i - 3 * 2 ^ v + 3 * 2 ^ v - (i - 3 * 2 ^ v') = 3 * 2 ^ v' by ring] at a₄
    exact not_two_mul_pow_dvd_three_mul_pow v' a₄

theorem card_rowSupport_truncationFamily_le (β : ℕ → A) (m : ℕ) (k : Fin 4)
    (i : Fin (2 ^ m)) : (rowSupport (truncationFamily β m k) i).card ≤ 1 := by
  fin_cases k
  · show (rowSupport (truncation m (fun _ => (1 : ℤ)) (1 : ℤ → A)) i).card ≤ 1
    exact card_rowSupport_truncation_le_one m _ _ (fun i j j' h _ h' _ =>
      Fin.ext (by have := h.symm.trans h'; omega)) i
  · show (rowSupport (truncation m (fun _ => (-1 : ℤ)) (1 : ℤ → A)) i).card ≤ 1
    exact card_rowSupport_truncation_le_one m _ _ (fun i j j' h _ h' _ =>
      Fin.ext (by have := h.symm.trans h'; omega)) i
  · show (rowSupport (truncation m 0
      (fun y => if Even (twoAdicValuation y) then (1 : A) else 0)) i).card ≤ 1
    exact card_rowSupport_truncation_le_one m _ _ (fun i j j' h _ h' _ =>
      Fin.ext (by have := h.symm.trans h'; simp only [Pi.zero_apply, add_zero] at this; omega)) i
  · show (rowSupport (truncation m (fun y => 2 ^ (twoAdicValuation y + 1))
      (fun y => if IsShiftClass (twoAdicValuation y) y then β (twoAdicValuation y) else 0))
        i).card ≤ 1
    refine card_rowSupport_truncation_le_one m _ _ (fun i j j' h hc h' hc' => ?_) i
    have hs : IsShiftClass (twoAdicValuation (classRep m ((j : ℕ) : ℤ)))
        (classRep m ((j : ℕ) : ℤ)) := by
      by_contra hn
      exact hc (by simp only [hn, ite_false])
    have hs' : IsShiftClass (twoAdicValuation (classRep m ((j' : ℕ) : ℤ)))
        (classRep m ((j' : ℕ) : ℤ)) := by
      by_contra hn
      exact hc' (by simp only [hn, ite_false])
    have hi : ((i : ℕ) : ℤ) < 2 ^ m := by exact_mod_cast i.isLt
    have hv : twoAdicValuation (classRep m ((j : ℕ) : ℤ)) + 2 ≤ m := by
      have h2 : (2 : ℤ) ^ (twoAdicValuation (classRep m ((j : ℕ) : ℤ)) + 1) < 2 ^ m := by
        have : (0 : ℤ) ≤ ((j : ℕ) : ℤ) := by positivity
        linarith
      have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℤ) < 2)).1 h2
      omega
    have hv' : twoAdicValuation (classRep m ((j' : ℕ) : ℤ)) + 2 ≤ m := by
      have h2 : (2 : ℤ) ^ (twoAdicValuation (classRep m ((j' : ℕ) : ℤ)) + 1) < 2 ^ m := by
        have : (0 : ℤ) ≤ ((j' : ℕ) : ℤ) := by positivity
        linarith
      have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℤ) < 2)).1 h2
      omega
    have m₁ := shift_class_mod (classRep_spec m ((j : ℕ) : ℤ)) hs hv
    have m₂ := shift_class_mod (classRep_spec m ((j' : ℕ) : ℤ)) hs' hv'
    rw [← h] at m₁
    rw [← h'] at m₂
    have hvv := valuation_eq_of_mod m₁ m₂
    apply Fin.ext
    have := h.symm.trans h'
    rw [hvv] at this
    omega

theorem card_rowSupport_diagonal_le {n : ℕ} (c : Fin n → A) (i : Fin n) :
    (rowSupport (Matrix.diagonal c) i).card ≤ 1 := by
  classical
  rw [Finset.card_le_one]
  intro j hj j' hj'
  rw [mem_rowSupport, Matrix.diagonal_apply] at hj hj'
  split_ifs at hj hj' with h₁ h₂
  · exact h₁.symm.trans h₂
  all_goals first | exact absurd rfl hj | exact absurd rfl hj'

theorem exceptions_add_subset (m : ℕ) (F F' : Operator A)
    (Y Y' : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) A) :
    exceptions m (F + F') (Y + Y') ⊆ exceptions m F Y ∪ exceptions m F' Y' := by
  intro j hj
  rw [mem_exceptions] at hj
  rw [Finset.mem_union, mem_exceptions, mem_exceptions]
  by_contra h
  push Not at h
  exact hj (agreeOnResidueClass_add h.1 h.2)

theorem exceptions_mul_subset (m : ℕ) (F F' : Operator A)
    (Y Y' : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) A) :
    exceptions m (F * F') (Y * Y') ⊆
      exceptions m F' Y' ∪ (exceptions m F Y).biUnion fun i => rowSupport Y' i := by
  intro j hj
  rw [mem_exceptions] at hj
  rw [Finset.mem_union, mem_exceptions, Finset.mem_biUnion]
  by_contra h
  push Not at h
  refine hj (agreeOnResidueClass_mul h.1 fun i hi => ?_)
  by_contra hg
  exact h.2 i (mem_exceptions.2 hg) (mem_rowSupport.2 hi)

theorem controlled (β : ℕ → A) (p : FreeRing (Fin 4 ⊕ A)) :
    ∃ C R : ℕ, ∀ m, 1 ≤ m →
      (exceptions m (evaluation β p) (truncationHom β m p)).card ≤ C ∧
        ∀ i, (rowSupport (truncationHom β m p) i).card ≤ R := by
  classical
  induction p using FreeRing.induction_on with
  | neg_one =>
    refine ⟨0, 1, fun m _ => ⟨?_, fun i => ?_⟩⟩
    · refine Nat.le_zero.2 (Finset.card_eq_zero.2 (Finset.eq_empty_iff_forall_notMem.2 ?_))
      intro j hj
      rw [mem_exceptions] at hj
      apply hj
      intro y _
      have e : unitMap (levelUnit m) (scalar : A →+* Operator A) (-1) = -1 := by
        rw [← (isMatrixUnitSystem_levelUnit (A := A) m).unitRingHom_apply, map_neg, map_one]
      simp [e]
    · simp only [map_neg, map_one]
      have : (-1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) A) = Matrix.diagonal fun _ => -1 := by
        ext a b
        by_cases h : a = b <;> simp [h]
      rw [this]
      exact card_rowSupport_diagonal_le _ i
  | of b =>
    rcases b with k | a
    · refine ⟨2, 1, fun m hm => ⟨?_, fun i => ?_⟩⟩
      · obtain ⟨bad, hcard, h⟩ := truncationFamily_spec β hm k
        refine (Finset.card_le_card fun j hj => ?_).trans hcard
        by_contra hjb
        rw [mem_exceptions] at hj
        apply hj
        intro y hy
        have := h y j hy hjb
        rw [LinearMap.sub_apply, sub_eq_zero] at this
        simpa [evaluation, truncationHom] using this
      · simpa [truncationHom] using card_rowSupport_truncationFamily_le β m k i
    · refine ⟨0, 1, fun m _ => ⟨?_, fun i => ?_⟩⟩
      · refine Nat.le_zero.2 (Finset.card_eq_zero.2 (Finset.eq_empty_iff_forall_notMem.2 ?_))
        intro j hj
        rw [mem_exceptions] at hj
        apply hj
        intro y _
        simp [evaluation, truncationHom, unitMap_diagonal_const]
      · simpa [truncationHom] using card_rowSupport_diagonal_le (fun _ : Fin (2 ^ m) => a) i
  | add x y hx hy =>
    obtain ⟨C₁, R₁, h₁⟩ := hx
    obtain ⟨C₂, R₂, h₂⟩ := hy
    refine ⟨C₁ + C₂, R₁ + R₂, fun m hm => ⟨?_, fun i => ?_⟩⟩
    · rw [map_add, map_add]
      exact (Finset.card_le_card (exceptions_add_subset m _ _ _ _)).trans
        ((Finset.card_union_le _ _).trans (add_le_add (h₁ m hm).1 (h₂ m hm).1))
    · rw [map_add]
      exact (card_rowSupport_add_le _ _ i).trans (add_le_add ((h₁ m hm).2 i) ((h₂ m hm).2 i))
  | mul x y hx hy =>
    obtain ⟨C₁, R₁, h₁⟩ := hx
    obtain ⟨C₂, R₂, h₂⟩ := hy
    refine ⟨C₂ + C₁ * R₂, R₁ * R₂, fun m hm => ⟨?_, fun i => ?_⟩⟩
    · rw [map_mul, map_mul]
      refine (Finset.card_le_card (exceptions_mul_subset m _ _ _ _)).trans
        ((Finset.card_union_le _ _).trans (add_le_add (h₂ m hm).1 ?_))
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ i ∈ exceptions m (evaluation β x) (truncationHom β m x),
            (rowSupport (truncationHom β m y) i).card
          ≤ ∑ _i ∈ exceptions m (evaluation β x) (truncationHom β m x), R₂ :=
            Finset.sum_le_sum fun i _ => (h₂ m hm).2 i
        _ = (exceptions m (evaluation β x) (truncationHom β m x)).card * R₂ := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ C₁ * R₂ := Nat.mul_le_mul_right _ (h₁ m hm).1
    · rw [map_mul]
      exact card_rowSupport_mul_le _ _ R₁ R₂ (h₁ m hm).2 (h₂ m hm).2 i

end

end B0187
