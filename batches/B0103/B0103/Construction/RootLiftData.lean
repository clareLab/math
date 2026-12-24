module

public import B0103.Construction.IndexSet
public import B0103.Basic.Binomial

@[expose] public section

namespace B0103

open Finset

def initialLayer (p : ℕ) {n : ℕ} (e r : Fin n → ℕ) (R : ℕ) : ℕ :=
  univ.fold min R fun i => if 0 < r i then e i - Nat.log p (r i) else R

variable {n p : ℕ} {e r : Fin n → ℕ} {R : ℕ}

def activeCoords (p : ℕ) (e r : Fin n → ℕ) (v : ℕ) : Finset (Fin n) :=
  univ.filter fun i => 0 < r i ∧ e i - Nat.log p (r i) ≤ v

def maxDigit (p : ℕ) (e r : Fin n → ℕ) (v : ℕ) : ℕ :=
  (activeCoords p e r v).sup fun i => Nat.log p (r i)

def rootLiftCount (p : ℕ) (e r : Fin n → ℕ) (R ℓ : ℕ) : ℕ :=
  ((Ico (initialLayer p e r R) R).filter fun v => maxDigit p e r v = ℓ).card

def rootStartExponent (p : ℕ) (e r : Fin n → ℕ) (R ℓ : ℕ) : ℕ :=
  initialLayer p e r R + ∑ j ∈ range ℓ, rootLiftCount p e r R j

def rootDigit (p : ℕ) (e r : Fin n → ℕ) (R : ℕ) (i : Fin n) : ℕ :=
  Nat.findGreatest (fun ℓ => ℓ + rootStartExponent p e r R ℓ ≤ e i) (e i)

def rootLiftData (p : ℕ) (e r : Fin n → ℕ) (R : ℕ) : LiftData n :=
  ⟨univ.sup e, rootStartExponent p e r R, rootLiftCount p e r R, rootDigit p e r R⟩

theorem mem_activeCoords {v : ℕ} {i : Fin n} :
    i ∈ activeCoords p e r v ↔ 0 < r i ∧ e i - Nat.log p (r i) ≤ v := by
  simp [activeCoords]

theorem activeCoords_mono {v v' : ℕ} (h : v ≤ v') :
    activeCoords p e r v ⊆ activeCoords p e r v' := by
  intro i hi
  rw [mem_activeCoords] at hi ⊢
  exact ⟨hi.1, le_trans hi.2 h⟩

theorem maxDigit_mono {v v' : ℕ} (h : v ≤ v') : maxDigit p e r v ≤ maxDigit p e r v' :=
  Finset.sup_mono (activeCoords_mono h)

theorem log_le_maxDigit {v : ℕ} {i : Fin n} (hi : i ∈ activeCoords p e r v) :
    Nat.log p (r i) ≤ maxDigit p e r v :=
  Finset.le_sup (f := fun i => Nat.log p (r i)) hi

theorem exists_eq_maxDigit {v : ℕ} (h : (activeCoords p e r v).Nonempty) :
    ∃ i ∈ activeCoords p e r v, Nat.log p (r i) = maxDigit p e r v := by
  obtain ⟨i, hi, hi'⟩ := Finset.exists_mem_eq_sup _ h fun i => Nat.log p (r i)
  exact ⟨i, hi, hi'.symm⟩

theorem initialLayer_le (p : ℕ) (e r : Fin n → ℕ) (R : ℕ) : initialLayer p e r R ≤ R :=
  (Finset.fold_min_le _).2 (Or.inl le_rfl)

theorem initialLayer_le_sub {i : Fin n} (hi : 0 < r i) :
    initialLayer p e r R ≤ e i - Nat.log p (r i) := by
  refine (Finset.fold_min_le _).2 (Or.inr ⟨i, mem_univ i, ?_⟩)
  exact (ite_eq_left hi).le

theorem log_lt_of_mem (hr : r ∈ binomialIndices p e) {i : Fin n} (hi : 0 < r i) :
    Nat.log p (r i) < e i :=
  Nat.log_lt_of_lt_pow hi.ne' ((mem_binomialIndices.1 hr).2 i)

theorem one_le_initialLayer (hr : r ∈ binomialIndices p e) (hR : 1 ≤ R) :
    1 ≤ initialLayer p e r R := by
  refine (Finset.le_fold_min _).2 ⟨hR, fun i _ => ?_⟩
  by_cases hi : 0 < r i
  · have := log_lt_of_mem hr hi
    rw [ite_eq_left hi]
    omega
  · rw [ite_eq_right hi]
    exact hR

theorem exists_initialLayer (h : initialLayer p e r R < R) :
    ∃ i, 0 < r i ∧ e i - Nat.log p (r i) ≤ initialLayer p e r R := by
  have h0 : (univ.fold min R fun i => if 0 < r i then e i - Nat.log p (r i) else R) ≤
      initialLayer p e r R := le_rfl
  obtain h1 | ⟨i, -, hi⟩ := (Finset.fold_min_le _).1 h0
  · exact absurd h1 (not_le.2 h)
  · by_cases hri : 0 < r i
    · rw [ite_eq_left hri] at hi
      exact ⟨i, hri, hi⟩
    · rw [ite_eq_right hri] at hi
      omega

theorem maxDigit_lt (hr : r ∈ binomialIndices p e) (v : ℕ) : maxDigit p e r v < univ.sup e := by
  obtain ⟨j, hj⟩ : ∃ j, r j ≠ 0 := by
    by_contra h
    push Not at h
    exact (mem_binomialIndices.1 hr).1 (funext h)
  have hpos : 0 < univ.sup e :=
    lt_of_lt_of_le (lt_of_le_of_lt (Nat.zero_le _) (log_lt_of_mem hr (Nat.pos_of_ne_zero hj)))
      (Finset.le_sup (mem_univ j))
  refine (Finset.sup_lt_iff (lt_of_le_of_lt bot_le hpos)).2 fun i hi => ?_
  exact lt_of_lt_of_le (log_lt_of_mem hr (mem_activeCoords.1 hi).1) (Finset.le_sup (mem_univ i))

theorem rootStartExponent_zero : rootStartExponent p e r R 0 = initialLayer p e r R := by
  simp [rootStartExponent]

theorem rootStartExponent_succ (ℓ : ℕ) :
    rootStartExponent p e r R (ℓ + 1) = rootStartExponent p e r R ℓ + rootLiftCount p e r R ℓ := by
  rw [rootStartExponent, rootStartExponent, Finset.sum_range_succ, add_assoc]

theorem rootStartExponent_mono {ℓ ℓ' : ℕ} (h : ℓ ≤ ℓ') :
    rootStartExponent p e r R ℓ ≤ rootStartExponent p e r R ℓ' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [rootStartExponent_succ]; omega

theorem initialLayer_le_rootStartExponent (ℓ : ℕ) :
    initialLayer p e r R ≤ rootStartExponent p e r R ℓ := by
  rw [rootStartExponent]
  omega

theorem rootStartExponent_eq (ℓ : ℕ) : rootStartExponent p e r R ℓ = initialLayer p e r R +
    ((Ico (initialLayer p e r R) R).filter fun v => maxDigit p e r v < ℓ).card := by
  induction ℓ with
  | zero => simp [rootStartExponent]
  | succ ℓ ih =>
    rw [rootStartExponent_succ, ih, rootLiftCount, add_assoc, Finset.card_filter,
      Finset.card_filter,
      Finset.card_filter, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> omega

theorem rootStartExponent_log_le {i : Fin n} (hi : 0 < r i) :
    rootStartExponent p e r R (Nat.log p (r i)) ≤ e i - Nat.log p (r i) := by
  rw [rootStartExponent_eq]
  have hc := initialLayer_le_sub (p := p) (e := e) (R := R) hi
  have hsub : ((Ico (initialLayer p e r R) R).filter
      fun v => maxDigit p e r v < Nat.log p (r i)) ⊆
      Ico (initialLayer p e r R) (e i - Nat.log p (r i)) := by
    intro v hv
    rw [Finset.mem_filter, Finset.mem_Ico] at hv
    rw [Finset.mem_Ico]
    refine ⟨hv.1.1, ?_⟩
    by_contra h
    have := log_le_maxDigit (mem_activeCoords.2 ⟨hi, (by omega : e i - Nat.log p (r i) ≤ v)⟩)
    omega
  have := Finset.card_le_card hsub
  rw [Nat.card_Ico] at this
  omega

theorem rootStartExponent_sup (hr : r ∈ binomialIndices p e) :
    rootStartExponent p e r R (univ.sup e) = R := by
  rw [rootStartExponent_eq, Finset.filter_true_of_mem fun v _ => maxDigit_lt hr v, Nat.card_Ico]
  have := initialLayer_le p e r R
  omega

theorem rootDigit_spec_of_le {i : Fin n} {ℓ : ℕ} (h : ℓ + rootStartExponent p e r R ℓ ≤ e i) :
    rootDigit p e r R i + rootStartExponent p e r R (rootDigit p e r R i) ≤ e i :=
  Nat.findGreatest_spec (P := fun ℓ => ℓ + rootStartExponent p e r R ℓ ≤ e i) (by omega) h

theorem log_le_rootDigit (hr : r ∈ binomialIndices p e) {i : Fin n} (hi : 0 < r i) :
    Nat.log p (r i) ≤ rootDigit p e r R i := by
  have h1 := rootStartExponent_log_le (p := p) (e := e) (R := R) hi
  have h2 := log_lt_of_mem hr hi
  exact Nat.le_findGreatest (by omega) (by
    show Nat.log p (r i) + rootStartExponent p e r R (Nat.log p (r i)) ≤ e i
    omega)

theorem rootDigit_spec (hr : r ∈ binomialIndices p e) {i : Fin n} (hi : 0 < r i) :
    rootDigit p e r R i + rootStartExponent p e r R (rootDigit p e r R i) ≤ e i := by
  have h1 := rootStartExponent_log_le (p := p) (e := e) (R := R) hi
  have h2 := log_lt_of_mem hr hi
  exact rootDigit_spec_of_le (ℓ := Nat.log p (r i)) (by omega)

theorem rootDigit_eq {i : Fin n} {ℓ : ℕ} (h1 : ℓ + rootStartExponent p e r R ℓ ≤ e i)
    (h2 : e i < ℓ + 1 + rootStartExponent p e r R (ℓ + 1)) : rootDigit p e r R i = ℓ := by
  have hle : ℓ ≤ rootDigit p e r R i := Nat.le_findGreatest (by omega) h1
  have hs := rootDigit_spec_of_le h1
  by_contra hne
  have := rootStartExponent_mono (p := p) (e := e) (r := r) (R := R)
    (show ℓ + 1 ≤ rootDigit p e r R i by omega)
  omega

theorem rootLiftData_admissible (hp : p.Prime) (hr : r ∈ binomialIndices p e) (hR : 1 ≤ R) :
    (rootLiftData p e r R).Admissible p e r where
  startExponent_succ ℓ := rootStartExponent_succ ℓ
  one_le_startExponent := by
    show 1 ≤ rootStartExponent p e r R 0
    rw [rootStartExponent_zero]
    exact one_le_initialLayer hr hR
  digit_lt_digitBound i hi := by
    show rootDigit p e r R i < univ.sup e
    have h1 := rootDigit_spec (R := R) hr hi
    have h2 := initialLayer_le_rootStartExponent (p := p) (e := e) (r := r) (R := R)
      (rootDigit p e r R i)
    have h3 := one_le_initialLayer (R := R) hr hR
    have h4 : e i ≤ univ.sup e := Finset.le_sup (mem_univ i)
    omega
  digit_lt i hi := by
    show r i < p ^ (rootDigit p e r R i + 1)
    have h1 := log_le_rootDigit (R := R) hr hi
    calc r i < p ^ (Nat.log p (r i) + 1) := Nat.lt_pow_succ_log_self hp.one_lt _
      _ ≤ p ^ (rootDigit p e r R i + 1) := Nat.pow_le_pow_right hp.pos (by omega)
  digit_add_startExponent_le i hi := rootDigit_spec hr hi

theorem rootLiftData_startExponent_zero :
    (rootLiftData p e r R).startExponent 0 = initialLayer p e r R :=
  rootStartExponent_zero

theorem rootLiftData_startExponent_digitBound (hr : r ∈ binomialIndices p e) :
    (rootLiftData p e r R).startExponent (rootLiftData p e r R).digitBound = R :=
  rootStartExponent_sup hr

theorem rootLiftData_totalLift (hr : r ∈ binomialIndices p e) :
    (rootLiftData p e r R).totalLift = R - initialLayer p e r R := by
  have h := rootStartExponent_sup (R := R) hr
  rw [rootStartExponent] at h
  show ∑ ℓ ∈ range (univ.sup e), rootLiftCount p e r R ℓ = _
  omega

theorem sum_rootLiftCount_mul (hr : r ∈ binomialIndices p e) :
    ∑ ℓ ∈ range (univ.sup e), rootLiftCount p e r R ℓ * liftWeight p ℓ =
      ∑ v ∈ Ico (initialLayer p e r R) R, liftWeight p (maxDigit p e r v) := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Ico (initialLayer p e r R) R)
    (t := range (univ.sup e)) (g := maxDigit p e r)
    (fun v _ => Finset.mem_range.2 (maxDigit_lt hr v))]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  have h : ∑ v ∈ (Ico (initialLayer p e r R) R).filter (fun v => maxDigit p e r v = ℓ),
      liftWeight p (maxDigit p e r v) =
      ∑ v ∈ (Ico (initialLayer p e r R) R).filter (fun v => maxDigit p e r v = ℓ),
      liftWeight p ℓ := Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.1 hv).2]
  rw [h, Finset.sum_const, smul_eq_mul, rootLiftCount]

theorem layerWeight_eq_zero {v : ℕ} (hv : v < initialLayer p e r R) :
    layerWeight p e r v = 0 := by
  rw [layerWeight]
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (Nat.zero_le _)
  by_cases hi : 0 < r i
  · have := initialLayer_le_sub (p := p) (e := e) (R := R) hi
    exact (ite_eq_right (by omega : ¬ (0 < r i ∧ e i - Nat.log p (r i) ≤ v))).le
  · exact (ite_eq_right fun h => hi h.1).le

theorem layerWeight_eq (hp : p.Prime) {v : ℕ} (hv : (activeCoords p e r v).Nonempty) :
    layerWeight p e r v = liftWeight p (maxDigit p e r v) := by
  rw [layerWeight, liftWeight]
  refine le_antisymm (Finset.sup_le fun i _ => ?_) ?_
  · by_cases hi : 0 < r i ∧ e i - Nat.log p (r i) ≤ v
    · rw [ite_eq_left hi]
      exact Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right hp.pos (log_le_maxDigit (mem_activeCoords.2 hi)))
    · rw [ite_eq_right hi]
      exact Nat.zero_le _
  · obtain ⟨i, hi, hA⟩ := exists_eq_maxDigit hv
    refine le_trans (le_of_eq ?_) (Finset.le_sup (f := fun i =>
      if 0 < r i ∧ e i - Nat.log p (r i) ≤ v then (p - 1) * p ^ Nat.log p (r i) else 0)
      (mem_univ i))
    rw [ite_eq_left (mem_activeCoords.1 hi), hA]

theorem rootLiftData_degree (hp : p.Prime) (hr : r ∈ binomialIndices p e) (hR : 1 ≤ R) :
    (rootLiftData p e r R).degree p r = rootDegree p e r R := by
  show ∑ i, r i + ∑ ℓ ∈ range (univ.sup e), rootLiftCount p e r R ℓ * liftWeight p ℓ =
    ∑ i, r i + ∑ v ∈ Ico 1 R, layerWeight p e r v
  rw [sum_rootLiftCount_mul hr]
  congr 1
  have hc1 := one_le_initialLayer hr hR
  have hcR := initialLayer_le p e r R
  have hz : ∑ v ∈ Ico 1 (initialLayer p e r R), layerWeight p e r v = 0 :=
    Finset.sum_eq_zero fun v hv => layerWeight_eq_zero (Finset.mem_Ico.1 hv).2
  rw [← Finset.sum_Ico_consecutive _ hc1 hcR, hz, zero_add]
  refine Finset.sum_congr rfl fun v hv => (layerWeight_eq hp ?_).symm
  obtain ⟨hcv, hvR⟩ := Finset.mem_Ico.1 hv
  obtain ⟨i, hi, hiu⟩ := exists_initialLayer (show initialLayer p e r R < R by omega)
  exact ⟨i, mem_activeCoords.2 ⟨hi, by omega⟩⟩

theorem exists_digitMatched (hr : r ∈ binomialIndices p e) {ℓ : ℕ}
    (hh : 0 < rootLiftCount p e r R ℓ) :
    ∃ i, 0 < r i ∧ rootDigit p e r R i = ℓ ∧ Nat.log p (r i) = ℓ ∧
      e i = ℓ + rootStartExponent p e r R ℓ := by
  have hne := Finset.card_pos.1 hh
  obtain ⟨v, hv, hvmin⟩ : ∃ v ∈ (Ico (initialLayer p e r R) R).filter
      (fun v => maxDigit p e r v = ℓ), ∀ v' ∈ (Ico (initialLayer p e r R) R).filter
      (fun v => maxDigit p e r v = ℓ), v ≤ v' :=
    ⟨_, Finset.min'_mem _ hne, fun v' h => Finset.min'_le _ v' h⟩
  obtain ⟨hvI, hvA⟩ := Finset.mem_filter.1 hv
  obtain ⟨hcv, hvR⟩ := Finset.mem_Ico.1 hvI
  obtain ⟨j, hj, hju⟩ := exists_initialLayer (show initialLayer p e r R < R by omega)
  obtain ⟨i, hi, hiA⟩ := exists_eq_maxDigit (p := p) (e := e) (r := r) (v := v)
    ⟨j, mem_activeCoords.2 ⟨hj, by omega⟩⟩
  obtain ⟨hri, hiu⟩ := mem_activeCoords.1 hi
  have hstart : v ≤ rootStartExponent p e r R ℓ := by
    rw [rootStartExponent_eq]
    have hsub : Ico (initialLayer p e r R) v ⊆
        (Ico (initialLayer p e r R) R).filter fun v' => maxDigit p e r v' < ℓ := by
      intro v' hv'
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hv'
      refine Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨h1, by omega⟩, ?_⟩
      have hle := maxDigit_mono (p := p) (e := e) (r := r) h2.le
      have hne' : maxDigit p e r v' ≠ ℓ := fun h => by
        have := hvmin v' (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨h1, by omega⟩, h⟩)
        omega
      omega
    have := Finset.card_le_card hsub
    rw [Nat.card_Ico] at this
    omega
  have hstart' : v + 1 ≤ rootStartExponent p e r R (ℓ + 1) := by
    rw [rootStartExponent_eq]
    have hsub : Ico (initialLayer p e r R) (v + 1) ⊆
        (Ico (initialLayer p e r R) R).filter fun v' => maxDigit p e r v' < ℓ + 1 := by
      intro v' hv'
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hv'
      refine Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨h1, by omega⟩, ?_⟩
      have := maxDigit_mono (p := p) (e := e) (r := r) (show v' ≤ v by omega)
      omega
    have := Finset.card_le_card hsub
    rw [Nat.card_Ico] at this
    omega
  have h3 := rootStartExponent_log_le (p := p) (e := e) (R := R) hri
  rw [hiA, hvA] at h3
  have hlog := log_lt_of_mem hr hri
  have hiA' : Nat.log p (r i) = ℓ := hiA.trans hvA
  have hlev : rootDigit p e r R i = ℓ := rootDigit_eq (by omega) (by omega)
  exact ⟨i, hri, hlev, hiA', by omega⟩

def IsDigitMatched (p : ℕ) (e r : Fin n → ℕ) (R : ℕ) (i : Fin n) : Prop :=
  0 < r i ∧ Nat.log p (r i) = rootDigit p e r R i

instance (p : ℕ) (e r : Fin n → ℕ) (R : ℕ) : DecidablePred (IsDigitMatched p e r R) := fun i => by
  unfold IsDigitMatched
  infer_instance

def IsLeastCoordOfDigit (p : ℕ) (e r : Fin n → ℕ) (R : ℕ) (i : Fin n) : Prop :=
  IsDigitMatched p e r R i ∧
    ∀ j < i, IsDigitMatched p e r R j → rootDigit p e r R j ≠ rootDigit p e r R i

instance (p : ℕ) (e r : Fin n → ℕ) (R : ℕ) : DecidablePred (IsLeastCoordOfDigit p e r R) :=
  fun i => by
    unfold IsLeastCoordOfDigit
    infer_instance

def leadingExponent (p : ℕ) (e r : Fin n → ℕ) (R : ℕ) (i : Fin n) : ℕ :=
  r i + if IsLeastCoordOfDigit p e r R i then
    rootLiftCount p e r R (rootDigit p e r R i) * liftWeight p (rootDigit p e r R i) else 0

theorem isLeastCoordOfDigit_iff {ℓ : ℕ} {i0 : Fin n}
    (h0 : IsDigitMatched p e r R i0 ∧ rootDigit p e r R i0 = ℓ)
    (hmin : ∀ j, IsDigitMatched p e r R j → rootDigit p e r R j = ℓ → i0 ≤ j) {i : Fin n}
    (hi : rootDigit p e r R i = ℓ) : IsLeastCoordOfDigit p e r R i ↔ i = i0 := by
  constructor
  · rintro ⟨hel, hfirst⟩
    rcases lt_trichotomy i i0 with h | h | h
    · exact absurd (hmin i hel hi) (not_le.2 h)
    · exact h
    · exact absurd (h0.2.trans hi.symm) (hfirst i0 h h0.1)
  · rintro rfl
    exact ⟨h0.1, fun j hj hel hlev => absurd (hmin j hel (hlev.trans h0.2)) (not_le.2 hj)⟩

theorem exists_leastCoordOfDigit (he : Monotone e) (hr : r ∈ binomialIndices p e) {ℓ : ℕ}
    (hh : 0 < rootLiftCount p e r R ℓ) :
    ∃ i0, (IsDigitMatched p e r R i0 ∧ rootDigit p e r R i0 = ℓ) ∧
      (∀ j, IsDigitMatched p e r R j → rootDigit p e r R j = ℓ → i0 ≤ j) ∧
      e i0 = ℓ + rootStartExponent p e r R ℓ := by
  obtain ⟨i1, hri1, hlev1, hlog1, he1⟩ := exists_digitMatched hr hh
  have hne : (univ.filter fun j => IsDigitMatched p e r R j ∧ rootDigit p e r R j = ℓ).Nonempty :=
    ⟨i1, Finset.mem_filter.2 ⟨mem_univ _, ⟨hri1, hlog1.trans hlev1.symm⟩, hlev1⟩⟩
  obtain ⟨i0, hi0, hmin⟩ : ∃ i0 ∈ univ.filter (fun j => IsDigitMatched p e r R j ∧
      rootDigit p e r R j = ℓ), ∀ j ∈ univ.filter (fun j => IsDigitMatched p e r R j ∧
      rootDigit p e r R j = ℓ), i0 ≤ j :=
    ⟨_, Finset.min'_mem _ hne, fun j h => Finset.min'_le _ j h⟩
  have h0 := (Finset.mem_filter.1 hi0).2
  refine ⟨i0, h0, fun j hj hl => hmin j (Finset.mem_filter.2 ⟨mem_univ _, hj, hl⟩), ?_⟩
  have hle : i0 ≤ i1 := hmin i1 (Finset.mem_filter.2 ⟨mem_univ _,
    ⟨hri1, hlog1.trans hlev1.symm⟩, hlev1⟩)
  have hs := rootDigit_spec (R := R) hr h0.1.1
  rw [h0.2] at hs
  have := he hle
  omega

theorem reducedExponent_add_mul (hp : 2 ≤ p) {q a : ℕ} (hq : 0 < q) (ha : q ≤ a) (h : ℕ) :
    reducedExponent p q (a + h * ((p - 1) * q)) = reducedExponent p q a := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hW : p * q = (p - 1) * q + q := by
      rw [← Nat.succ_mul]
      congr 1
      omega
    have hle : (p - 1) * q ≤ (h + 1) * ((p - 1) * q) := Nat.le_mul_of_pos_left _ (by omega)
    rw [← ih, ← reducedExponent_sub hp hq (a := a + (h + 1) * ((p - 1) * q)) (by omega),
      add_mul, one_mul, ← add_assoc, Nat.add_sub_cancel]

theorem eq_of_reducedExponent_eq {q a b : ℕ} (h : reducedExponent p q a = b) (hb : b < q) :
    a = b := by
  rw [reducedExponent] at h
  split_ifs at h with ha
  · exact h
  · omega

theorem le_of_reducedExponent_eq {q a b : ℕ} (h : reducedExponent p q a = b) (hb : b < p * q) :
    b ≤ a := by
  rw [reducedExponent] at h
  split_ifs at h with ha <;> omega

theorem lt_mul_pow_rootDigit (hp : p.Prime) (hr : r ∈ binomialIndices p e) (hR : 1 ≤ R)
    {i : Fin n} (hi : 0 < r i) : r i < p * p ^ rootDigit p e r R i := by
  rw [← pow_succ']
  exact (rootLiftData_admissible hp hr hR).digit_lt i hi

theorem reducedExponent_leadingExponent (hp : p.Prime) (hr : r ∈ binomialIndices p e)
    (hR : 1 ≤ R) {i : Fin n} (hi : 0 < r i) :
    reducedExponent p (p ^ rootDigit p e r R i) (leadingExponent p e r R i) = r i := by
  have hlt := lt_mul_pow_rootDigit hp hr hR hi
  rw [leadingExponent]
  split_ifs with hlead
  · have hq : p ^ rootDigit p e r R i ≤ r i := by
      rw [← hlead.1.2]
      exact Nat.pow_log_le_self p hi.ne'
    rw [liftWeight, reducedExponent_add_mul hp.two_le (pow_pos hp.pos _) hq,
      reducedExponent_of_lt hlt]
  · rw [add_zero, reducedExponent_of_lt hlt]

theorem sum_coordsAtDigit_leadingExponent (he : Monotone e) (hr : r ∈ binomialIndices p e)
    (ℓ : ℕ) :
    ∑ i ∈ (rootLiftData p e r R).coordsAtDigit r ℓ, leadingExponent p e r R i =
      ∑ i ∈ (rootLiftData p e r R).coordsAtDigit r ℓ, r i +
        rootLiftCount p e r R ℓ * liftWeight p ℓ := by
  have hmem : ∀ i ∈ (rootLiftData p e r R).coordsAtDigit r ℓ, rootDigit p e r R i = ℓ :=
    fun i hi => ((LiftData.mem_coordsAtDigit _).1 hi).2
  simp only [leadingExponent]
  rw [Finset.sum_add_distrib]
  congr 1
  rcases Nat.eq_zero_or_pos (rootLiftCount p e r R ℓ) with h0 | hpos
  · rw [h0, zero_mul]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [hmem i hi, h0, zero_mul, ite_self]
  · obtain ⟨i0, h0, hmin, -⟩ := exists_leastCoordOfDigit (R := R) he hr hpos
    have hterm : ∀ i ∈ (rootLiftData p e r R).coordsAtDigit r ℓ,
        (if IsLeastCoordOfDigit p e r R i then
          rootLiftCount p e r R (rootDigit p e r R i) * liftWeight p (rootDigit p e r R i)
          else 0) = if i = i0 then rootLiftCount p e r R ℓ * liftWeight p ℓ else 0 := by
      intro i hi
      rw [hmem i hi]
      exact if_congr (isLeastCoordOfDigit_iff h0 hmin (hmem i hi)) rfl rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left]
    exact (LiftData.mem_coordsAtDigit _).2 ⟨h0.1.1, h0.2⟩

theorem leadingExponent_eq_zero {i : Fin n} (hi : r i = 0) : leadingExponent p e r R i = 0 := by
  rw [leadingExponent, ite_eq_right (show ¬ IsLeastCoordOfDigit p e r R i from fun h => by
    have := h.1.1
    omega), hi]

theorem leadingExponent_inIndexSet (hp : p.Prime) (he : Monotone e)
    (hr : r ∈ binomialIndices p e) (hR : 1 ≤ R) :
    (rootLiftData p e r R).InIndexSet p r (leadingExponent p e r R) :=
  ⟨fun _ hi => leadingExponent_eq_zero hi,
    fun _ hi => reducedExponent_leadingExponent hp hr hR hi,
    fun ℓ _ => sum_coordsAtDigit_leadingExponent he hr ℓ⟩

theorem LiftData.sum_eq_degree {D : LiftData n} (hD : D.Admissible p e r) {α : Fin n → ℕ}
    (hα : D.InIndexSet p r α) : ∑ i, α i = D.degree p r := by
  rw [sum_eq_sum_coordSupport α hα.1, ← LiftData.sum_fiberwise_coordsAtDigit hD, LiftData.degree,
    sum_eq_sum_coordSupport (r := r) r (fun _ h => h), ← LiftData.sum_fiberwise_coordsAtDigit hD,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ℓ hℓ => hα.2.2 ℓ (Finset.mem_range.1 hℓ)

end B0103
