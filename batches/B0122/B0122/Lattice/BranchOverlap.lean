module

public import B0122.Lattice.LabelSites
public import B0122.States.MarkedNorm

@[expose] public section

namespace B0122

open B0077 hiding ampliation
open Matrix

variable {L N : ℕ}

def lowerBond (L : ℕ) (y : Site) : Prop := y.2 = 45 * (L : ℤ)

def upperBond (L nA nC : ℕ) (y : Site) : Prop :=
  y.2 = 55 * (L : ℤ) - 1 ∧ ((45 * (L : ℤ) ≤ y.1 ∧ y.1 < 45 * L + nA) ∨
    (50 * (L : ℤ) ≤ y.1 ∧ y.1 < 50 * L + nC))

instance (L : ℕ) : DecidablePred (lowerBond L) := fun _ => by
  unfold lowerBond
  infer_instance

instance (L nA nC : ℕ) : DecidablePred (upperBond L nA nC) := fun _ => by
  unfold upperBond
  infer_instance

theorem pairedSite_row {x : Qubit (2 * N) (box L)} (hx : IsBondQubit L N x) :
    (pairedSite L x.1.1).2 = 55 * (L : ℤ) ∨ (pairedSite L x.1.1).2 = 45 * (L : ℤ) - 1 := by
  have hL : (1 : ℤ) ≤ L := by exact_mod_cast one_le_of_mem_box x.1.2
  unfold pairedSite
  rcases hx.2 with h | h
  · rw [ite_eq_left h]
    left
    have := h.1
    dsimp only
    omega
  · have h' : ¬ IsTopInner L x.1.1 := by
      unfold IsTopInner IsBottomInner at *
      omega
    rw [ite_eq_right h']
    right
    have := h.1
    dsimp only
    omega

theorem notMem_regions_of_row (hL : 1 ≤ L) {y : Site}
    (hy : y.2 = 55 * (L : ℤ) ∨ y.2 = 45 * (L : ℤ) - 1) :
    y ∉ leftHalf L ∧ y ∉ lowerRightQuarter L ∧ y ∉ upperRightQuarter L ∧
      y ≠ leftEdgeNeighbour L := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [mem_leftHalf_iff] at h
    omega
  · rw [mem_lowerRightQuarter_iff] at h
    omega
  · rw [mem_upperRightQuarter_iff] at h
    omega
  · rw [h, leftEdgeNeighbour_eq] at hy
    dsimp only at hy
    have hL' : (1 : ℤ) ≤ L := by exact_mod_cast hL
    omega

theorem paired_notMem {x : Qubit (2 * N) (box L)} (hx : IsBondQubit L N x) :
    pairedSite L x.1.1 ∉ leftHalf L ∪ lowerRightQuarter L ∧
      pairedSite L x.1.1 ∉ lowerRightQuarter L ∪ upperRightQuarter L ∧
      pairedSite L x.1.1 ∉ insert (leftEdgeNeighbour L) (leftHalf L) ∪ lowerRightQuarter L := by
  obtain ⟨h1, h2, h3, h4⟩ :=
    notMem_regions_of_row (one_le_of_mem_box x.1.2) (pairedSite_row hx)
  simp only [Finset.mem_union, Finset.mem_insert]
  tauto

theorem card_bondRow (hN : 1 ≤ N) {x₀ y₀ : ℤ} {n : ℕ}
    (hmem : ∀ t : ℕ, t < n → (x₀ + t, y₀) ∈ box L) (S : Finset (Qubit (2 * N) (box L)))
    (hS : ∀ q, q ∈ S ↔ (q.2 : ℕ) = 0 ∧ q.1.1.2 = y₀ ∧ x₀ ≤ q.1.1.1 ∧ q.1.1.1 < x₀ + n) :
    S.card = n := by
  rw [← Finset.card_range n]
  symm
  refine Finset.card_bij (fun t ht => ((⟨(x₀ + t, y₀), hmem t (Finset.mem_range.1 ht)⟩,
    ⟨0, by omega⟩) : Qubit (2 * N) (box L))) (fun t ht => ?_) (fun t ht t' ht' h => ?_)
    (fun q hq => ?_)
  · have := Finset.mem_range.1 ht
    rw [hS]
    refine ⟨rfl, rfl, ?_, ?_⟩ <;> dsimp only <;> omega
  · have := congrArg (fun q : Qubit (2 * N) (box L) => q.1.1.1) h
    dsimp only at this
    omega
  · obtain ⟨h0, h1, h2, h3⟩ := (hS q).1 hq
    obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ q.1.1.1 - x₀ by omega)
    refine ⟨t, Finset.mem_range.2 (by omega), ?_⟩
    refine Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) (Fin.ext ?_)
    · dsimp only
      omega
    · exact h1.symm
    · exact h0.symm

theorem mem_lowerBonds_iff (q : Qubit (2 * N) (box L)) :
    (IsBondQubit L N q ∧ lowerBond L q.1.1) ↔
      (q.2 : ℕ) = 0 ∧ q.1.1.2 = 45 * (L : ℤ) ∧ 50 * (L : ℤ) ≤ q.1.1.1 ∧
        q.1.1.1 < 50 * L + L := by
  have hL : (1 : ℤ) ≤ L := by exact_mod_cast one_le_of_mem_box q.1.2
  unfold IsBondQubit IsTopInner IsBottomInner lowerBond
  omega

theorem card_lowerBonds (hN : 1 ≤ N) (hL : 1 ≤ L) :
    (Finset.univ.filter fun q : Qubit (2 * N) (box L) =>
      IsBondQubit L N q ∧ lowerBond L q.1.1).card = L := by
  have hL' : (1 : ℤ) ≤ L := by exact_mod_cast hL
  refine card_bondRow hN (x₀ := 50 * (L : ℤ)) (y₀ := 45 * (L : ℤ)) (fun t ht => ?_) _
    (fun q => ?_)
  · have : (t : ℤ) < L := by exact_mod_cast ht
    rw [mem_box_iff]
    dsimp only
    omega
  · rw [Finset.mem_filter, mem_lowerBonds_iff]
    simp

theorem mem_upperBonds_iff {nA nC : ℕ} (hA : nA ≤ L) (hC : nC ≤ L)
    (q : Qubit (2 * N) (box L)) :
    (IsBondQubit L N q ∧ upperBond L nA nC q.1.1) ↔
      (q.2 : ℕ) = 0 ∧ q.1.1.2 = 55 * (L : ℤ) - 1 ∧
        ((45 * (L : ℤ) ≤ q.1.1.1 ∧ q.1.1.1 < 45 * L + nA) ∨
          (50 * (L : ℤ) ≤ q.1.1.1 ∧ q.1.1.1 < 50 * L + nC)) := by
  have hL : (1 : ℤ) ≤ L := by exact_mod_cast one_le_of_mem_box q.1.2
  have hA' : (nA : ℤ) ≤ L := by exact_mod_cast hA
  have hC' : (nC : ℤ) ≤ L := by exact_mod_cast hC
  unfold IsBondQubit IsTopInner IsBottomInner upperBond
  omega

theorem card_upperBonds_left (hN : 1 ≤ N) (hL : 1 ≤ L) {nA nC : ℕ} (hA : nA ≤ L)
    (hC : nC ≤ L) :
    ((Finset.univ.filter fun q : Qubit (2 * N) (box L) =>
      IsBondQubit L N q ∧ upperBond L nA nC q.1.1).filter
        fun q => q.1.1.1 < 50 * (L : ℤ)).card = nA := by
  have hL' : (1 : ℤ) ≤ L := by exact_mod_cast hL
  have hA' : (nA : ℤ) ≤ L := by exact_mod_cast hA
  refine card_bondRow hN (x₀ := 45 * (L : ℤ)) (y₀ := 55 * (L : ℤ) - 1) (fun t ht => ?_) _
    (fun q => ?_)
  · have : (t : ℤ) < nA := by exact_mod_cast ht
    rw [mem_box_iff]
    dsimp only
    omega
  · rw [Finset.mem_filter, Finset.mem_filter, mem_upperBonds_iff hA hC]
    simp only [Finset.mem_univ, true_and]
    omega

theorem card_upperBonds_right (hN : 1 ≤ N) (hL : 1 ≤ L) {nA nC : ℕ} (hA : nA ≤ L)
    (hC : nC ≤ L) :
    ((Finset.univ.filter fun q : Qubit (2 * N) (box L) =>
      IsBondQubit L N q ∧ upperBond L nA nC q.1.1).filter
        fun q => ¬ q.1.1.1 < 50 * (L : ℤ)).card = nC := by
  have hL' : (1 : ℤ) ≤ L := by exact_mod_cast hL
  have hC' : (nC : ℤ) ≤ L := by exact_mod_cast hC
  refine card_bondRow hN (x₀ := 50 * (L : ℤ)) (y₀ := 55 * (L : ℤ) - 1) (fun t ht => ?_) _
    (fun q => ?_)
  · have : (t : ℤ) < nC := by exact_mod_cast ht
    rw [mem_box_iff]
    dsimp only
    omega
  · rw [Finset.mem_filter, Finset.mem_filter, mem_upperBonds_iff hA hC]
    simp only [Finset.mem_univ, true_and]
    omega

noncomputable def bondWeight (X Y : Finset Site) (a b : ℝ) (y : Site) : ℂ :=
  (((if y ∈ X then (1 / 2 : ℝ) else 1) ^ a * (if y ∈ Y then (1 / 2 : ℝ) else 1) ^ b : ℝ) : ℂ)

theorem prod_bondWeight_lower (hN : 1 ≤ N) (hL : 1 ≤ L) {X Y : Finset Site}
    (hXY : ∀ y, IsBottomInner L y → y ∈ X ∧ y ∈ Y) (a b : ℝ) :
    ∏ x ∈ Finset.univ.filter (fun q : Qubit (2 * N) (box L) =>
        IsBondQubit L N q ∧ lowerBond L q.1.1), bondWeight X Y a b x.1.1 =
      ((((1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ b) ^ L : ℝ) : ℂ) := by
  rw [Finset.prod_congr rfl (g := fun _ => ((((1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ b : ℝ) : ℂ)))
    (fun x hx => ?_), Finset.prod_const, card_lowerBonds hN hL, Complex.ofReal_pow]
  have hb := (Finset.mem_filter.1 hx).2
  have hbi : IsBottomInner L x.1.1 := by
    rcases hb.1.2 with h | h
    · exfalso
      have := hb.2
      unfold IsTopInner lowerBond at *
      omega
    · exact h
  obtain ⟨hX, hY⟩ := hXY _ hbi
  rw [bondWeight, ite_eq_left hX, ite_eq_left hY]

theorem prod_bondWeight_upper (hN : 1 ≤ N) (hL : 1 ≤ L) {nA nC : ℕ} (hA : nA ≤ L)
    (hC : nC ≤ L) {X Y : Finset Site}
    (hXA : ∀ y, IsTopInner L y → y.1 < 50 * (L : ℤ) → y ∈ X ∧ y ∉ Y)
    (hXC : ∀ y, IsTopInner L y → ¬ y.1 < 50 * (L : ℤ) → y ∉ X ∧ y ∈ Y) (a b : ℝ) :
    ∏ x ∈ Finset.univ.filter (fun q : Qubit (2 * N) (box L) =>
        IsBondQubit L N q ∧ upperBond L nA nC q.1.1), bondWeight X Y a b x.1.1 =
      (((1 / 2 : ℝ) ^ a) ^ nA * ((1 / 2 : ℝ) ^ b) ^ nC : ℝ) := by
  have htop : ∀ x : Qubit (2 * N) (box L), IsBondQubit L N x ∧ upperBond L nA nC x.1.1 →
      IsTopInner L x.1.1 := by
    intro x hb
    rcases hb.1.2 with h | h
    · exact h
    · exfalso
      have := hb.2
      have := one_le_of_mem_box x.1.2
      unfold IsBottomInner upperBond at *
      omega
  have h1 : ∏ x ∈ (Finset.univ.filter fun q : Qubit (2 * N) (box L) =>
      IsBondQubit L N q ∧ upperBond L nA nC q.1.1).filter (fun q => q.1.1.1 < 50 * (L : ℤ)),
      bondWeight X Y a b x.1.1 = ((((1 / 2 : ℝ) ^ a) ^ nA : ℝ) : ℂ) := by
    rw [Finset.prod_congr rfl (g := fun _ => ((((1 / 2 : ℝ) ^ a : ℝ) : ℂ))) (fun x hx => ?_),
      Finset.prod_const, card_upperBonds_left hN hL hA hC, Complex.ofReal_pow]
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
    obtain ⟨hX, hY⟩ := hXA _ (htop x (Finset.mem_filter.1 hx1).2) hx2
    rw [bondWeight, ite_eq_left hX, ite_eq_right hY, Real.one_rpow, mul_one]
  have h2 : ∏ x ∈ (Finset.univ.filter fun q : Qubit (2 * N) (box L) =>
      IsBondQubit L N q ∧ upperBond L nA nC q.1.1).filter (fun q => ¬ q.1.1.1 < 50 * (L : ℤ)),
      bondWeight X Y a b x.1.1 = ((((1 / 2 : ℝ) ^ b) ^ nC : ℝ) : ℂ) := by
    rw [Finset.prod_congr rfl (g := fun _ => ((((1 / 2 : ℝ) ^ b : ℝ) : ℂ))) (fun x hx => ?_),
      Finset.prod_const, card_upperBonds_right hN hL hA hC, Complex.ofReal_pow]
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
    obtain ⟨hX, hY⟩ := hXC _ (htop x (Finset.mem_filter.1 hx1).2) hx2
    rw [bondWeight, ite_eq_right hX, ite_eq_left hY, Real.one_rpow, one_mul]
  rw [← Finset.prod_filter_mul_prod_filter_not _ (fun q => q.1.1.1 < 50 * (L : ℤ)), h1, h2,
    Complex.ofReal_mul]

theorem replicaOverlap_latticeVector_eq (_hN : 1 ≤ N) (hL : 1 ≤ L) (bond : Site → Prop)
    [DecidablePred bond] (p : Qubit (2 * N) (box L) → Fin 2) (F : (Fin 6 → Fin 2) → ℂ)
    (X Y : Finset Site)
    (hpaired : ∀ x : Qubit (2 * N) (box L), IsBondQubit L N x →
      pairedSite L x.1.1 ∉ X ∧ pairedSite L x.1.1 ∉ Y)
    (SX SY : Finset (Fin 6)) (hSX : Finset.univ.filter (fun m => copySite L m ∈ X) = SX)
    (hSY : Finset.univ.filter (fun m => copySite L m ∈ Y) = SY) (a b : ℝ) :
    replicaOverlap (latticeVector L N bond p F) (qubitsOn (2 * N) (box L) X)
        (qubitsOn (2 * N) (box L) Y) a b =
      (∏ x ∈ Finset.univ.filter (fun x => IsBondQubit L N x ∧ bond x.1.1),
        bondWeight X Y a b x.1.1) * replicaOverlap F SX SY a b ^ N := by
  rw [replicaOverlap_latticeVector_qubitsOn bond p F X Y (fun x hx _ => hpaired x hx) a b,
    card_filter_isSiteQubit hL, hSX, hSY]
  rfl

theorem copySite_filter_AB (hL : 1 ≤ L) :
    Finset.univ.filter (fun m => copySite L m ∈ leftHalf L ∪ lowerRightQuarter L) =
      ({0, 2, 3} : Finset (Fin 6)) := by
  have hL' : (1 : ℤ) ≤ L := by exact_mod_cast hL
  ext m
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, mem_leftHalf_iff,
    mem_lowerRightQuarter_iff, mem_box_iff, Finset.mem_insert, Finset.mem_singleton]
  fin_cases m <;> simp [copySite] <;> omega

theorem copySite_filter_BC (hL : 1 ≤ L) :
    Finset.univ.filter (fun m => copySite L m ∈ lowerRightQuarter L ∪ upperRightQuarter L) =
      ({1, 3, 4} : Finset (Fin 6)) := by
  have hL' : (1 : ℤ) ≤ L := by exact_mod_cast hL
  ext m
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
    mem_upperRightQuarter_iff, mem_lowerRightQuarter_iff, mem_box_iff, Finset.mem_insert,
    Finset.mem_singleton]
  fin_cases m <;> simp [copySite] <;> omega

theorem copySite_filter_PAB (hL : 1 ≤ L) :
    Finset.univ.filter (fun m => copySite L m ∈
      insert (leftEdgeNeighbour L) (leftHalf L) ∪ lowerRightQuarter L) =
      ({0, 2, 3, 5} : Finset (Fin 6)) := by
  have hL' : (1 : ℤ) ≤ L := by exact_mod_cast hL
  ext m
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_insert,
    mem_leftHalf_iff, mem_lowerRightQuarter_iff, mem_box_iff, Finset.mem_singleton,
    leftEdgeNeighbour_eq]
  fin_cases m <;> simp [copySite, Prod.ext_iff] <;> omega

theorem bottomInner_mem (hL : 1 ≤ L) {y : Site} (hy : IsBottomInner L y) :
    y ∈ lowerRightQuarter L := by
  have hL' : (1 : ℤ) ≤ L := by exact_mod_cast hL
  unfold IsBottomInner at hy
  rw [mem_lowerRightQuarter_iff, mem_box_iff]
  omega

theorem topInner_left_mem (hL : 1 ≤ L) {y : Site} (hy : IsTopInner L y)
    (h : y.1 < 50 * (L : ℤ)) : y ∈ leftHalf L := by
  have hL' : (1 : ℤ) ≤ L := by exact_mod_cast hL
  unfold IsTopInner at hy
  rw [mem_leftHalf_iff, mem_box_iff]
  omega

theorem topInner_right_mem (hL : 1 ≤ L) {y : Site} (hy : IsTopInner L y)
    (h : ¬ y.1 < 50 * (L : ℤ)) : y ∈ upperRightQuarter L := by
  have hL' : (1 : ℤ) ≤ L := by exact_mod_cast hL
  unfold IsTopInner at hy
  rw [mem_upperRightQuarter_iff, mem_box_iff]
  omega

theorem notMem_lowerRightQuarter_of_topInner {y : Site} (hy : IsTopInner L y) :
    y ∉ lowerRightQuarter L := by
  unfold IsTopInner at hy
  rw [mem_lowerRightQuarter_iff]
  omega

theorem notMem_leftHalf_of_ge {y : Site} (h : ¬ y.1 < 50 * (L : ℤ)) : y ∉ leftHalf L := by
  rw [mem_leftHalf_iff]
  omega

theorem notMem_upperRightQuarter_of_lt {y : Site} (h : y.1 < 50 * (L : ℤ)) :
    y ∉ upperRightQuarter L := by
  rw [mem_upperRightQuarter_iff]
  omega

theorem ne_leftEdgeNeighbour_of_topInner (hL : 1 ≤ L) {y : Site} (hy : IsTopInner L y) :
    y ≠ leftEdgeNeighbour L := by
  have hL' : (1 : ℤ) ≤ L := by exact_mod_cast hL
  rintro rfl
  unfold IsTopInner at hy
  rw [leftEdgeNeighbour_eq] at hy
  dsimp only at hy
  omega

noncomputable def referenceVector (L N : ℕ) : Configuration (2 * N) (box L) → ℂ :=
  latticeVector L N (lowerBond L) (fun _ => 0) (basisVector 0)

noncomputable def branchVector (L N nA nC j : ℕ) (s : ℝ) (σ : Bool) :
    Configuration (2 * N) (box L) → ℂ :=
  latticeVector L N (upperBond L nA nC) (labelPattern L N j) (markedCubeRootVector s σ)

theorem bottomInner_regions (hL : 1 ≤ L) (y : Site) (hy : IsBottomInner L y) :
    (y ∈ leftHalf L ∪ lowerRightQuarter L ∧ y ∈ lowerRightQuarter L ∪ upperRightQuarter L) ∧
      y ∈ insert (leftEdgeNeighbour L) (leftHalf L) ∪ lowerRightQuarter L := by
  have h := bottomInner_mem hL hy
  simp only [Finset.mem_union, Finset.mem_insert]
  tauto

theorem replicaOverlap_referenceVector (hN : 1 ≤ N) (hL : 1 ≤ L) (a b : ℝ) :
    replicaOverlap (referenceVector L N)
        (qubitsOn (2 * N) (box L) (leftHalf L ∪ lowerRightQuarter L))
        (qubitsOn (2 * N) (box L) (lowerRightQuarter L ∪ upperRightQuarter L)) a b =
      ((((1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ b) ^ L : ℝ) : ℂ) := by
  rw [referenceVector, replicaOverlap_latticeVector_eq hN hL _ _ _ _ _
    (fun x hx => ⟨(paired_notMem hx).1, (paired_notMem hx).2.1⟩) _ _ (copySite_filter_AB hL)
    (copySite_filter_BC hL), prod_bondWeight_lower hN hL (fun y hy => (bottomInner_regions hL y
      hy).1), replicaOverlap_basisVector, one_pow, mul_one]

theorem replicaOverlap_referenceVector_edge (hN : 1 ≤ N) (hL : 1 ≤ L) (a b : ℝ) :
    replicaOverlap (referenceVector L N)
        (qubitsOn (2 * N) (box L) (insert (leftEdgeNeighbour L) (leftHalf L) ∪
          lowerRightQuarter L))
        (qubitsOn (2 * N) (box L) (lowerRightQuarter L ∪ upperRightQuarter L)) a b =
      ((((1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ b) ^ L : ℝ) : ℂ) := by
  rw [referenceVector, replicaOverlap_latticeVector_eq hN hL _ _ _ _ _
    (fun x hx => ⟨(paired_notMem hx).2.2, (paired_notMem hx).2.1⟩) _ _
    (copySite_filter_PAB hL) (copySite_filter_BC hL),
    prod_bondWeight_lower hN hL (fun y hy => ⟨(bottomInner_regions hL y hy).2,
      (bottomInner_regions hL y hy).1.2⟩), replicaOverlap_basisVector, one_pow, mul_one]

theorem topInner_regions_left (hL : 1 ≤ L) (y : Site) (hy : IsTopInner L y)
    (h : y.1 < 50 * (L : ℤ)) :
    (y ∈ leftHalf L ∪ lowerRightQuarter L ∧ y ∉ lowerRightQuarter L ∪ upperRightQuarter L) ∧
      y ∈ insert (leftEdgeNeighbour L) (leftHalf L) ∪ lowerRightQuarter L := by
  have h1 := topInner_left_mem hL hy h
  have h2 := notMem_lowerRightQuarter_of_topInner hy
  have h3 := notMem_upperRightQuarter_of_lt h
  simp only [Finset.mem_union, Finset.mem_insert]
  tauto

theorem topInner_regions_right (hL : 1 ≤ L) (y : Site) (hy : IsTopInner L y)
    (h : ¬ y.1 < 50 * (L : ℤ)) :
    (y ∉ leftHalf L ∪ lowerRightQuarter L ∧ y ∈ lowerRightQuarter L ∪ upperRightQuarter L) ∧
      y ∉ insert (leftEdgeNeighbour L) (leftHalf L) ∪ lowerRightQuarter L := by
  have h1 := topInner_right_mem hL hy h
  have h2 := notMem_lowerRightQuarter_of_topInner hy
  have h3 := notMem_leftHalf_of_ge h
  have h4 := ne_leftEdgeNeighbour_of_topInner hL hy
  simp only [Finset.mem_union, Finset.mem_insert]
  tauto

theorem replicaOverlap_branchVector (hN : 1 ≤ N) (hL : 1 ≤ L) {nA nC : ℕ} (hA : nA ≤ L)
    (hC : nC ≤ L) (j : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (σ : Bool) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) :
    replicaOverlap (branchVector L N nA nC j s σ)
        (qubitsOn (2 * N) (box L) (leftHalf L ∪ lowerRightQuarter L))
        (qubitsOn (2 * N) (box L) (lowerRightQuarter L ∪ upperRightQuarter L)) a b =
      (((1 / 2 : ℝ) ^ a) ^ nA * ((1 / 2 : ℝ) ^ b) ^ nC : ℝ) * markedOverlap a b s σ ^ N := by
  rw [branchVector, replicaOverlap_latticeVector_eq hN hL _ _ _ _ _
    (fun x hx => ⟨(paired_notMem hx).1, (paired_notMem hx).2.1⟩) _ _ (copySite_filter_AB hL)
    (copySite_filter_BC hL), prod_bondWeight_upper hN hL hA hC
      (fun y hy h => (topInner_regions_left hL y hy h).1)
      (fun y hy h => (topInner_regions_right hL y hy h).1),
    replicaOverlap_markedCubeRootVector hs0 hs1 σ ha hb]

theorem replicaOverlap_branchVector_edge (hN : 1 ≤ N) (hL : 1 ≤ L) {nA nC : ℕ} (hA : nA ≤ L)
    (hC : nC ≤ L) (j : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (σ : Bool) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) :
    replicaOverlap (branchVector L N nA nC j s σ)
        (qubitsOn (2 * N) (box L) (insert (leftEdgeNeighbour L) (leftHalf L) ∪
          lowerRightQuarter L))
        (qubitsOn (2 * N) (box L) (lowerRightQuarter L ∪ upperRightQuarter L)) a b =
      (((((1 / 2 : ℝ) ^ a) ^ nA * ((1 / 2 : ℝ) ^ b) ^ nC) *
        ((1 - s) ^ (1 + a + b) + s ^ (1 + a + b) *
          ((1 / 2 : ℝ) ^ a * (((1 / 2 : ℝ) ^ b + (1 / 6 : ℝ) ^ b) / 2))) ^ N : ℝ) : ℂ) := by
  rw [branchVector, replicaOverlap_latticeVector_eq hN hL _ _ _ _ _
    (fun x hx => ⟨(paired_notMem hx).2.2, (paired_notMem hx).2.1⟩) _ _
    (copySite_filter_PAB hL) (copySite_filter_BC hL), prod_bondWeight_upper hN hL hA hC
      (fun y hy h => ⟨(topInner_regions_left hL y hy h).2, (topInner_regions_left hL y hy h).1.2⟩)
      (fun y hy h => ⟨(topInner_regions_right hL y hy h).2,
        (topInner_regions_right hL y hy h).1.2⟩),
    replicaOverlap_markedCubeRootVector_zeroTwoThreeFive hs0 hs1 σ ha hb]
  push_cast
  ring

theorem star_dotProduct_latticeVector (bond : Site → Prop) [DecidablePred bond]
    (p : Qubit (2 * N) (box L) → Fin 2) {F : (Fin 6 → Fin 2) → ℂ} (hF : star F ⬝ᵥ F = 1) :
    star (latticeVector L N bond p F) ⬝ᵥ latticeVector L N bond p F = 1 := by
  rw [show latticeVector L N bond p F = fun c => ∏ x, latticeFactor L N bond p F x c from rfl,
    star_dotProduct_prod_of_dependsOnBlocks
    (dependsOnBlocks_latticeFactor bond p F)]
  refine Finset.prod_eq_one fun x _ => ?_
  by_cases hb : IsBondQubit L N x ∧ bond x.1.1
  · rw [blockFactor_latticeFactor_of_bond bond p F hb, star_dotProduct_self_eq,
      sum_norm_sq_bellVector (bond_ne hb.1) (bond_cover hb.1), Complex.ofReal_one]
  by_cases hd : IsSiteQubit L N x
  · rw [star_dotProduct_blockFactor_eq (copyEquiv hd) F (latticeFactor_of_site bond p F hd), hF]
  · rw [blockFactor_latticeFactor_of_basis bond p F hb hd, star_basisVector_dotProduct]

theorem star_dotProduct_referenceVector :
    star (referenceVector L N) ⬝ᵥ referenceVector L N = 1 := by
  unfold referenceVector
  exact star_dotProduct_latticeVector (lowerBond L) (fun _ => 0) (star_basisVector_dotProduct 0)

theorem star_dotProduct_branchVector (nA nC j : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (σ : Bool) : star (branchVector L N nA nC j s σ) ⬝ᵥ branchVector L N nA nC j s σ = 1 := by
  unfold branchVector
  exact star_dotProduct_latticeVector (upperBond L nA nC) (labelPattern L N j)
    (star_markedCubeRootVector_dotProduct hs0 hs1 σ)

end B0122
