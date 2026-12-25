module

public import B0122.Lattice.BranchOverlap
public import B0122.States.LabelSum
public import B0122.Analysis.BranchEstimates

@[expose] public section

namespace B0122

open B0077 hiding ampliation
open Matrix

variable {L N : ℕ}

noncomputable def bondCountA (κ : ℝ) (L : ℕ) (g : ℝ × ℝ) : ℕ := ⌊L * leftBondFraction κ g⌋₊

noncomputable def bondCountC (κ : ℝ) (L : ℕ) (g : ℝ × ℝ) : ℕ := ⌊L * rightBondFraction κ g⌋₊

noncomputable def branchWeight (κ : ℝ) (L : ℕ) (g : ℝ × ℝ) : ℝ :=
  (2 : ℝ) ^ (-(L * weightExponent κ g))

noncomputable def gridBranch (L N : ℕ) (κ : ℝ) (G : Finset (ℝ × ℝ)) (s : ℝ × ℝ → ℝ)
    (σ : ℝ × ℝ → Bool) (j : Fin G.card) : Configuration (2 * N) (box L) → ℂ :=
  branchVector L N (bondCountA κ L (G.equivFin.symm j)) (bondCountC κ L (G.equivFin.symm j)) j
    (s (G.equivFin.symm j)) (σ (G.equivFin.symm j))

noncomputable def tailVector (L N : ℕ) (κ : ℝ) (G : Finset (ℝ × ℝ)) (s : ℝ × ℝ → ℝ)
    (σ : ℝ × ℝ → Bool) : Configuration (2 * N) (box L) → ℂ :=
  ∑ j : Fin G.card, ((Real.sqrt (branchWeight κ L (G.equivFin.symm j)) : ℝ) : ℂ) •
    gridBranch L N κ G s σ j

noncomputable def superposedVector (L N : ℕ) (κ : ℝ) (G : Finset (ℝ × ℝ)) (s : ℝ × ℝ → ℝ)
    (σ : ℝ × ℝ → Bool) : Configuration (2 * N) (box L) → ℂ :=
  ((Real.sqrt (1 - branchTotal κ L G) : ℝ) : ℂ) • referenceVector L N + tailVector L N κ G s σ

theorem branchWeight_pos (κ : ℝ) (L : ℕ) (g : ℝ × ℝ) : 0 < branchWeight κ L g :=
  Real.rpow_pos_of_pos two_pos _

theorem branchTotal_eq_sum (κ : ℝ) (L : ℕ) (G : Finset (ℝ × ℝ)) :
    branchTotal κ L G = ∑ j : Fin G.card, branchWeight κ L (G.equivFin.symm j) := by
  rw [branchTotal, ← Finset.sum_coe_sort G]
  exact (G.equivFin.symm.sum_comp (fun g => branchWeight κ L g)).symm

theorem branchTotal_nonneg (κ : ℝ) (L : ℕ) (G : Finset (ℝ × ℝ)) : 0 ≤ branchTotal κ L G :=
  Finset.sum_nonneg fun g _ => (branchWeight_pos κ L g).le

theorem bondCountA_le {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) {g : ℝ × ℝ} (h1 : 0 ≤ g.1)
    (h2 : 0 ≤ g.2) : bondCountA κ L g ≤ L := by
  refine Nat.floor_le_of_le ?_
  have hf : leftBondFraction κ g ≤ 1 := by
    have := projective_nonneg h1 h2
    unfold leftBondFraction
    nlinarith
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  nlinarith

theorem bondCountC_le {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) {g : ℝ × ℝ} (h1 : 0 ≤ g.1)
    (h2 : 0 ≤ g.2) : bondCountC κ L g ≤ L := by
  refine Nat.floor_le_of_le ?_
  have hf : rightBondFraction κ g ≤ 1 := by
    have := projective_nonneg h2 h1
    unfold rightBondFraction
    rw [show 1 + g.1 + g.2 = 1 + g.2 + g.1 by ring]
    nlinarith
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  nlinarith

section LabelSites

variable {M : ℕ}

theorem labelA_congr_mem (hM : M ≤ L) {X : Finset Site} (hX : leftHalf L ⊆ X)
    (c c' : Configuration (2 * N) (box L))
    (h : ∀ q, q ∈ qubitsOn (2 * N) (box L) X → c q = c' q) :
    evalSites (fun j : Fin M => labelSiteA L j) c =
      evalSites (fun j : Fin M => labelSiteA L j) c' :=
  evalSites_congr_of_mem (fun j => hX (labelSiteA_mem_leftHalf (by have := j.2; omega)
    (by have := j.2; omega))) c c' h

theorem labelA_congr_notMem (c c' : Configuration (2 * N) (box L))
    (h : ∀ q, q ∉ qubitsOn (2 * N) (box L) (lowerRightQuarter L ∪ upperRightQuarter L) →
      c q = c' q) :
    evalSites (fun j : Fin M => labelSiteA L j) c =
      evalSites (fun j : Fin M => labelSiteA L j) c' :=
  evalSites_congr_of_notMem (fun j hj => by
    rcases Finset.mem_union.1 hj with h' | h'
    · exact labelSiteA_notMem_lowerRightQuarter _ h'
    · exact labelSiteA_notMem_upperRightQuarter _ h') c c' h

theorem labelC_congr_mem (hM : M ≤ L) (c c' : Configuration (2 * N) (box L))
    (h : ∀ q, q ∈ qubitsOn (2 * N) (box L) (lowerRightQuarter L ∪ upperRightQuarter L) →
      c q = c' q) :
    evalSites (fun j : Fin M => labelSiteC L j) c =
      evalSites (fun j : Fin M => labelSiteC L j) c' :=
  evalSites_congr_of_mem (fun j => Finset.mem_union_right _
    (labelSiteC_mem_upperRightQuarter (by have := j.2; omega) (by have := j.2; omega))) c c' h

theorem labelC_congr_notMem {X : Finset Site}
    (hX : ∀ y ∈ X, y ∈ leftHalf L ∨ y ∈ lowerRightQuarter L ∨ y = leftEdgeNeighbour L)
    (c c' : Configuration (2 * N) (box L))
    (h : ∀ q, q ∉ qubitsOn (2 * N) (box L) X → c q = c' q) :
    evalSites (fun j : Fin M => labelSiteC L j) c =
      evalSites (fun j : Fin M => labelSiteC L j) c' :=
  evalSites_congr_of_notMem (fun j hj => by
    rcases hX _ hj with h' | h' | h'
    · exact labelSiteC_notMem_leftHalf _ h'
    · exact labelSiteC_notMem_lowerRightQuarter _ h'
    · exact labelSiteC_ne_leftEdgeNeighbour _ h') c c' h

end LabelSites

variable {κ : ℝ} {G : Finset (ℝ × ℝ)} {s : ℝ × ℝ → ℝ} {σ : ℝ × ℝ → Bool}

theorem smul_ne_zero_apply {z : ℂ} {v : Configuration (2 * N) (box L) → ℂ}
    {c : Configuration (2 * N) (box L)} (h : (z • v) c ≠ 0) : v c ≠ 0 := by
  intro h'
  apply h
  simp [h']

theorem reference_labels (hN : 1 ≤ N) (hM : G.card ≤ L) (z : ℂ)
    (c : Configuration (2 * N) (box L)) (h : (z • referenceVector L N) c ≠ 0) :
    evalSites (fun j : Fin G.card => labelSiteA L j) c = 0 ∧
      evalSites (fun j : Fin G.card => labelSiteC L j) c = 0 := by
  have hc := smul_ne_zero_apply h
  have hL : ∀ j < L, 1 ≤ L := fun j hj => by omega
  refine ⟨evalSites_labelSite_zero hM hN (labelSiteA L) (fun j hj =>
      ⟨labelSiteA_mem_box (hL j hj) hj, rfl⟩) hc,
    evalSites_labelSite_zero hM hN (labelSiteC L) (fun j hj =>
      ⟨labelSiteC_mem_box (hL j hj) hj, rfl⟩) hc⟩

theorem branch_labels (hN : 1 ≤ N) (hM : G.card ≤ L) (z : ℂ) (j : Fin G.card)
    (c : Configuration (2 * N) (box L)) (h : (z • gridBranch L N κ G s σ j) c ≠ 0) :
    evalSites (fun j : Fin G.card => labelSiteA L j) c = Pi.single j 1 ∧
      evalSites (fun j : Fin G.card => labelSiteC L j) c = Pi.single j 1 := by
  have hc := smul_ne_zero_apply h
  exact ⟨evalSites_labelSiteA_pattern hM hN j hc, evalSites_labelSiteC_pattern hM hN j hc⟩

theorem sqrt_smul_dotProduct {x : ℝ} (hx : 0 ≤ x) {v : Configuration (2 * N) (box L) → ℂ}
    (hv : star v ⬝ᵥ v = 1) :
    star (((Real.sqrt x : ℝ) : ℂ) • v) ⬝ᵥ (((Real.sqrt x : ℝ) : ℂ) • v) = (x : ℂ) := by
  rw [star_smul, smul_dotProduct, dotProduct_smul, hv, smul_eq_mul, smul_eq_mul, mul_one,
    star_ofReal_sqrt_mul_self hx]

theorem replicaOverlap_superposedVector_eq (hN : 1 ≤ N) (hM : G.card ≤ L)
    (hQ : branchTotal κ L G ≤ 1) {X : Finset Site} (hX : leftHalf L ⊆ X)
    (hX' : ∀ y ∈ X, y ∈ leftHalf L ∨ y ∈ lowerRightQuarter L ∨ y = leftEdgeNeighbour L)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    replicaOverlap (superposedVector L N κ G s σ) (qubitsOn (2 * N) (box L) X)
        (qubitsOn (2 * N) (box L) (lowerRightQuarter L ∪ upperRightQuarter L)) a b =
      (((1 - branchTotal κ L G) ^ (1 + a + b) : ℝ) : ℂ) *
          replicaOverlap (referenceVector L N) (qubitsOn (2 * N) (box L) X)
            (qubitsOn (2 * N) (box L) (lowerRightQuarter L ∪ upperRightQuarter L)) a b +
        ∑ j : Fin G.card, ((branchWeight κ L (G.equivFin.symm j) ^ (1 + a + b) : ℝ) : ℂ) *
          replicaOverlap (gridBranch L N κ G s σ j) (qubitsOn (2 * N) (box L) X)
            (qubitsOn (2 * N) (box L) (lowerRightQuarter L ∪ upperRightQuarter L)) a b := by
  have h := replicaOverlap_add_sum
    (R := (((Real.sqrt (1 - branchTotal κ L G) : ℝ) : ℂ) • referenceVector L N))
    (B := fun j : Fin G.card => ((Real.sqrt (branchWeight κ L (G.equivFin.symm j)) : ℝ) : ℂ) •
      gridBranch L N κ G s σ j)
    (rA := evalSites (fun j : Fin G.card => labelSiteA L j))
    (rC := evalSites (fun j : Fin G.card => labelSiteC L j))
    (labelA_congr_mem hM hX) labelA_congr_notMem (labelC_congr_mem hM)
    (labelC_congr_notMem hX') (reference_labels hN hM _)
    (fun j => branch_labels hN hM _ j) ha hb
  rw [superposedVector, tailVector, h, replicaOverlap_smul _ _ _ _ ha hb,
    norm_sq_sqrt_ofReal (x := 1 - branchTotal κ L G) (by linarith), add_right_inj]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [replicaOverlap_smul _ _ _ _ ha hb, norm_sq_sqrt_ofReal (branchWeight_pos κ L _).le]

theorem star_dotProduct_gridBranch (hs : ∀ g ∈ G, s g ∈ Set.Icc (0 : ℝ) 1) (j : Fin G.card) :
    star (gridBranch L N κ G s σ j) ⬝ᵥ gridBranch L N κ G s σ j = 1 :=
  star_dotProduct_branchVector _ _ _ (hs _ (Finset.coe_mem _)).1 (hs _ (Finset.coe_mem _)).2 _

theorem star_superposedVector_dotProduct (hN : 1 ≤ N) (hM : G.card ≤ L)
    (hQ : branchTotal κ L G ≤ 1) (hs : ∀ g ∈ G, s g ∈ Set.Icc (0 : ℝ) 1) :
    star (superposedVector L N κ G s σ) ⬝ᵥ superposedVector L N κ G s σ = 1 := by
  have h := star_add_sum_dotProduct
    (R := (((Real.sqrt (1 - branchTotal κ L G) : ℝ) : ℂ) • referenceVector L N))
    (B := fun j : Fin G.card => ((Real.sqrt (branchWeight κ L (G.equivFin.symm j)) : ℝ) : ℂ) •
      gridBranch L N κ G s σ j)
    (fun c h => (reference_labels hN hM _ c h).1)
    (fun j c h => (branch_labels hN hM _ j c h).1)
  rw [superposedVector, tailVector, h,
    sqrt_smul_dotProduct (by linarith) star_dotProduct_referenceVector,
    Finset.sum_congr rfl fun j _ => sqrt_smul_dotProduct (branchWeight_pos κ L _).le
      (star_dotProduct_gridBranch hs j),
    ← Complex.ofReal_sum, ← branchTotal_eq_sum]
  push_cast
  ring

theorem star_reference_dotProduct_tail (hN : 1 ≤ N) (hM : G.card ≤ L) :
    star (referenceVector L N) ⬝ᵥ tailVector L N κ G s σ = 0 := by
  have h := star_dotProduct_sum_eq_zero (R := (1 : ℂ) • referenceVector L N)
    (B := fun j : Fin G.card => ((Real.sqrt (branchWeight κ L (G.equivFin.symm j)) : ℝ) : ℂ) •
      gridBranch L N κ G s σ j)
    (fun c h => (reference_labels hN hM _ c h).1) (fun j c h => (branch_labels hN hM _ j c h).1)
  rwa [one_smul] at h

theorem star_tail_dotProduct (hN : 1 ≤ N) (hM : G.card ≤ L)
    (hs : ∀ g ∈ G, s g ∈ Set.Icc (0 : ℝ) 1) :
    star (tailVector L N κ G s σ) ⬝ᵥ tailVector L N κ G s σ = (branchTotal κ L G : ℂ) := by
  have h := star_add_sum_dotProduct (R := (0 : Configuration (2 * N) (box L) → ℂ))
    (B := fun j : Fin G.card => ((Real.sqrt (branchWeight κ L (G.equivFin.symm j)) : ℝ) : ℂ) •
      gridBranch L N κ G s σ j) (rA := evalSites (fun j : Fin G.card => labelSiteA L j))
    (fun c h => (h rfl).elim) (fun j c h => (branch_labels hN hM _ j c h).1)
  rw [zero_add, star_zero, zero_dotProduct, zero_add] at h
  rw [tailVector, h, Finset.sum_congr rfl fun j _ => sqrt_smul_dotProduct
      (branchWeight_pos κ L _).le (star_dotProduct_gridBranch hs j),
    ← Complex.ofReal_sum, ← branchTotal_eq_sum]

end B0122
