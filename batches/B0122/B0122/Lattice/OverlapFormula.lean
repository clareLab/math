module

public import B0122.Lattice.Superposition

@[expose] public section

namespace B0122

open B0077 hiding ampliation
open Matrix

variable {L N : ℕ} {κ : ℝ} {G : Finset (ℝ × ℝ)} {s : ℝ × ℝ → ℝ} {σ : ℝ × ℝ → Bool}

theorem half_rpow_pow (a : ℝ) (n : ℕ) : ((1 / 2 : ℝ) ^ a) ^ n = (2 : ℝ) ^ (-(a * n)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), one_div,
    Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]

theorem half_rpow_mul_pow (a b : ℝ) (n : ℕ) :
    ((1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ b) ^ n = (2 : ℝ) ^ (-((a + b) * n)) := by
  rw [mul_pow, half_rpow_pow, half_rpow_pow, ← Real.rpow_add (by norm_num)]
  ring_nf

theorem sum_fin_card_eq_sum {β : Type*} [AddCommMonoid β] (G : Finset (ℝ × ℝ))
    (F : ℝ × ℝ → β) : ∑ j : Fin G.card, F (G.equivFin.symm j) = ∑ g ∈ G, F g := by
  rw [← Finset.sum_coe_sort G]
  exact G.equivFin.symm.sum_comp (fun g => F g)

theorem leftHalf_regions (y : Site) (hy : y ∈ leftHalf L ∪ lowerRightQuarter L) :
    y ∈ leftHalf L ∨ y ∈ lowerRightQuarter L ∨ y = leftEdgeNeighbour L := by
  rcases Finset.mem_union.1 hy with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

theorem edge_regions (y : Site)
    (hy : y ∈ insert (leftEdgeNeighbour L) (leftHalf L) ∪ lowerRightQuarter L) :
    y ∈ leftHalf L ∨ y ∈ lowerRightQuarter L ∨ y = leftEdgeNeighbour L := by
  rcases Finset.mem_union.1 hy with h | h
  · rcases Finset.mem_insert.1 h with h' | h'
    · exact Or.inr (Or.inr h')
    · exact Or.inl h'
  · exact Or.inr (Or.inl h)

theorem leftHalf_subset_edge :
    leftHalf L ⊆ insert (leftEdgeNeighbour L) (leftHalf L) ∪ lowerRightQuarter L :=
  fun _ hy => Finset.mem_union_left _ (Finset.mem_insert_of_mem hy)

theorem branchWeight_mul_eq (κ : ℝ) (L : ℕ) (g : ℝ × ℝ) (a b : ℝ) :
    branchWeight κ L g ^ (1 + a + b) *
        (((1 / 2 : ℝ) ^ a) ^ bondCountA κ L g * ((1 / 2 : ℝ) ^ b) ^ bondCountC κ L g) =
      branchCoefficient κ L g (a, b) := by
  rw [branchCoefficient, branchWeight, half_rpow_pow, half_rpow_pow,
    ← Real.rpow_add (by norm_num), bondCountA, bondCountC]
  dsimp only
  rw [neg_add]

theorem renyiOverlap_superposedVector (hN : 1 ≤ N) (hL : 1 ≤ L) (hM : G.card ≤ L)
    (hQ : branchTotal κ L G ≤ 1) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hG : ∀ g ∈ G, 0 ≤ g.1 ∧ 0 ≤ g.2) (hs : ∀ g ∈ G, s g ∈ Set.Icc (0 : ℝ) 1)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    renyiOverlap (superposedVector L N κ G s σ) (leftHalf L) (lowerRightQuarter L)
        (upperRightQuarter L) a b =
      branchSum κ L G (fun g x => markedOverlap x.1 x.2 (s g) (σ g) ^ N) (a, b) := by
  rw [renyiOverlap_eq_replicaOverlap, replicaOverlap_superposedVector_eq hN hM hQ
    Finset.subset_union_left leftHalf_regions ha hb, replicaOverlap_referenceVector hN hL,
    branchSum, referenceCoefficient]
  dsimp only
  rw [half_rpow_mul_pow, ← Complex.ofReal_mul, ← sum_fin_card_eq_sum G, add_right_inj]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hg := hG _ (Finset.coe_mem (G.equivFin.symm j))
  have hsj := hs _ (Finset.coe_mem (G.equivFin.symm j))
  rw [gridBranch, replicaOverlap_branchVector hN hL (bondCountA_le hκ0 hκ1 hg.1 hg.2)
    (bondCountC_le hκ0 hκ1 hg.1 hg.2) _ hsj.1 hsj.2 _ ha hb, ← mul_assoc,
    ← Complex.ofReal_mul, branchWeight_mul_eq]

theorem markedEdgeBase_nonneg {a b s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ (1 - s) ^ (1 + a + b) + s ^ (1 + a + b) *
      ((1 / 2 : ℝ) ^ a * (((1 / 2 : ℝ) ^ b + (1 / 6 : ℝ) ^ b) / 2)) := by
  have h1 : 0 ≤ (1 - s) ^ (1 + a + b) := Real.rpow_nonneg (by linarith) _
  have h2 : 0 ≤ s ^ (1 + a + b) := Real.rpow_nonneg hs0 _
  have h3 : 0 ≤ (1 / 2 : ℝ) ^ a := Real.rpow_nonneg (by norm_num) _
  have h4 : 0 ≤ (1 / 2 : ℝ) ^ b := Real.rpow_nonneg (by norm_num) _
  have h5 : 0 ≤ (1 / 6 : ℝ) ^ b := Real.rpow_nonneg (by norm_num) _
  positivity

theorem renyiOverlap_superposedVector_edge (hN : 1 ≤ N) (hL : 1 ≤ L) (hM : G.card ≤ L)
    (hQ : branchTotal κ L G < 1) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hG : ∀ g ∈ G, 0 ≤ g.1 ∧ 0 ≤ g.2) (hs : ∀ g ∈ G, s g ∈ Set.Icc (0 : ℝ) 1)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (renyiOverlap (superposedVector L N κ G s σ) (insert (leftEdgeNeighbour L) (leftHalf L))
        (lowerRightQuarter L) (upperRightQuarter L) a b).im = 0 ∧
      0 < (renyiOverlap (superposedVector L N κ G s σ)
        (insert (leftEdgeNeighbour L) (leftHalf L)) (lowerRightQuarter L)
        (upperRightQuarter L) a b).re := by
  rw [renyiOverlap_eq_replicaOverlap, replicaOverlap_superposedVector_eq hN hM hQ.le
    leftHalf_subset_edge edge_regions ha hb, replicaOverlap_referenceVector_edge hN hL,
    ← Complex.ofReal_mul]
  have hterm : ∀ j : Fin G.card,
      ((branchWeight κ L (G.equivFin.symm j) ^ (1 + a + b) : ℝ) : ℂ) *
        replicaOverlap (gridBranch L N κ G s σ j)
          (qubitsOn (2 * N) (box L) (insert (leftEdgeNeighbour L) (leftHalf L) ∪
            lowerRightQuarter L))
          (qubitsOn (2 * N) (box L) (lowerRightQuarter L ∪ upperRightQuarter L)) a b =
        ((branchWeight κ L (G.equivFin.symm j) ^ (1 + a + b) *
          ((((1 / 2 : ℝ) ^ a) ^ bondCountA κ L (G.equivFin.symm j) *
            ((1 / 2 : ℝ) ^ b) ^ bondCountC κ L (G.equivFin.symm j)) *
          ((1 - s (G.equivFin.symm j)) ^ (1 + a + b) + s (G.equivFin.symm j) ^ (1 + a + b) *
            ((1 / 2 : ℝ) ^ a * (((1 / 2 : ℝ) ^ b + (1 / 6 : ℝ) ^ b) / 2))) ^ N) : ℝ) : ℂ) := by
    intro j
    have hg := hG _ (Finset.coe_mem (G.equivFin.symm j))
    have hsj := hs _ (Finset.coe_mem (G.equivFin.symm j))
    rw [gridBranch, replicaOverlap_branchVector_edge hN hL (bondCountA_le hκ0 hκ1 hg.1 hg.2)
      (bondCountC_le hκ0 hκ1 hg.1 hg.2) _ hsj.1 hsj.2 _ ha hb, ← Complex.ofReal_mul]
  rw [Finset.sum_congr rfl fun j _ => hterm j, ← Complex.ofReal_sum, ← Complex.ofReal_add,
    Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨rfl, ?_⟩
  have h0 : 0 < (1 - branchTotal κ L G) ^ (1 + a + b) * ((1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ b) ^ L :=
    mul_pos (Real.rpow_pos_of_pos (by linarith) _)
      (pow_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
        (Real.rpow_pos_of_pos (by norm_num) _)) _)
  refine add_pos_of_pos_of_nonneg h0 (Finset.sum_nonneg fun j _ => ?_)
  have hsj := hs _ (Finset.coe_mem (G.equivFin.symm j))
  have hw := (branchWeight_pos κ L (G.equivFin.symm j)).le
  have hA : 0 ≤ (1 / 2 : ℝ) ^ a := Real.rpow_nonneg (by norm_num) _
  have hB : 0 ≤ (1 / 2 : ℝ) ^ b := Real.rpow_nonneg (by norm_num) _
  have hE := markedEdgeBase_nonneg (a := a) (b := b) hsj.1 hsj.2
  have hW : 0 ≤ branchWeight κ L (G.equivFin.symm j) ^ (1 + a + b) := Real.rpow_nonneg hw _
  positivity

theorem renyiOverlap_referenceVector (hN : 1 ≤ N) (hL : 1 ≤ L) (a b : ℝ) :
    (renyiOverlap (referenceVector L N) (leftHalf L) (lowerRightQuarter L)
        (upperRightQuarter L) a b).im = 0 ∧
      0 < (renyiOverlap (referenceVector L N) (leftHalf L) (lowerRightQuarter L)
        (upperRightQuarter L) a b).re := by
  rw [renyiOverlap_eq_replicaOverlap, replicaOverlap_referenceVector hN hL, Complex.ofReal_im,
    Complex.ofReal_re]
  exact ⟨rfl, pow_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos (by norm_num) _)) _⟩

theorem renyiOverlap_referenceVector_edge (hN : 1 ≤ N) (hL : 1 ≤ L) (a b : ℝ) :
    (renyiOverlap (referenceVector L N) (insert (leftEdgeNeighbour L) (leftHalf L))
        (lowerRightQuarter L) (upperRightQuarter L) a b).im = 0 ∧
      0 < (renyiOverlap (referenceVector L N) (insert (leftEdgeNeighbour L) (leftHalf L))
        (lowerRightQuarter L) (upperRightQuarter L) a b).re := by
  rw [renyiOverlap_eq_replicaOverlap, replicaOverlap_referenceVector_edge hN hL,
    Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, pow_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos (by norm_num) _)) _⟩

end B0122
