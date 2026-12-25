module

public import B0116.Information.PushForward
public import B0116.SpecialLinear.EntryCount
public import B0116.SpecialLinear.Lower
public import B0116.SpecialLinear.Poincare

@[expose] public section

namespace B0116

open MeasureTheory Finset Filter

noncomputable section

section Prime

variable {p : ℕ} [hp : Fact p.Prime]

local notation "SL₃" => Matrix.SpecialLinearGroup (Fin 3) (ZMod p)

local notation "mat" g => ((g : Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) :
  Matrix (Fin 3) (Fin 3) (ZMod p))

def boxPartition (g : SL₃) : (Fin 3 → ZMod p) → ℕ :=
  fun U => Encodable.encode (boxIndex p 3 g U)

omit hp in
theorem boxIndex_mulVec (g h : SL₃) (U : Fin 3 → ZMod p) :
    boxIndex p 3 h ((mat g).mulVec U) = boxIndex p 3 (g⁻¹ * h) U := by
  unfold boxIndex
  rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_rev, inv_inv]

theorem maxCondEntropy_boxPartition (g h : SL₃) :
    maxCondEntropy (ProbabilityTheory.uniformOn Set.univ) (boxPartition g) (boxPartition h) =
      maxCondEntropy (ProbabilityTheory.uniformOn Set.univ) (boxPartition (1 : SL₃))
        (boxPartition (g⁻¹ * h)) := by
  have hm := uniformOn_map_equiv (mulVecEquiv g)
  conv_lhs => rw [← hm]
  rw [maxCondEntropy_map _ (measurable_of_finite _) (measurable_of_countable _)
    (measurable_of_countable _)]
  have e1 : ∀ k : SL₃, (fun U => boxPartition k (mulVecEquiv g U)) = boxPartition (g⁻¹ * k) :=
    fun k => funext fun U => by
      show Encodable.encode (boxIndex p 3 k ((mat g).mulVec U)) =
        Encodable.encode (boxIndex p 3 (g⁻¹ * k) U)
      rw [boxIndex_mulVec]
  rw [e1, e1, inv_mul_cancel]

theorem rationalHeight_le_one_of_mem (a : ZMod p) (ha : a = 0 ∨ a = 1 ∨ a = -1) :
    rationalHeight p a ≤ 1 := by
  rcases ha with rfl | rfl | rfl
  · simpa using rationalHeight_le (p := p) (a := 0) (u := 0) (v := 1) (by simp) (by simp)
  · simpa using rationalHeight_le (p := p) (a := 1) (u := 1) (v := 1) (by simp) (by simp)
  · simpa using rationalHeight_le (p := p) (a := -1) (u := -1) (v := 1) (by simp) (by simp)

theorem matrixHeight_elementary_le (i j : Fin 3) :
    matrixHeight p 3 (elementary i j 1) ≤ 1 := by
  have hinv : (elementary i j (1 : ZMod p))⁻¹ = elementary i j (-1) :=
    inv_eq_of_mul_eq_one_right (elementary_mul_neg i j 1)
  unfold matrixHeight
  refine Finset.sup_le fun ab _ => max_le (rationalHeight_le_one_of_mem _ ?_)
    (rationalHeight_le_one_of_mem _ ?_)
  · rw [elementary_apply]
    split_ifs <;> simp
  · rw [hinv, elementary_apply]
    split_ifs <;> simp

theorem sq_le_of_edge_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : SL₃ → E) (T : ℕ) (hT : 6 * (2 * T + 1) ^ 2 ≤ p) (E0 r : ℝ) (hr : 0 ≤ r)
    (hedge : ∀ g i j, ‖F (g * elementary i j 1) - F g‖ ≤ E0)
    (hlow : ∀ g h, T ≤ matrixHeight p 3 (g⁻¹ * h) → r ≤ ‖F g - F h‖) :
    r ^ 2 ≤ 1800000000 * E0 ^ 2 := by
  classical
  obtain ⟨good, hgood⟩ : ∃ m, #(univ.filter fun k : SL₃ => T ≤ matrixHeight p 3 k) = m :=
    ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ m, #(univ.filter fun k : SL₃ => matrixHeight p 3 k < T) = m := ⟨_, rfl⟩
  have hcount := card_matrixHeight_lt_le (p := p) T
  rw [hc] at hcount
  have hc2 : 2 * c ≤ Fintype.card SL₃ := by
    have h1 : p * (2 * c) ≤ p * Fintype.card SL₃ := by
      calc p * (2 * c) = 2 * (p * c) := by ring
        _ ≤ 2 * (3 * (2 * T + 1) ^ 2 * Fintype.card SL₃) := Nat.mul_le_mul_left 2 hcount
        _ = 6 * (2 * T + 1) ^ 2 * Fintype.card SL₃ := by ring
        _ ≤ p * Fintype.card SL₃ := Nat.mul_le_mul_right _ hT
    exact Nat.le_of_mul_le_mul_left h1 hp.out.pos
  have hcompl : good + c = Fintype.card SL₃ := by
    have h : #(univ.filter fun k : SL₃ => T ≤ matrixHeight p 3 k) +
        #(univ.filter fun k : SL₃ => ¬ T ≤ matrixHeight p 3 k) = #(univ : Finset SL₃) :=
      card_filter_add_card_filter_not _
    have e : #(univ.filter fun k : SL₃ => ¬ T ≤ matrixHeight p 3 k) = c := by
      rw [← hc]
      exact congrArg card (filter_congr fun k _ => not_le)
    rw [hgood, e, card_univ] at h
    exact h
  have h2good : (Fintype.card SL₃ : ℝ) ≤ 2 * (good : ℝ) := by
    exact_mod_cast (by omega : Fintype.card SL₃ ≤ 2 * good)
  have hn0r : (0 : ℝ) < Fintype.card SL₃ := Nat.cast_pos.2 Fintype.card_pos
  have hL : ∀ g : SL₃, (good : ℝ) * r ^ 2 ≤ ∑ h, ‖F g - F h‖ ^ 2 := by
    intro g
    have hcard : #(univ.filter fun h : SL₃ => T ≤ matrixHeight p 3 (g⁻¹ * h)) =
        #(univ.filter fun k : SL₃ => T ≤ matrixHeight p 3 k) :=
      card_filter_mul_left g⁻¹ fun k : SL₃ => T ≤ matrixHeight p 3 k
    calc (good : ℝ) * r ^ 2
        = ∑ _h ∈ univ.filter (fun h : SL₃ => T ≤ matrixHeight p 3 (g⁻¹ * h)), r ^ 2 := by
          rw [sum_const, nsmul_eq_mul, hcard, hgood]
      _ ≤ ∑ h ∈ univ.filter (fun h : SL₃ => T ≤ matrixHeight p 3 (g⁻¹ * h)),
            ‖F g - F h‖ ^ 2 :=
          sum_le_sum fun h hh => pow_le_pow_left₀ hr (hlow g h (mem_filter.1 hh).2) 2
      _ ≤ ∑ h, ‖F g - F h‖ ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
  have hE : ∑ i : Fin 3, ∑ j : Fin 3, ∑ g : SL₃, ‖F (g * elementary i j 1) - F g‖ ^ 2 ≤
      9 * (Fintype.card SL₃ : ℝ) * E0 ^ 2 := by
    calc _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, ∑ _g : SL₃, E0 ^ 2 :=
          sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun g _ =>
            pow_le_pow_left₀ (norm_nonneg _) (hedge g i j) 2
      _ = 9 * (Fintype.card SL₃ : ℝ) * E0 ^ 2 := by
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
          ring
  have hA1 : (Fintype.card SL₃ : ℝ) * ((good : ℝ) * r ^ 2) ≤
      (Fintype.card SL₃ : ℝ) * (900000000 * (Fintype.card SL₃ : ℝ) * E0 ^ 2) := by
    have h3 := mul_le_mul_of_nonneg_left hE
      (by positivity : (0 : ℝ) ≤ 100000000 * (Fintype.card SL₃ : ℝ))
    calc (Fintype.card SL₃ : ℝ) * ((good : ℝ) * r ^ 2)
        = ∑ _g : SL₃, (good : ℝ) * r ^ 2 := by rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ ∑ g, ∑ h, ‖F g - F h‖ ^ 2 := sum_le_sum fun g _ => hL g
      _ ≤ 100000000 * (Fintype.card SL₃ : ℝ) *
            ∑ i : Fin 3, ∑ j : Fin 3, ∑ g, ‖F (g * elementary i j 1) - F g‖ ^ 2 :=
          sum_sum_norm_sub_sq_le F
      _ ≤ 100000000 * (Fintype.card SL₃ : ℝ) * (9 * (Fintype.card SL₃ : ℝ) * E0 ^ 2) := h3
      _ = (Fintype.card SL₃ : ℝ) * (900000000 * (Fintype.card SL₃ : ℝ) * E0 ^ 2) := by ring
  have hA2 := le_of_mul_le_mul_left hA1 hn0r
  have hA3 : (Fintype.card SL₃ : ℝ) * r ^ 2 ≤ (Fintype.card SL₃ : ℝ) * (1800000000 * E0 ^ 2) := by
    have h4 := mul_le_mul_of_nonneg_right h2good (sq_nonneg r)
    linarith
  exact le_of_mul_le_mul_left hA3 hn0r

end Prime

theorem partitionsNoCoarseHilbertEmbedding : Statements.PartitionsNoCoarseHilbertEmbedding := by
  rintro ⟨E, _, _, f, ρm, ρp, hm, hpm, htend, hf⟩
  have hA := fun (p : ℕ) [Fact p.Prime] (g : Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) =>
    boxPartitionEntropyHeight (by norm_num) g
  generalize boxEntropyConstant 3 = A at hA
  obtain ⟨s0, hs0⟩ := eventually_atTop.1 (tendsto_atTop.1 htend (1800000000 * ρp A ^ 2 + 1))
  obtain ⟨n, hn⟩ := exists_nat_ge (s0 + 6)
  obtain ⟨p, hpge, hpp⟩ := Nat.exists_infinite_primes (6 * (2 * 2 ^ n + 1) ^ 2)
  have : Fact p.Prime := ⟨hpp⟩
  obtain ⟨θ, hθ, hmap⟩ := exists_measurable_map_volume_eq_uniformOn (Fin 3 → ZMod p)
  have hdist : ∀ g h : Matrix.SpecialLinearGroup (Fin 3) (ZMod p),
      maxCondEntropy volume (fun x => boxPartition g (θ x)) (fun x => boxPartition h (θ x)) =
        maxCondEntropy (ProbabilityTheory.uniformOn Set.univ)
          (boxPartition (1 : Matrix.SpecialLinearGroup (Fin 3) (ZMod p)))
          (boxPartition (g⁻¹ * h)) := by
    intro g h
    rw [← maxCondEntropy_boxPartition g h, ← hmap]
    exact (maxCondEntropy_map _ hθ (measurable_of_countable _)
      (measurable_of_countable _)).symm
  have hmeas : ∀ g : Matrix.SpecialLinearGroup (Fin 3) (ZMod p),
      Measurable fun x => boxPartition g (θ x) :=
    fun g => (measurable_of_countable (boxPartition g)).comp hθ
  have hrange : ∀ g : Matrix.SpecialLinearGroup (Fin 3) (ZMod p),
      (Set.range fun x => boxPartition g (θ x)).Finite := fun g =>
    (Set.finite_range (boxPartition g)).subset (Set.range_comp_subset_range θ (boxPartition g))
  have hedge : ∀ (g : Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) (i j : Fin 3),
      ‖f (fun x => boxPartition (g * elementary i j 1) (θ x)) -
        f (fun x => boxPartition g (θ x))‖ ≤ ρp A := by
    intro g i j
    have h1 := (hf _ _ (hmeas g) (hmeas (g * elementary i j 1)) (hrange g) (hrange _)).2
    rw [hdist, inv_mul_cancel_left] at h1
    have h3 : maxCondEntropy (ProbabilityTheory.uniformOn Set.univ)
        (boxPartition (1 : Matrix.SpecialLinearGroup (Fin 3) (ZMod p)))
        (boxPartition (elementary i j 1)) ≤ A := by
      obtain ⟨-, h2⟩ := hA p (elementary i j 1)
      have hlog : Real.logb 2 (matrixHeight p 3 (elementary i j 1)) ≤ 0 :=
        Real.logb_nonpos one_lt_two (Nat.cast_nonneg _)
          (by exact_mod_cast matrixHeight_elementary_le i j)
      have h4 := mul_nonpos_of_nonneg_of_nonpos
        (by positivity : (0 : ℝ) ≤ ((3 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) + 1)) hlog
      exact h2.trans (by linarith)
    rw [norm_sub_rev]
    exact h1.trans (hpm h3)
  have hlow : ∀ g h : Matrix.SpecialLinearGroup (Fin 3) (ZMod p),
      2 ^ n ≤ matrixHeight p 3 (g⁻¹ * h) →
        ρm ((n : ℝ) - 6) ≤
          ‖f (fun x => boxPartition g (θ x)) - f (fun x => boxPartition h (θ x))‖ := by
    intro g h hB
    have h1 := (hf _ _ (hmeas g) (hmeas h) (hrange g) (hrange h)).1
    rw [hdist] at h1
    obtain ⟨h2, -⟩ := hA p (g⁻¹ * h)
    have hlogT : Real.logb 2 ((2 ^ n : ℕ) : ℝ) = n := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two,
        mul_one]
    have hle : Real.logb 2 ((2 ^ n : ℕ) : ℝ) ≤ Real.logb 2 (matrixHeight p 3 (g⁻¹ * h)) :=
      Real.logb_le_logb_of_le one_lt_two (by positivity) (by exact_mod_cast hB)
    have h3 : (n : ℝ) - 6 ≤ maxCondEntropy (ProbabilityTheory.uniformOn Set.univ)
        (boxPartition (1 : Matrix.SpecialLinearGroup (Fin 3) (ZMod p)))
        (boxPartition (g⁻¹ * h)) :=
      le_trans (by linarith) h2
    exact (hm h3).trans h1
  have hR := hs0 ((n : ℝ) - 6) (by linarith)
  have hM : 0 ≤ 1800000000 * ρp A ^ 2 := by positivity
  have key := sq_le_of_edge_bound (fun g => f (fun x => boxPartition g (θ x))) (2 ^ n) hpge
    (ρp A) (ρm ((n : ℝ) - 6)) (by linarith) hedge hlow
  have hR1 : 1 ≤ ρm ((n : ℝ) - 6) := by linarith
  have hsq : ρm ((n : ℝ) - 6) ≤ ρm ((n : ℝ) - 6) ^ 2 := by nlinarith
  linarith

end

end B0116
