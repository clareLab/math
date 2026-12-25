module

public import B0116.SpecialLinear.Arcs
public import B0116.Information.Support
public import B0116.Information.TruncatedLaw

@[expose] public section

namespace B0116

open MeasureTheory Finset Real

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {d : ℕ}

local notation "SL" => Matrix.SpecialLinearGroup (Fin d) (ZMod p)

local notation "mat" g => ((g : Matrix.SpecialLinearGroup (Fin d) (ZMod p)) :
  Matrix (Fin d) (Fin d) (ZMod p))

omit hp in
theorem boxIndex_apply (g : SL) (U : Fin d → ZMod p) (i : Fin d) :
    boxIndex p d g U i = (∑ k, (mat g⁻¹) i k * U k).val / Nat.sqrt p :=
  rfl

omit hp in
theorem boxIndex_one (U : Fin d → ZMod p) (i : Fin d) :
    boxIndex p d 1 U i = (U i).val / Nat.sqrt p := by
  simp [boxIndex]

omit hp in
theorem rationalHeight_le_matrixHeight_inv (g : SL) (i k : Fin d) :
    rationalHeight p ((mat g⁻¹) i k) ≤ matrixHeight p d g :=
  (le_max_right _ _).trans (le_sup (f := fun ij : Fin d × Fin d =>
    max (rationalHeight p ((mat g) ij.1 ij.2)) (rationalHeight p ((mat g⁻¹) ij.1 ij.2)))
    (mem_univ (i, k)))

omit hp in
theorem rationalHeight_le_matrixHeight (g : SL) (i k : Fin d) :
    rationalHeight p ((mat g) i k) ≤ matrixHeight p d g :=
  (le_max_left _ _).trans (le_sup (f := fun ij : Fin d × Fin d =>
    max (rationalHeight p ((mat g) ij.1 ij.2)) (rationalHeight p ((mat g⁻¹) ij.1 ij.2)))
    (mem_univ (i, k)))

def boxCountBound (d B : ℕ) : ℕ := ((4 * B + 1) ^ d * (4 * d * B + 3)) ^ d

theorem card_image_coord_le (c : Fin d → Fin d → ZMod p) (B : ℕ)
    (hc : ∀ i k, rationalHeight p (c i k) ≤ B) (x : Fin d → ℕ) (F : Finset (Fin d → ZMod p))
    (hF : ∀ W ∈ F, ∀ k, (W k).val / Nat.sqrt p = x k) :
    #(F.image fun W => fun i => (∑ k, c i k * W k).val / Nat.sqrt p) ≤ boxCountBound d B := by
  set T := univ.filter fun W : Fin d → ZMod p => ∀ k, (W k).val / Nat.sqrt p = x k
  calc #(F.image fun W => fun i => (∑ k, c i k * W k).val / Nat.sqrt p)
      ≤ #(Fintype.piFinset fun i => T.image fun W => (∑ k, c i k * W k).val / Nat.sqrt p) := by
        refine card_le_card fun y hy => ?_
        obtain ⟨W, hW, rfl⟩ := mem_image.1 hy
        rw [Fintype.mem_piFinset]
        intro i
        exact mem_image.2 ⟨W, mem_filter.2 ⟨mem_univ _, hF W hW⟩, rfl⟩
    _ = ∏ i, #(T.image fun W => (∑ k, c i k * W k).val / Nat.sqrt p) := Fintype.card_piFinset _
    _ ≤ ∏ _i : Fin d, (4 * B + 1) ^ d * (4 * d * B + 3) :=
        prod_le_prod fun i _ => card_image_box_le (c i) B (hc i) x
    _ = boxCountBound d B := by rw [prod_const, card_univ, Fintype.card_fin, boxCountBound]

theorem card_image_boxIndex_le (g : SL) (x : Fin d → ℕ) :
    #((univ.filter fun U => boxIndex p d 1 U = x).image (boxIndex p d g)) ≤
      boxCountBound d (matrixHeight p d g) := by
  have e : (univ.filter fun U => boxIndex p d 1 U = x).image (boxIndex p d g) =
      (univ.filter fun U => boxIndex p d 1 U = x).image fun W =>
        fun i => (∑ k, (mat g⁻¹) i k * W k).val / Nat.sqrt p := rfl
  rw [e]
  refine card_image_coord_le _ _ (rationalHeight_le_matrixHeight_inv g) x _ fun W hW k => ?_
  rw [mem_filter] at hW
  rw [← boxIndex_one, hW.2]

theorem card_image_boxIndex_one_le (g : SL) (y : Fin d → ℕ) :
    #((univ.filter fun U => boxIndex p d g U = y).image (boxIndex p d 1)) ≤
      boxCountBound d (matrixHeight p d g) := by
  set F := (univ.filter fun U => boxIndex p d g U = y).image fun U => (mat g⁻¹).mulVec U
  have e : (univ.filter fun U => boxIndex p d g U = y).image (boxIndex p d 1) =
      F.image fun W => fun i => (∑ k, (mat g) i k * W k).val / Nat.sqrt p := by
    rw [image_image]
    refine image_congr fun U _ => ?_
    funext i
    simp only [Function.comp_apply, boxIndex_one]
    have h : (mat g).mulVec ((mat g⁻¹).mulVec U) = U := by
      rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
        Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
    have h2 := congrFun h i
    rw [← h2]
    rfl
  rw [e]
  refine card_image_coord_le _ _ (rationalHeight_le_matrixHeight g) y F fun W hW k => ?_
  obtain ⟨U, hU, rfl⟩ := mem_image.1 hW
  rw [mem_filter] at hU
  rw [← hU.2]
  rfl

theorem truncate_inj {n k k' : ℕ} (hk : k ≤ n) (hk' : k' ≤ n) (h : truncate n k = truncate n k') :
    k = k' := by
  rw [truncate, truncate, Fin.mk.injEq] at h
  omega

section Entropy

variable {Ω : Type*} [MeasurableSpace Ω] [Fintype Ω] [MeasurableSingletonClass Ω]
  (μ : Measure Ω) [IsProbabilityMeasure μ]

omit [MeasurableSingletonClass Ω] [IsProbabilityMeasure μ] in
theorem card_row_support_le {P Q : Ω → ℕ} (_hP : Measurable P) (_hQ : Measurable Q) (n : ℕ)
    (a : Fin (n + 1)) :
    #(univ.filter fun b => truncLaw μ P Q n (a, b) ≠ 0) ≤
      #((univ.filter fun ω => truncate n (P ω) = a).image fun ω => truncate n (Q ω)) := by
  refine card_le_card fun b hb => ?_
  rw [mem_filter] at hb
  have hne : (truncPair P Q n ⁻¹' {(a, b)}).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact hb.2 (by rw [truncLaw, h, measureReal_empty])
  obtain ⟨ω, hω⟩ := hne
  simp only [Set.mem_preimage, Set.mem_singleton_iff, truncPair, Prod.mk.injEq] at hω
  exact mem_image.2 ⟨ω, mem_filter.2 ⟨mem_univ _, hω.1⟩, hω.2⟩

theorem card_image_le_of_fiber {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (F : Finset α) (f : α → ℕ) (n : ℕ) (hf : ∀ ω ∈ F, f ω ≤ n) (s : α → β) (t : α → γ)
    (enc_s : β → ℕ) (hs : Function.Injective enc_s) (hfs : ∀ ω, f ω = enc_s (s ω))
    (a : Fin (n + 1)) (M : ℕ)
    (hM : ∀ x, #((F.filter fun ω => s ω = x).image t) ≤ M)
    (enc_t : γ → ℕ) (h : α → ℕ) (hht : ∀ ω, h ω = enc_t (t ω)) :
    #((F.filter fun ω => truncate n (f ω) = a).image fun ω => truncate n (h ω)) ≤ M := by
  rcases (F.filter fun ω => truncate n (f ω) = a).eq_empty_or_nonempty with h0 | ⟨ω0, hω0⟩
  · rw [h0, image_empty, card_empty]
    exact Nat.zero_le _
  have hsub : (F.filter fun ω => truncate n (f ω) = a) ⊆ F.filter fun ω => s ω = s ω0 := by
    intro ω hω
    rw [mem_filter] at hω hω0 ⊢
    refine ⟨hω.1, hs ?_⟩
    rw [← hfs, ← hfs]
    exact truncate_inj (hf ω hω.1) (hf ω0 hω0.1) (hω.2.trans hω0.2.symm)
  calc #((F.filter fun ω => truncate n (f ω) = a).image fun ω => truncate n (h ω))
      = #(((F.filter fun ω => truncate n (f ω) = a).image t).image
          fun y => truncate n (enc_t y)) := by
        rw [image_image]
        exact congrArg card (image_congr fun ω _ => by simp only [Function.comp_apply, hht])
    _ ≤ #((F.filter fun ω => truncate n (f ω) = a).image t) := card_image_le
    _ ≤ #((F.filter fun ω => s ω = s ω0).image t) := card_le_card (image_subset_image hsub)
    _ ≤ M := hM _

end Entropy

theorem lawEntropyBits_le_logb {A : Type} [Fintype A] [DecidableEq A] {ν : A × A → ℝ}
    (hν0 : ∀ r, 0 ≤ ν r) (hν1 : ∑ r, ν r = 1) {M : ℕ}
    (hrow : ∀ a, #(univ.filter fun b => ν (a, b) ≠ 0) ≤ M)
    (hcol : ∀ b, #(univ.filter fun a => ν (a, b) ≠ 0) ≤ M) :
    lawEntropyBits ν ≤ Real.logb 2 M := by
  have hν1' : ∑ r : A × A, ν r.swap = 1 := (Equiv.sum_comp (Equiv.prodComm A A) ν).trans hν1
  unfold lawEntropyBits Real.logb
  refine div_le_div_of_nonneg_right (max_le (condEntropy_le_log hν0 hν1 hrow) ?_)
    (Real.log_pos one_lt_two).le
  exact condEntropy_le_log (fun r => hν0 _) hν1' fun b => by
    simpa only [Prod.swap_prod_mk] using hcol b

section Swap

variable {Ω : Type*} [MeasurableSpace Ω] [Fintype Ω] [MeasurableSingletonClass Ω]
  (μ : Measure Ω) [IsProbabilityMeasure μ]

omit [Fintype Ω] [MeasurableSingletonClass Ω] [IsProbabilityMeasure μ] in
theorem truncLaw_swap (P Q : Ω → ℕ) (n : ℕ) (a b : Fin (n + 1)) :
    truncLaw μ P Q n (a, b) = truncLaw μ Q P n (b, a) := by
  unfold truncLaw
  congr 1
  ext ω
  simp only [Set.mem_preimage, Set.mem_singleton_iff, truncPair, Prod.mk.injEq]
  exact and_comm

end Swap

theorem one_le_boxCountBound (d B : ℕ) : 1 ≤ boxCountBound d B :=
  Nat.one_le_iff_ne_zero.2 (by unfold boxCountBound; positivity)

theorem maxCondEntropy_boxIndex_le (g : SL) :
    maxCondEntropy (ProbabilityTheory.uniformOn (Set.univ : Set (Fin d → ZMod p)))
        (fun U => Encodable.encode (boxIndex p d 1 U))
        (fun U => Encodable.encode (boxIndex p d g U)) ≤
      Real.logb 2 (boxCountBound d (matrixHeight p d g)) := by
  set μ := ProbabilityTheory.uniformOn (Set.univ : Set (Fin d → ZMod p))
  have : IsProbabilityMeasure μ :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  set P : (Fin d → ZMod p) → ℕ := fun U => Encodable.encode (boxIndex p d 1 U)
  set Q : (Fin d → ZMod p) → ℕ := fun U => Encodable.encode (boxIndex p d g U)
  set n := univ.sup fun U => max (P U) (Q U)
  have hPn : ∀ U, P U ≤ n := fun U =>
    (le_max_left _ _).trans (le_sup (f := fun U => max (P U) (Q U)) (mem_univ U))
  have hQn : ∀ U, Q U ≤ n := fun U =>
    (le_max_right _ _).trans (le_sup (f := fun U => max (P U) (Q U)) (mem_univ U))
  have hPm : Measurable P := measurable_of_countable P
  have hQm : Measurable Q := measurable_of_countable Q
  have key := maxCondEntropy_min_eq μ hPm hQm n
  have e1 : (fun U => min (P U) n) = P := funext fun U => min_eq_left (hPn U)
  have e2 : (fun U => min (Q U) n) = Q := funext fun U => min_eq_left (hQn U)
  rw [e1, e2] at key
  rw [key]
  refine lawEntropyBits_le_logb (truncLaw_nonneg μ) (sum_truncLaw μ hPm hQm) (fun a => ?_)
    fun b => ?_
  · exact (card_row_support_le μ hPm hQm n a).trans
      (card_image_le_of_fiber univ P n (fun U _ => hPn U) (boxIndex p d 1) (boxIndex p d g)
        Encodable.encode Encodable.encode_injective (fun _ => rfl) a _
        (fun x => by simpa only [filter_congr_decidable] using card_image_boxIndex_le g x)
        Encodable.encode Q fun _ => rfl)
  · have hc : (univ.filter fun a => truncLaw μ P Q n (a, b) ≠ 0) =
        univ.filter fun a => truncLaw μ Q P n (b, a) ≠ 0 := by
      simp only [truncLaw_swap μ P Q]
    rw [hc]
    exact (card_row_support_le μ hQm hPm n b).trans
      (card_image_le_of_fiber univ Q n (fun U _ => hQn U) (boxIndex p d g) (boxIndex p d 1)
        Encodable.encode Encodable.encode_injective (fun _ => rfl) b _
        (fun y => card_image_boxIndex_one_le g y) Encodable.encode P fun _ => rfl)

def boxEntropyConstant (d : ℕ) : ℝ :=
  d * (d * Real.logb 2 5 + Real.logb 2 (4 * d + 3))

theorem logb_boxCountBound_le (d B : ℕ) (hB : 1 ≤ B) :
    Real.logb 2 (boxCountBound d B) ≤ boxEntropyConstant d + d * (d + 1) * Real.logb 2 B := by
  have h1 : 4 * B + 1 ≤ 5 * B := by omega
  have h2 : 4 * d * B + 3 ≤ (4 * d + 3) * B := by nlinarith
  have hle : boxCountBound d B ≤ (5 ^ d * (4 * d + 3)) ^ d * B ^ (d * (d + 1)) := by
    unfold boxCountBound
    calc ((4 * B + 1) ^ d * (4 * d * B + 3)) ^ d ≤ ((5 * B) ^ d * ((4 * d + 3) * B)) ^ d :=
          Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.pow_le_pow_left h1 d) h2) d
      _ = (5 ^ d * (4 * d + 3)) ^ d * B ^ (d * (d + 1)) := by
        generalize 4 * d + 3 = c
        ring
  have hpos : (0 : ℝ) < boxCountBound d B := by exact_mod_cast one_le_boxCountBound d B
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  calc Real.logb 2 (boxCountBound d B)
      ≤ Real.logb 2 (((5 ^ d * (4 * d + 3)) ^ d * B ^ (d * (d + 1)) : ℕ) : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) hpos (by exact_mod_cast hle)
    _ = boxEntropyConstant d + d * (d + 1) * Real.logb 2 B := by
        push_cast
        rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
          Real.logb_mul (by positivity) (by positivity), Real.logb_pow]
        unfold boxEntropyConstant
        push_cast
        ring

end

end B0116
