module

public import B0201.Threshold

@[expose] public section

noncomputable section

namespace B0201

open B0184 Finset Real Classical

variable {δ : ℝ}

theorem two_mul_negMulLog_half {t : ℝ} :
    2 * negMulLog (t / 2) = negMulLog t + t * log 2 := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · simp only [negMulLog]
    rw [Real.log_div ht two_ne_zero]
    ring

theorem negMulLog_half : negMulLog (1 / 2) = log 2 / 2 := by
  simp only [negMulLog, one_div, Real.log_inv]
  ring

theorem law_option_first_pair (Q : Bool × Bool × Option Bool → ℝ) (a b : Bool) :
    law Q (fun z => (z.1, z.2.1)) (a, b) =
      Q (a, b, none) + Q (a, b, some false) + Q (a, b, some true) := by
  simp only [law_def, sum_filter, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_option,
    Prod.mk.injEq]
  cases a <;> cases b <;> simp <;> ring

theorem law_option_third_pair (Q : Bool × Bool × Option Bool → ℝ) (a : Bool) (y : Option Bool) :
    law Q (fun z => (z.1, z.2.2)) (a, y) = Q (a, false, y) + Q (a, true, y) := by
  simp only [law_def, sum_filter, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_option,
    Prod.mk.injEq]
  cases a <;> cases y with
  | none =>
    simp
    ring
  | some c => cases c <;> simp <;> ring

theorem law_option_second_pair (Q : Bool × Bool × Option Bool → ℝ) (a : Bool) (y : Option Bool) :
    law Q (fun z => (z.2.1, z.2.2)) (a, y) = Q (false, a, y) + Q (true, a, y) := by
  simp only [law_def, sum_filter, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_option,
    Prod.mk.injEq]
  cases a <;> cases y with
  | none =>
    simp
    ring
  | some c => cases c <;> simp <;> ring

theorem isLaw_erasureChannel (h0 : 0 < δ) (h1 : δ < 1) : IsLaw (erasureChannel δ) := by
  refine ⟨fun z => ?_, ?_⟩
  · obtain ⟨a, y⟩ := z
    cases y with
    | none => simp only [erasureChannel]; linarith
    | some b =>
      simp only [erasureChannel]
      split_ifs <;> linarith
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_option, erasureChannel]
    simp
    ring

theorem rowMass_erasureChannel (a : Bool) : rowMass (erasureChannel δ) a = 1 / 2 := by
  simp only [rowMass, Fintype.sum_option, Fintype.sum_bool, erasureChannel]
  cases a <;> simp <;> ring

theorem erasure_copy_zero {Q : Bool × Bool × Option Bool → ℝ}
    (hQ : IsCopyCoupling (erasureChannel δ) Q) {a b c : Bool} (h : a ≠ c ∨ b ≠ c) :
    Q (a, b, some c) = 0 := by
  refine le_antisymm ?_ (hQ.1.1 _)
  rcases h with h | h
  · have := le_first hQ (a, b, some c)
    simpa [erasureChannel, Ne.symm h] using this
  · have := le_second hQ (a, b, some c)
    simpa [erasureChannel, Ne.symm h] using this

theorem copyInfo_erasureChannel {Q : Bool × Bool × Option Bool → ℝ}
    (hQ : IsCopyCoupling (erasureChannel δ) Q) :
    copyInfo Q = log 2 - binEntropy (Q (false, true, none) + Q (true, false, none)) ∧
      0 ≤ Q (false, true, none) + Q (true, false, none) ∧
      Q (false, true, none) + Q (true, false, none) ≤ δ := by
  have hμ := hQ.1
  have z1 := erasure_copy_zero hQ (a := false) (b := true) (c := false) (Or.inr (by decide))
  have z2 := erasure_copy_zero hQ (a := false) (b := true) (c := true) (Or.inl (by decide))
  have z3 := erasure_copy_zero hQ (a := true) (b := false) (c := false) (Or.inl (by decide))
  have z4 := erasure_copy_zero hQ (a := true) (b := false) (c := true) (Or.inr (by decide))
  have e01 : law Q (fun z => (z.1, z.2.1)) (false, true) = Q (false, true, none) := by
    rw [law_option_first_pair, z1, z2]
    ring
  have e10 : law Q (fun z => (z.1, z.2.1)) (true, false) = Q (true, false, none) := by
    rw [law_option_first_pair, z3, z4]
    ring
  have m1 : ∀ a, law Q (fun z => (z.1, z.2.1)) (a, false) +
      law Q (fun z => (z.1, z.2.1)) (a, true) = 1 / 2 := by
    intro a
    rw [← rowMass_erasureChannel (δ := δ) a, ← law_first_eq hQ,
      law_fst_pair Q (fun z => z.1) (fun z => z.2.1) a, Fintype.sum_bool]
    ring
  have m2 : ∀ b, law Q (fun z => (z.1, z.2.1)) (false, b) +
      law Q (fun z => (z.1, z.2.1)) (true, b) = 1 / 2 := by
    intro b
    rw [← rowMass_erasureChannel (δ := δ) b, ← law_second_eq hQ,
      law_snd_pair Q (fun z => z.1) (fun z => z.2.1) b, Fintype.sum_bool]
    ring
  have n0 : ∀ a, Q (a, false, none) + Q (a, true, none) = δ / 2 := by
    intro a
    have := congrFun hQ.2.1 (a, none)
    rw [law_option_third_pair] at this
    simpa [erasureChannel] using this
  set s := Q (false, true, none) + Q (true, false, none) with hs
  have e1 : entropy Q (fun z => z.1) = log 2 := by
    rw [entropy_eq_sum_univ hμ.1, Fintype.sum_bool, law_first_eq hQ, law_first_eq hQ,
      rowMass_erasureChannel, rowMass_erasureChannel, negMulLog_half]
    ring
  have e2 : entropy Q (fun z => z.2.1) = log 2 := by
    rw [entropy_eq_sum_univ hμ.1, Fintype.sum_bool, law_second_eq hQ, law_second_eq hQ,
      rowMass_erasureChannel, rowMass_erasureChannel, negMulLog_half]
    ring
  have hm1 := m1 false
  have hm1' := m1 true
  have hm2 := m2 false
  rw [e01] at hm1
  rw [e10] at hm1' hm2
  have e12 : entropy Q (fun z => (z.1, z.2.1)) = log 2 + binEntropy s := by
    rw [entropy_eq_sum_univ hμ.1, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
      Fintype.sum_bool, e01, e10]
    have a00 : law Q (fun z => (z.1, z.2.1)) (false, false) = (1 - s) / 2 := by
      rw [hs]; linarith
    have a11 : law Q (fun z => (z.1, z.2.1)) (true, true) = (1 - s) / 2 := by
      rw [hs]; linarith
    have b01 : Q (false, true, none) = s / 2 := by rw [hs]; linarith
    have b10 : Q (true, false, none) = s / 2 := by rw [hs]; linarith
    rw [a00, a11, b01, b10, binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    have h3 := two_mul_negMulLog_half (t := s)
    have h4 := two_mul_negMulLog_half (t := 1 - s)
    linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold copyInfo mutualInfo
    rw [e1, e2, e12]
    ring
  · exact add_nonneg (hμ.1 _) (hμ.1 _)
  · have h0' := n0 false
    have h1' := n0 true
    have := hμ.1 (false, false, none)
    have := hμ.1 (true, true, none)
    rw [hs]
    linarith

def erasureCoupling (δ : ℝ) : Bool × Bool × Option Bool → ℝ
  | (a, b, some c) => if a = c ∧ b = c then (1 - δ) / 2 else 0
  | (a, b, none) => if a = b then 0 else δ / 2

theorem isCopyCoupling_erasureCoupling (h0 : 0 < δ) (h1 : δ < 1) :
    IsCopyCoupling (erasureChannel δ) (erasureCoupling δ) := by
  refine ⟨⟨fun z => ?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨a, b, y⟩ := z
    cases y with
    | none => simp only [erasureCoupling]; split_ifs <;> linarith
    | some c => simp only [erasureCoupling]; split_ifs <;> linarith
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_option, erasureCoupling]
    simp
    ring
  · funext z
    obtain ⟨a, y⟩ := z
    rw [law_option_third_pair]
    cases a <;> cases y with
    | none => simp [erasureCoupling, erasureChannel]
    | some c => cases c <;> simp [erasureCoupling, erasureChannel]
  · funext z
    obtain ⟨a, y⟩ := z
    rw [law_option_second_pair]
    cases a <;> cases y with
    | none => simp [erasureCoupling, erasureChannel]
    | some c => cases c <;> simp [erasureCoupling, erasureChannel]

theorem entropy_bound_erasureChannel (h0 : 0 < δ) (h1 : δ < 1) :
    2 * M (erasureChannel δ) - hX (erasureChannel δ) = (1 - 2 * δ) * log 2 := by
  have hP := isLaw_erasureChannel h0 h1
  have eX : hX (erasureChannel δ) = log 2 := by
    rw [hX, entropy_eq_sum_univ hP.1, Fintype.sum_bool, ← rowMass_eq_law, ← rowMass_eq_law,
      rowMass_erasureChannel, rowMass_erasureChannel, negMulLog_half]
    ring
  have hsnd : ∀ y, law (erasureChannel δ) Prod.snd y =
      erasureChannel δ (false, y) + erasureChannel δ (true, y) := by
    intro y
    rw [law_snd_pair (erasureChannel δ) Prod.fst Prod.snd y, law_pair_self, Fintype.sum_bool]
    ring
  have eY : hY (erasureChannel δ) = negMulLog δ + 2 * negMulLog ((1 - δ) / 2) := by
    rw [hY, entropy_eq_sum_univ hP.1, Fintype.sum_option, Fintype.sum_bool, hsnd, hsnd, hsnd]
    simp only [erasureChannel]
    simp
    ring
  have eXY : entropy (erasureChannel δ) (fun z => (z.1, z.2)) =
      2 * negMulLog (δ / 2) + 2 * negMulLog ((1 - δ) / 2) := by
    rw [entropy_eq_sum_univ hP.1, law_pair_self, Fintype.sum_prod_type, Fintype.sum_bool,
      Fintype.sum_option, Fintype.sum_option, Fintype.sum_bool, Fintype.sum_bool]
    simp only [erasureChannel]
    simp
    ring
  have hM : M (erasureChannel δ) = hX (erasureChannel δ) + hY (erasureChannel δ) -
      entropy (erasureChannel δ) (fun z => (z.1, z.2)) := rfl
  have h2 := two_mul_negMulLog_half (t := δ)
  rw [hM, eX, eY, eXY]
  linarith

theorem binEntropy_gt (h0 : 0 < δ) (h1 : δ < 1 / 2) : 2 * δ * log 2 < binEntropy δ := by
  have h := strictConcave_binEntropy.2 (show (0 : ℝ) ∈ Set.Icc 0 1 by simp)
    (show (2⁻¹ : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num) (by norm_num : (0 : ℝ) ≠ 2⁻¹)
    (show 0 < 1 - 2 * δ by linarith) (show 0 < 2 * δ by linarith)
    (by ring : 1 - 2 * δ + 2 * δ = 1)
  simp only [smul_eq_mul, binEntropy_zero, binEntropy_two_inv, mul_zero, zero_add] at h
  rw [show 2 * δ * 2⁻¹ = δ by ring] at h
  exact h

theorem erasure_row_bound :
  ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
    rowCopyBound (erasureChannel δ) = log 2 - binEntropy δ ∧
    rowCopyBound (erasureChannel δ) < 2 * M (erasureChannel δ) - hX (erasureChannel δ) ∧
    2 * M (erasureChannel δ) - hX (erasureChannel δ) = (1 - 2 * δ) * log 2 := by
  intro δ h0 h1
  have h1' : δ < 1 := by linarith
  have hP := isLaw_erasureChannel h0 h1'
  have hc := isCopyCoupling_erasureCoupling h0 h1'
  obtain ⟨ec, -, -⟩ := copyInfo_erasureChannel hc
  have hs : erasureCoupling δ (false, true, none) + erasureCoupling δ (true, false, none) = δ := by
    norm_num [erasureCoupling]
  rw [hs] at ec
  have hJ : rowCopyBound (erasureChannel δ) = log 2 - binEntropy δ := by
    refine le_antisymm ((rowCopyBound_le hc).trans ec.le) (le_rowCopyBound hP fun Q hQ => ?_)
    obtain ⟨e, hs0, hsδ⟩ := copyInfo_erasureChannel hQ
    rw [e]
    have := binEntropy_strictMonoOn.monotoneOn ⟨hs0, by linarith⟩
      ⟨h0.le, by linarith⟩ hsδ
    linarith
  have hb := binEntropy_gt h0 h1
  have he := entropy_bound_erasureChannel h0 h1'
  refine ⟨hJ, ?_, he⟩
  rw [hJ, he]
  linarith

end B0201
