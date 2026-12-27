module

public import B0078.Modules.Sections

@[expose] public section

open Module

namespace B0078

noncomputable section

namespace Curve

open IsDedekindDomain KMod

variable (p : HeightOneSpectrum R)

abbrev pointDiv : Divisor := Finsupp.single (some p) 1

def divN₁ : Divisor := -(2 • oD) - pointDiv p

def divN₂ : Divisor := 3 • oD

def divChain (i : ℕ) : Divisor := (-(i : ℤ) - 1) • oD + (i : ℤ) • pointDiv p

def divChainMid (i : ℕ) : Divisor := (1 - (i : ℤ)) • oD + ((i : ℤ) + 1) • pointDiv p

lemma deg_pointDiv : deg (pointDiv p) = 1 := deg_single _ 1

lemma deg_divN₁ : deg (divN₁ p) = -3 := by
  simp only [divN₁, map_sub, map_neg, map_nsmul, deg_oD, deg_pointDiv, nsmul_eq_mul]; norm_num

lemma deg_divN₂ : deg divN₂ = 3 := by
  simp only [divN₂, map_nsmul, deg_oD, nsmul_eq_mul]; norm_num

lemma deg_divChain (i : ℕ) : deg (divChain p i) = -1 := by
  simp only [divChain, map_add, map_zsmul, deg_oD, deg_pointDiv, smul_eq_mul]; ring

lemma deg_divChainMid (i : ℕ) : deg (divChainMid p i) = 2 := by
  simp only [divChainMid, map_add, map_zsmul, deg_oD, deg_pointDiv, smul_eq_mul]; ring

lemma divChain_sub_divN₁ (i : ℕ) : 0 + divChain p i - divN₁ p = divChainMid p i := by
  ext q
  simp only [divChain, divN₁, divChainMid, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.coe_zero,
    Pi.zero_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul, nsmul_eq_mul]
  push_cast; ring

lemma divChainMid_sub_divChain (i : ℕ) : 0 + divChainMid p i - divChain p (i + 1) = divN₂ := by
  ext q
  simp only [divChain, divN₂, divChainMid, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.coe_zero,
    Pi.zero_apply, Finsupp.smul_apply, smul_eq_mul, nsmul_eq_mul]
  push_cast; ring

lemma val_eq_of_not_mem {D : Divisor} {q : Place} {s : K} (hs : s ∈ L D)
    (hs' : s ∉ L (D - Finsupp.single q 1)) : val q s = WithZero.exp (D q) := by
  have h := eq_exp_of_mem_add_single (D := D - Finsupp.single q 1) (q := q)
    (by rwa [sub_add_cancel]) hs'
  rw [h]
  congr 1
  simp

lemma exists_not_mem_two {D : Divisor} (hD : 2 ≤ deg D) (q₁ q₂ : Place) :
    ∃ s ∈ L D, s ∉ L (D - Finsupp.single q₁ 1) ∧ s ∉ L (D - Finsupp.single q₂ 1) := by
  obtain ⟨a, ha, ha'⟩ := IsConcreteLE.exists_of_lt (L_sub_single_lt hD q₁)
  obtain ⟨b, hb, hb'⟩ := IsConcreteLE.exists_of_lt (L_sub_single_lt hD q₂)
  by_cases h1 : a ∈ L (D - Finsupp.single q₂ 1)
  · by_cases h2 : b ∈ L (D - Finsupp.single q₁ 1)
    · refine ⟨a + b, add_mem ha hb, fun h => ha' ?_, fun h => hb' ?_⟩
      · simpa using sub_mem h h2
      · simpa using sub_mem h h1
    · exact ⟨b, hb, h2, hb'⟩
  · exact ⟨a, ha, ha', h1⟩

lemma exists_single_zero {E : Divisor} (hE : deg E = 1) {g : K} (hg : g ∈ L E) (hg0 : g ≠ 0) :
    ∃ w : Place, ∀ q, q ≠ w → val q g = WithZero.exp (E q) := by
  have hZ := (mem_L_iff hg0).mp hg
  have hdeg : deg (divOf g + E) = 1 := by rw [map_add, deg_divOf hg0, hE, zero_add]
  obtain ⟨w, hw⟩ := exists_pos_of_nonneg_of_deg_pos hZ (by rw [hdeg]; exact one_pos)
  have hZ' : 0 ≤ divOf g + E - Finsupp.single w 1 := by
    rw [Finsupp.le_def]; intro q
    have := Finsupp.le_def.mp hZ q
    by_cases h : q = w
    · subst h; simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same,
        Finsupp.coe_zero, Pi.zero_apply]; omega
    · simpa [Finsupp.single_eq_of_ne h] using this
  have h0 := eq_zero_of_nonneg_of_deg_eq_zero hZ' (by rw [map_sub, hdeg, deg_single]; norm_num)
  refine ⟨w, fun q hq => ?_⟩
  have e := congrArg (fun D : Divisor => D q) h0
  simp only [Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply, divOf_apply,
    Finsupp.single_eq_of_ne hq, sub_zero, Finsupp.coe_zero, Pi.zero_apply] at e
  rw [val_eq_exp_ord q hg0]
  congr 1
  omega

def sesCongr {D D' : Divisor} {V W : KMod} (h : D = D') (s : SES (F D) V W) : SES (F D') V W :=
  h ▸ s

lemma neg_divN₁_nonneg : (0 : Divisor) ≤ 0 - divN₁ p := by
  rw [Finsupp.le_def]; intro q
  simp only [divN₁, Finsupp.sub_apply, Finsupp.coe_zero, Pi.zero_apply, Finsupp.neg_apply,
    Finsupp.smul_apply, nsmul_eq_mul]
  have h1 := Finsupp.le_def.mp oD_nonneg q
  have h2 := Finsupp.le_def.mp (single_nonneg (some p)) q
  simp only [Finsupp.coe_zero, Pi.zero_apply] at h1 h2
  push_cast; linarith

theorem ses₁ (i : ℕ) :
    Nonempty (SES (F (divChainMid p i)) (sum (F 0) (F (divChain p i))) (F (divN₁ p))) := by
  obtain ⟨s, hs, hso, hsp⟩ := exists_not_mem_two (deg_divChainMid p i).ge none (some p)
  have h₂ : s ∈ L (divChain p i - divN₁ p) := by
    rwa [show divChain p i - divN₁ p = divChainMid p i by rw [← divChain_sub_divN₁ p i, zero_add]]
  have h₁ : (1 : K) ∈ L (0 - divN₁ p) := one_mem_L (neg_divN₁_nonneg p)
  have hs0 : s ≠ 0 := fun h => hso (h ▸ Submodule.zero_mem _)
  have hz : NoCommonZero 1 (0 - divN₁ p) s (divChain p i - divN₁ p) := by
    intro q
    rw [show divChain p i - divN₁ p = divChainMid p i by rw [← divChain_sub_divN₁ p i, zero_add]]
    cases q with
    | none => exact Or.inr (val_eq_of_not_mem hs hso)
    | some v =>
      by_cases hv : v = p
      · subst hv; exact Or.inr (val_eq_of_not_mem hs hsp)
      · left
        rw [Valuation.map_one]
        have : (0 - divN₁ p) (some v) = 0 := by
          simp [divN₁, oD, hv]
        rw [this, WithZero.exp_zero]
  have e1 : deg (6 • oD - (0 + divChain p i - divN₁ p)) = 4 := by
    rw [divChain_sub_divN₁, map_sub, map_nsmul, deg_oD, deg_divChainMid]; norm_num
  have e2 : deg (9 • oD - (0 + divChain p i - divN₁ p)) = 7 := by
    rw [divChain_sub_divN₁, map_sub, map_nsmul, deg_oD, deg_divChainMid]; norm_num
  have e3 : deg (6 • oD - (0 : Divisor)) = 6 := by
    rw [sub_zero, map_nsmul, deg_oD]; norm_num
  have e4 : deg (9 • oD - (0 : Divisor)) = 9 := by
    rw [sub_zero, map_nsmul, deg_oD]; norm_num
  have e5 : deg (6 • oD - divChain p i) = 7 := by
    rw [map_sub, map_nsmul, deg_oD, deg_divChain]; norm_num
  have e6 : deg (9 • oD - divChain p i) = 10 := by
    rw [map_sub, map_nsmul, deg_oD, deg_divChain]; norm_num
  exact ⟨sesCongr (divChain_sub_divN₁ p i) (twoSectionSES h₁ h₂ one_ne_zero hs0 hz
    ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩)⟩

theorem ses₂ (i : ℕ) :
    Nonempty (SES (F divN₂) (sum (F 0) (F (divChainMid p i))) (F (divChain p (i + 1)))) := by
  have hdegE : deg (0 - divChain p (i + 1)) = 1 := by rw [zero_sub, map_neg, deg_divChain]; norm_num
  have hL : L (0 - divChain p (i + 1)) ≠ ⊥ := by
    intro h
    have := finrank_L (D := 0 - divChain p (i + 1)) (by rw [hdegE])
    rw [h, finrank_bot, hdegE] at this
    norm_num at this
  obtain ⟨g, hg, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL
  obtain ⟨w, hw⟩ := exists_single_zero hdegE hg hg0
  have hdeg3 : 2 ≤ deg (3 • oD : Divisor) := by rw [map_nsmul, deg_oD]; norm_num
  obtain ⟨t, ht, htw⟩ := IsConcreteLE.exists_of_lt (L_sub_single_lt hdeg3 w)
  have hη : divChainMid p i - divChain p (i + 1) = 3 • oD := by
    have := divChainMid_sub_divChain p i
    rw [zero_add] at this
    exact this
  have h₂ : t ∈ L (divChainMid p i - divChain p (i + 1)) := by rwa [hη]
  have ht0 : t ≠ 0 := fun h => htw (h ▸ Submodule.zero_mem _)
  have hz : NoCommonZero g (0 - divChain p (i + 1)) t (divChainMid p i - divChain p (i + 1)) := by
    intro q
    by_cases hq : q = w
    · subst hq; right; rw [hη]; exact val_eq_of_not_mem ht htw
    · exact Or.inl (hw q hq)
  have e1 : deg (6 • oD - (0 + divChainMid p i - divChain p (i + 1))) = 3 := by
    rw [divChainMid_sub_divChain, divN₂, map_sub, map_nsmul, map_nsmul, deg_oD]; norm_num
  have e2 : deg (9 • oD - (0 + divChainMid p i - divChain p (i + 1))) = 6 := by
    rw [divChainMid_sub_divChain, divN₂, map_sub, map_nsmul, map_nsmul, deg_oD]; norm_num
  have e3 : deg (6 • oD - (0 : Divisor)) = 6 := by
    rw [sub_zero, map_nsmul, deg_oD]; norm_num
  have e4 : deg (9 • oD - (0 : Divisor)) = 9 := by
    rw [sub_zero, map_nsmul, deg_oD]; norm_num
  have e5 : deg (6 • oD - divChainMid p i) = 4 := by
    rw [map_sub, map_nsmul, deg_oD, deg_divChainMid]; norm_num
  have e6 : deg (9 • oD - divChainMid p i) = 7 := by
    rw [map_sub, map_nsmul, deg_oD, deg_divChainMid]; norm_num
  exact ⟨sesCongr (divChainMid_sub_divChain p i) (twoSectionSES hg h₂ hg0 ht0 hz
    ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩)⟩

lemma finrank_chain₀ (i : ℕ) : finrank ℂ (F (divChain p i)).V₀ = 7 := by
  have := finrank_F₀ (D := divChain p i) (by rw [deg_divChain]; norm_num)
  rw [deg_divChain] at this; omega

lemma finrank_chain₁ (i : ℕ) : finrank ℂ (F (divChain p i)).V₁ = 10 := by
  have := finrank_F₁ (D := divChain p i) (by rw [deg_divChain]; norm_num)
  rw [deg_divChain] at this; omega

lemma telescope {a b C : ℕ} (c : ℕ → ℕ) (hstep : ∀ i, 2 * a + c i ≤ b + c (i + 1))
    (hC : ∀ i, c i ≤ C) : 2 * a ≤ b := by
  have key : ∀ k : ℕ, k * (2 * a) + c 0 ≤ k * b + c k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := hstep k
      rw [add_one_mul, add_one_mul]
      linarith
  apply KMod.le_of_forall_mul_le (2 * a) b C
  intro k _
  have := key k
  have := hC k
  linarith

theorem hom_order_right (X : KMod) :
    hdim X (sum (F 0) (F 0)) ≤ hdim X (sum (F (divN₁ p)) (F divN₂)) := by
  rw [hdim_sum_right, hdim_sum_right]
  have h := telescope (a := hdim X (F 0)) (b := hdim X (F (divN₁ p)) + hdim X (F divN₂))
    (C := finrank ℂ X.V₀ * 7 + finrank ℂ X.V₁ * 10) (fun i => hdim X (F (divChain p i)))
    (fun i => by
      obtain ⟨s₁⟩ := ses₁ p i
      obtain ⟨s₂⟩ := ses₂ p i
      have h1 := hdim_le_of_ses X s₁
      have h2 := hdim_le_of_ses X s₂
      rw [hdim_sum_right] at h1 h2
      omega)
    (fun i => by
      have := hdim_le X (F (divChain p i))
      rwa [finrank_chain₀, finrank_chain₁] at this)
  omega

theorem hom_order_left (X : KMod) :
    hdim (sum (F 0) (F 0)) X ≤ hdim (sum (F (divN₁ p)) (F divN₂)) X := by
  rw [hdim_sum_left, hdim_sum_left]
  have h := telescope (a := hdim (F 0) X) (b := hdim (F (divN₁ p)) X + hdim (F divN₂) X)
    (C := 7 * finrank ℂ X.V₀ + 10 * finrank ℂ X.V₁) (fun i => hdim (F (divChain p i)) X)
    (fun i => by
      obtain ⟨s₁⟩ := ses₁ p i
      obtain ⟨s₂⟩ := ses₂ p i
      have h1 := hdim_le_of_ses' X s₁
      have h2 := hdim_le_of_ses' X s₂
      rw [hdim_sum_left] at h1 h2
      omega)
    (fun i => by
      have := hdim_le (F (divChain p i)) X
      rwa [finrank_chain₀, finrank_chain₁] at this)
  omega

end Curve

end

end B0078
