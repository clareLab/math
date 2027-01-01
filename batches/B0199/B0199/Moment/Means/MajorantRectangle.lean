module

public import B0199.Moment.Arith.Conditions
public import B0198.Sums.Defs

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment.Arith NumberField Finset
open scoped BigOperators

theorem sum_image_extend {β γ M : Type*} [AddCommMonoid M] [DecidableEq γ] (s : Finset β)
    (q : β → γ) (hq : Set.InjOn q s) (f : β → M) :
    ∑ b ∈ s, f b =
      ∑ c ∈ s.image q, (if h : ∃ b ∈ s, q b = c then f h.choose else 0) := by
  rw [sum_image (fun x hx y hy hxy => hq hx hy hxy)]
  refine sum_congr rfl fun b hb => ?_
  have h : ∃ b' ∈ s, q b' = q b := ⟨b, hb, rfl⟩
  rw [dite_eq_left h]
  obtain ⟨h1, h2⟩ := h.choose_spec
  exact congrArg f (hq hb h1 h2.symm)

theorem sum_eq_sum_ite {α M : Type*} [Fintype α] [AddCommMonoid M] [DecidableEq α]
    (s : Finset α) (f : α → M) : ∑ a ∈ s, f a = ∑ a, if a ∈ s then f a else 0 := by
  rw [sum_ite_mem, univ_inter]

theorem rectangle_sum (hrect : Arith.GaloisRectangleP) (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (hin : CoreInputs p) (n : ℕ) (c : ℝ) (hc : 0 < c) : ∃ K₀ : ℝ, 0 < K₀ ∧
    ∀ (T L : Type) [Field T] [NumberField T] [Field L] [Algebra T L] [IsAlgClosure T L],
    Module.finrank ℚ T ≤ n → (∃ ζ : T, IsPrimitiveRoot ζ p) →
    ∀ (A B C₀ : ℝ), 2 ≤ A → 2 ≤ B → 1 ≤ C₀ →
    ∀ {α β : Type} (rows : Finset α) (cols : Finset β)
      (ψ : α → Gal(L/T) →* Multiplicative (ZMod p))
      (Z : α → Finset (PrimeIdeal T)) (q : β → PrimeIdeal T) (P : β → Ideal (𝓞 L))
      (φ : β → Gal(L/T)),
      (∀ a ∈ rows, IsLocallyConstant (ψ a)) →
      (∀ a ∈ rows, ∀ w : PrimeIdeal T, (p : 𝓞 T) ∈ w.asIdeal → w ∈ Z a) →
      (∀ a ∈ rows, ∀ w : PrimeIdeal T, w ∉ Z a → ∀ Q : Ideal (𝓞 L), Q.IsPrime →
        Q.LiesOver w.asIdeal → ∀ g ∈ Q.inertia Gal(L/T), ψ a g = 1) →
      (∀ a ∈ rows, (Ideal.absNorm (rayModulusP p (Z a)) : ℝ) ≤ A ^ C₀) →
      (∀ a ∈ rows, ∀ a' ∈ rows, a ≠ a' → ψ a ≠ ψ a') →
      Set.InjOn q cols →
      (∀ b ∈ cols, (P b).IsPrime ∧ (P b).LiesOver (q b).asIdeal ∧
        IsFrobenius L (q b) (P b) (φ b)) →
      (∀ b ∈ cols, ∀ a ∈ rows, q b ∉ Z a) →
      (∀ b ∈ cols, primeNorm (q b) ∈ Set.Icc B (2 * B)) →
      (rows.card : ℝ) ≤ c * A → (cols.card : ℝ) ≤ c * B →
      ∀ (u : α → ℂ) (v : β → ℂ), (∀ a ∈ rows, ‖u a‖ ≤ 1) → (∀ b ∈ cols, ‖v b‖ ≤ 1) →
      ‖∑ a ∈ rows, ∑ b ∈ cols, u a * v b * charValue p (ψ a (φ b))‖ ≤
        K₀ * A * B * ((1 + Real.log B) ^ n / Real.sqrt A +
          (absoluteDiscriminant T * A) ^ (20 * (n + 1 : ℝ) * (1 + C₀)) /
            B ^ (1 / 4 : ℝ)) := by
  classical
  obtain ⟨K₀, hK₀, h⟩ := hrect p hp hin n c hc
  refine ⟨K₀, hK₀, ?_⟩
  intro T L _ _ _ _ _ hn hζ A B C₀ hA hB hC α β rows cols ψ Z q P φ hcont hdy hram hmod hsep
    hinj hfrob hZ hnorm hr hs u v hu hv
  let e := rows.equivFin
  let r := rows.card
  let ψ' : Fin r → Gal(L/T) →* Multiplicative (ZMod p) := fun i => ψ (e.symm i)
  let Z' : Fin r → Finset (PrimeIdeal T) := fun i => Z (e.symm i)
  let u' : Fin r → ℂ := fun i => u (e.symm i)
  let s := cols.image q
  let P' : PrimeIdeal T → Ideal (𝓞 L) := fun w =>
    if hw : ∃ b ∈ cols, q b = w then P hw.choose else ⊥
  let φ' : PrimeIdeal T → Gal(L/T) := fun w =>
    if hw : ∃ b ∈ cols, q b = w then φ hw.choose else 1
  let v' : PrimeIdeal T → ℂ := fun w =>
    if hw : ∃ b ∈ cols, q b = w then v hw.choose else 0
  have eP : ∀ w (hw : ∃ b ∈ cols, q b = w), P' w = P hw.choose :=
    fun w hw => dite_eq_left hw
  have eφ : ∀ w (hw : ∃ b ∈ cols, q b = w), φ' w = φ hw.choose :=
    fun w hw => dite_eq_left hw
  have ev : ∀ w (hw : ∃ b ∈ cols, q b = w), v' w = v hw.choose :=
    fun w hw => dite_eq_left hw
  have ev0 : ∀ w, ¬(∃ b ∈ cols, q b = w) → v' w = 0 :=
    fun w hw => dite_eq_right hw
  have pick : ∀ w ∈ s, ∃ hw : ∃ b ∈ cols, q b = w, hw.choose ∈ cols ∧ q hw.choose = w := by
    intro w hw
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hw
    have hw' : ∃ b' ∈ cols, q b' = q b := ⟨b, hb, rfl⟩
    exact ⟨hw', hw'.choose_spec⟩
  have key := h T L hn hζ A B C₀ hA hB hC r ψ' Z' (fun i => hcont _ (e.symm i).2)
    (fun i => hdy _ (e.symm i).2) (fun i => hram _ (e.symm i).2) (fun i => hmod _ (e.symm i).2)
    (fun i j hij => hsep _ (e.symm i).2 _ (e.symm j).2
      (fun he => hij (e.symm.injective (Subtype.ext he))))
    s P' φ' (fun w hw => by
      obtain ⟨hw', hm, hq⟩ := pick w hw
      have := hfrob _ hm
      rw [hq] at this
      rw [eP w hw', eφ w hw']
      exact this)
    (fun w hw i => by
      obtain ⟨hw', hm, hq⟩ := pick w hw
      have := hZ _ hm _ (e.symm i).2
      rwa [hq] at this)
    (fun w hw => by
      obtain ⟨hw', hm, hq⟩ := pick w hw
      have := hnorm _ hm
      rwa [hq] at this)
    hr ((Nat.cast_le.mpr card_image_le).trans hs)
    u' v' (fun i => hu _ (e.symm i).2) (fun w hw => by
      obtain ⟨hw', hm, -⟩ := pick w hw
      rw [ev w hw']
      exact hv _ hm)
  refine le_of_eq_of_le (congrArg _ ?_) key
  rw [← sum_coe_sort rows, ← e.symm.sum_comp]
  refine Fintype.sum_congr _ _ fun i => ?_
  rw [sum_image_extend cols q hinj]
  refine sum_congr rfl fun w _ => ?_
  by_cases hw : ∃ b ∈ cols, q b = w
  · rw [dite_eq_left hw, ev w hw, eφ w hw]
  · rw [dite_eq_right hw, ev0 w hw, mul_zero, zero_mul]

theorem rectangle_majorant (hrect : Arith.GaloisRectangleP) (p : ℕ) [Fact p.Prime]
    (hp : p ≠ 2) (hin : CoreInputs p) (n : ℕ) (c : ℝ) (hc : 0 < c) : ∃ K₀ : ℝ, 0 < K₀ ∧
    ∀ (T L : Type) [Field T] [NumberField T] [Field L] [Algebra T L] [IsAlgClosure T L],
    Module.finrank ℚ T ≤ n → (∃ ζ : T, IsPrimitiveRoot ζ p) →
    ∀ (A B C₀ : ℝ), 2 ≤ A → 2 ≤ B → 1 ≤ C₀ →
    ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      (rows : Finset α) (cols : Finset β)
      (ψ : α → Gal(L/T) →* Multiplicative (ZMod p)) (Z : α → Finset (PrimeIdeal T))
      (q : β → PrimeIdeal T) (P : β → Ideal (𝓞 L)) (φ : β → Gal(L/T)),
      (∀ a ∈ rows, IsLocallyConstant (ψ a)) →
      (∀ a ∈ rows, ∀ w : PrimeIdeal T, (p : 𝓞 T) ∈ w.asIdeal → w ∈ Z a) →
      (∀ a ∈ rows, ∀ w : PrimeIdeal T, w ∉ Z a → ∀ Q : Ideal (𝓞 L), Q.IsPrime →
        Q.LiesOver w.asIdeal → ∀ g ∈ Q.inertia Gal(L/T), ψ a g = 1) →
      (∀ a ∈ rows, (Ideal.absNorm (rayModulusP p (Z a)) : ℝ) ≤ A ^ C₀) →
      (∀ a ∈ rows, ∀ a' ∈ rows, a ≠ a' → ψ a ≠ ψ a') →
      Set.InjOn q cols →
      (∀ b ∈ cols, (P b).IsPrime ∧ (P b).LiesOver (q b).asIdeal ∧
        IsFrobenius L (q b) (P b) (φ b)) →
      (∀ b ∈ cols, ∀ a ∈ rows, q b ∉ Z a) →
      (∀ b ∈ cols, primeNorm (q b) ∈ Set.Icc B (2 * B)) →
      (rows.card : ℝ) ≤ c * A → (cols.card : ℝ) ≤ c * B →
      B0198.Sums.majorant (fun a b => if a ∈ rows ∧ b ∈ cols then
          charValue p (ψ a (φ b)) else 0)
        (K₀ * A * B * ((1 + Real.log B) ^ n / Real.sqrt A +
          (absoluteDiscriminant T * A) ^ (20 * (n + 1 : ℝ) * (1 + C₀)) /
            B ^ (1 / 4 : ℝ)) / (Fintype.card α * Fintype.card β)) := by
  obtain ⟨K₀, hK₀, h⟩ := rectangle_sum hrect p hp hin n c hc
  refine ⟨K₀, hK₀, ?_⟩
  intro T L _ _ _ _ _ hn hζ A B C₀ hA hB hC α β _ _ _ _ rows cols ψ Z q P φ hcont hdy hram
    hmod hsep hinj hfrob hZ hnorm hr hs u v hu hv
  have key := h T L hn hζ A B C₀ hA hB hC rows cols ψ Z q P φ hcont hdy hram hmod hsep hinj
    hfrob hZ hnorm hr hs u v (fun a _ => hu a) (fun b _ => hv b)
  have hsum : (𝔼 a, 𝔼 b, u a * v b * (if a ∈ rows ∧ b ∈ cols then
      charValue p (ψ a (φ b)) else 0)) =
      (∑ a ∈ rows, ∑ b ∈ cols, u a * v b * charValue p (ψ a (φ b))) /
        ((Fintype.card α : ℂ) * Fintype.card β) := by
    simp only [Fintype.expect_eq_sum_div_card, ← sum_div, div_div]
    refine congrArg₂ _ ?_ (mul_comm _ _)
    rw [sum_eq_sum_ite rows]
    refine sum_congr rfl fun a _ => ?_
    by_cases ha : a ∈ rows
    · rw [ite_eq_left ha, sum_eq_sum_ite cols]
      exact sum_congr rfl fun b _ => by by_cases hb : b ∈ cols <;> simp [ha, hb]
    · rw [ite_eq_right ha]
      exact sum_eq_zero fun b _ => by simp [ha]
  rw [hsum, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right key (by positivity)

end B0199.Moment.Means
