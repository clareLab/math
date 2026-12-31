module

public import B0198.Moment.Arith.Conditions
public import B0198.Sums.Defs

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField Finset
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

theorem rectangle_sum (hrect : B0198.Moment.Arith.GaloisRectangleDyadic) (n : ℕ) (c : ℝ)
    (hc : 0 < c) : ∃ K₀ : ℝ, 0 < K₀ ∧
    ∀ (T L : Type) [Field T] [NumberField T] [Field L] [Algebra T L] [IsAlgClosure T L],
    Module.finrank ℚ T ≤ n →
    ∀ (A B C₀ : ℝ), 2 ≤ A → 2 ≤ B → 1 ≤ C₀ →
    ∀ {α β : Type} (rows : Finset α) (cols : Finset β) (ψ : α → Gal(L/T) →* ℤˣ)
      (Z : α → Finset (PrimeIdeal T)) (q : β → PrimeIdeal T) (P : β → Ideal (𝓞 L))
      (φ : β → Gal(L/T)),
      (∀ a ∈ rows, Continuous (ψ a)) →
      (∀ a ∈ rows, ∀ p : PrimeIdeal T, (2 : 𝓞 T) ∈ p.asIdeal → p ∈ Z a) →
      (∀ a ∈ rows, ∀ p : PrimeIdeal T, p ∉ Z a → ∀ Q : Ideal (𝓞 L), Q.IsPrime →
        Q.LiesOver p.asIdeal → ∀ g ∈ Q.inertia Gal(L/T), ψ a g = 1) →
      (∀ a ∈ rows, (Ideal.absNorm (rayModulus (Z a)) : ℝ) ≤ A ^ C₀) →
      (∀ a ∈ rows, ∀ a' ∈ rows, a ≠ a' → ∃ g, ψ a g ≠ ψ a' g) →
      Set.InjOn q cols →
      (∀ b ∈ cols, (P b).IsPrime ∧ (P b).LiesOver (q b).asIdeal ∧
        IsFrobenius L (q b) (P b) (φ b)) →
      (∀ b ∈ cols, ∀ a ∈ rows, q b ∉ Z a) →
      (∀ b ∈ cols, primeNorm (q b) ∈ Set.Icc B (2 * B)) →
      (rows.card : ℝ) ≤ c * A → (cols.card : ℝ) ≤ c * B →
      ∀ (u : α → ℂ) (v : β → ℂ), (∀ a ∈ rows, ‖u a‖ ≤ 1) → (∀ b ∈ cols, ‖v b‖ ≤ 1) →
      ‖∑ a ∈ rows, ∑ b ∈ cols, u a * v b * (((ψ a (φ b) : ℤˣ) : ℤ) : ℂ)‖ ≤
        K₀ * A * B * ((1 + Real.log B) ^ n / Real.sqrt A +
          (absoluteDiscriminant T * A) ^ (20 * (n + 1 : ℝ) * (1 + C₀)) /
            B ^ (1 / 4 : ℝ)) := by
  classical
  obtain ⟨K₀, hK₀, h⟩ := hrect n c hc
  refine ⟨K₀, hK₀, ?_⟩
  intro T L _ _ _ _ _ hn A B C₀ hA hB hC α β rows cols ψ Z q P φ hcont hdy hram hmod hsep
    hinj hfrob hZ hnorm hr hs u v hu hv
  let e := rows.equivFin
  let r := rows.card
  let ψ' : Fin r → Gal(L/T) →* ℤˣ := fun i => ψ (e.symm i)
  let Z' : Fin r → Finset (PrimeIdeal T) := fun i => Z (e.symm i)
  let u' : Fin r → ℂ := fun i => u (e.symm i)
  let s := cols.image q
  let P' : PrimeIdeal T → Ideal (𝓞 L) := fun p =>
    if hp : ∃ b ∈ cols, q b = p then P hp.choose else ⊥
  let φ' : PrimeIdeal T → Gal(L/T) := fun p =>
    if hp : ∃ b ∈ cols, q b = p then φ hp.choose else 1
  let v' : PrimeIdeal T → ℂ := fun p =>
    if hp : ∃ b ∈ cols, q b = p then v hp.choose else 0
  have eP : ∀ p (hp : ∃ b ∈ cols, q b = p), P' p = P hp.choose :=
    fun p hp => dite_eq_left hp
  have eφ : ∀ p (hp : ∃ b ∈ cols, q b = p), φ' p = φ hp.choose :=
    fun p hp => dite_eq_left hp
  have ev : ∀ p (hp : ∃ b ∈ cols, q b = p), v' p = v hp.choose :=
    fun p hp => dite_eq_left hp
  have ev0 : ∀ p, ¬(∃ b ∈ cols, q b = p) → v' p = 0 :=
    fun p hp => dite_eq_right hp
  have pick : ∀ p ∈ s, ∃ hp : ∃ b ∈ cols, q b = p, hp.choose ∈ cols ∧ q hp.choose = p := by
    intro p hp
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hp
    have hp' : ∃ b' ∈ cols, q b' = q b := ⟨b, hb, rfl⟩
    exact ⟨hp', hp'.choose_spec⟩
  have key := h T L hn A B C₀ hA hB hC r ψ' Z' (fun i => hcont _ (e.symm i).2)
    (fun i => hdy _ (e.symm i).2) (fun i => hram _ (e.symm i).2) (fun i => hmod _ (e.symm i).2)
    (fun i j hij => hsep _ (e.symm i).2 _ (e.symm j).2
      (fun he => hij (e.symm.injective (Subtype.ext he))))
    s P' φ' (fun p hp => by
      obtain ⟨hp', hm, hq⟩ := pick p hp
      have := hfrob _ hm
      rw [hq] at this
      rw [eP p hp', eφ p hp']
      exact this)
    (fun p hp i => by
      obtain ⟨hp', hm, hq⟩ := pick p hp
      have := hZ _ hm _ (e.symm i).2
      rwa [hq] at this)
    (fun p hp => by
      obtain ⟨hp', hm, hq⟩ := pick p hp
      have := hnorm _ hm
      rwa [hq] at this)
    hr ((Nat.cast_le.mpr card_image_le).trans hs)
    u' v' (fun i => hu _ (e.symm i).2) (fun p hp => by
      obtain ⟨hp', hm, -⟩ := pick p hp
      rw [ev p hp']
      exact hv _ hm)
  refine le_of_eq_of_le (congrArg _ ?_) key
  rw [← sum_coe_sort rows, ← e.symm.sum_comp]
  refine Fintype.sum_congr _ _ fun i => ?_
  rw [sum_image_extend cols q hinj]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : ∃ b ∈ cols, q b = p
  · rw [dite_eq_left hp, ev p hp, eφ p hp]
  · rw [dite_eq_right hp, ev0 p hp, mul_zero, zero_mul]

theorem rectangle_majorant (hrect : B0198.Moment.Arith.GaloisRectangleDyadic) (n : ℕ) (c : ℝ)
    (hc : 0 < c) : ∃ K₀ : ℝ, 0 < K₀ ∧
    ∀ (T L : Type) [Field T] [NumberField T] [Field L] [Algebra T L] [IsAlgClosure T L],
    Module.finrank ℚ T ≤ n →
    ∀ (A B C₀ : ℝ), 2 ≤ A → 2 ≤ B → 1 ≤ C₀ →
    ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      (rows : Finset α) (cols : Finset β)
      (ψ : α → Gal(L/T) →* ℤˣ) (Z : α → Finset (PrimeIdeal T)) (q : β → PrimeIdeal T)
      (P : β → Ideal (𝓞 L)) (φ : β → Gal(L/T)),
      (∀ a ∈ rows, Continuous (ψ a)) →
      (∀ a ∈ rows, ∀ p : PrimeIdeal T, (2 : 𝓞 T) ∈ p.asIdeal → p ∈ Z a) →
      (∀ a ∈ rows, ∀ p : PrimeIdeal T, p ∉ Z a → ∀ Q : Ideal (𝓞 L), Q.IsPrime →
        Q.LiesOver p.asIdeal → ∀ g ∈ Q.inertia Gal(L/T), ψ a g = 1) →
      (∀ a ∈ rows, (Ideal.absNorm (rayModulus (Z a)) : ℝ) ≤ A ^ C₀) →
      (∀ a ∈ rows, ∀ a' ∈ rows, a ≠ a' → ∃ g, ψ a g ≠ ψ a' g) →
      Set.InjOn q cols →
      (∀ b ∈ cols, (P b).IsPrime ∧ (P b).LiesOver (q b).asIdeal ∧
        IsFrobenius L (q b) (P b) (φ b)) →
      (∀ b ∈ cols, ∀ a ∈ rows, q b ∉ Z a) →
      (∀ b ∈ cols, primeNorm (q b) ∈ Set.Icc B (2 * B)) →
      (rows.card : ℝ) ≤ c * A → (cols.card : ℝ) ≤ c * B →
      B0198.Sums.majorant (fun a b => if a ∈ rows ∧ b ∈ cols then
          (((ψ a (φ b) : ℤˣ) : ℤ) : ℂ) else 0)
        (K₀ * A * B * ((1 + Real.log B) ^ n / Real.sqrt A +
          (absoluteDiscriminant T * A) ^ (20 * (n + 1 : ℝ) * (1 + C₀)) /
            B ^ (1 / 4 : ℝ)) / (Fintype.card α * Fintype.card β)) := by
  obtain ⟨K₀, hK₀, h⟩ := rectangle_sum hrect n c hc
  refine ⟨K₀, hK₀, ?_⟩
  intro T L _ _ _ _ _ hn A B C₀ hA hB hC α β _ _ _ _ rows cols ψ Z q P φ hcont hdy hram hmod hsep
    hinj hfrob hZ hnorm hr hs u v hu hv
  have key := h T L hn A B C₀ hA hB hC rows cols ψ Z q P φ hcont hdy hram hmod hsep hinj hfrob
    hZ hnorm hr hs u v (fun a _ => hu a) (fun b _ => hv b)
  have hsum : (𝔼 a, 𝔼 b, u a * v b * (if a ∈ rows ∧ b ∈ cols then
      (((ψ a (φ b) : ℤˣ) : ℤ) : ℂ) else 0)) =
      (∑ a ∈ rows, ∑ b ∈ cols, u a * v b * (((ψ a (φ b) : ℤˣ) : ℤ) : ℂ)) /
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

end B0198.Moment.Means
