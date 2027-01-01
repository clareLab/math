module

public import B0199.Moment.Arith.Conditions
public import B0198.RamifiedCharacters.Core.FrobeniusRectangle
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

@[expose] public section

noncomputable section

namespace B0199.Moment.Main

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField

theorem charValue_ofAdd (p : ℕ) [Fact p.Prime] (x : ZMod p) :
    Arith.charValue p (Multiplicative.ofAdd x) = (ZMod.stdAddChar x : ℂ) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  rfl

theorem rectangle_sum_p (hrect : Arith.GaloisRectangleP) (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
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
      (∀ a ∈ rows, (Ideal.absNorm (Arith.rayModulusP p (Z a)) : ℝ) ≤ A ^ C₀) →
      (∀ a ∈ rows, ∀ a' ∈ rows, a ≠ a' → ∃ g, ψ a g ≠ ψ a' g) →
      Set.InjOn q cols →
      (∀ b ∈ cols, (P b).IsPrime ∧ (P b).LiesOver (q b).asIdeal ∧
        IsFrobenius L (q b) (P b) (φ b)) →
      (∀ b ∈ cols, ∀ a ∈ rows, q b ∉ Z a) →
      (∀ b ∈ cols, primeNorm (q b) ∈ Set.Icc B (2 * B)) →
      (rows.card : ℝ) ≤ c * A → (cols.card : ℝ) ≤ c * B →
      ∀ (u : α → ℂ) (v : β → ℂ), (∀ a ∈ rows, ‖u a‖ ≤ 1) → (∀ b ∈ cols, ‖v b‖ ≤ 1) →
      ‖∑ a ∈ rows, ∑ b ∈ cols, u a * v b * Arith.charValue p (ψ a (φ b))‖ ≤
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
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hw
    have hw' : ∃ b' ∈ cols, q b' = q b := ⟨b, hb, rfl⟩
    exact ⟨hw', hw'.choose_spec⟩
  have key := h T L hn hζ A B C₀ hA hB hC r ψ' Z' (fun i => hcont _ (e.symm i).2)
    (fun i => hdy _ (e.symm i).2) (fun i => hram _ (e.symm i).2) (fun i => hmod _ (e.symm i).2)
    (fun i j hij hψ => by
      obtain ⟨g, hg⟩ := hsep _ (e.symm i).2 _ (e.symm j).2
        (fun he => hij (e.symm.injective (Subtype.ext he)))
      exact hg (DFunLike.congr_fun hψ g))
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
    hr ((Nat.cast_le.mpr Finset.card_image_le).trans hs)
    u' v' (fun i => hu _ (e.symm i).2) (fun w hw => by
      obtain ⟨hw', hm, -⟩ := pick w hw
      rw [ev w hw']
      exact hv _ hm)
  refine le_of_eq_of_le (congrArg _ ?_) key
  rw [← Finset.sum_coe_sort rows, ← e.symm.sum_comp]
  refine Fintype.sum_congr _ _ fun i => ?_
  rw [B0198.Moment.sum_image_extend cols q hinj]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : ∃ b ∈ cols, q b = w
  · rw [dite_eq_left hw, ev w hw, eφ w hw]
  · rw [dite_eq_right hw, ev0 w hw, mul_zero, zero_mul]

section Characters

variable (p : ℕ) {F L : Type} [Field F] [Field L] [Algebra F L]

def restrictionCharacter (K : IntermediateField F L) (ψ : Gal(L/F) → ZMod p)
    (hψ : ∀ g ∈ K.fixingSubgroup, ∀ h ∈ K.fixingSubgroup, ψ (g * h) = ψ g + ψ h) :
    Gal(L/K) →* Multiplicative (ZMod p) :=
  MonoidHom.mk' (fun σ => Multiplicative.ofAdd (ψ (K.fixingSubgroupEquiv.symm σ).1))
    fun σ τ => by
      simp only [map_mul, Subgroup.coe_mul]
      rw [hψ _ (K.fixingSubgroupEquiv.symm σ).2 _ (K.fixingSubgroupEquiv.symm τ).2, ofAdd_add]

theorem restrictionCharacter_apply (K : IntermediateField F L) (ψ : Gal(L/F) → ZMod p)
    (hψ : ∀ g ∈ K.fixingSubgroup, ∀ h ∈ K.fixingSubgroup, ψ (g * h) = ψ g + ψ h)
    (g : Gal(L/F)) (hg : g ∈ K.fixingSubgroup) :
    restrictionCharacter p K ψ hψ (K.fixingSubgroupEquiv ⟨g, hg⟩) = Multiplicative.ofAdd (ψ g) := by
  change Multiplicative.ofAdd (ψ (K.fixingSubgroupEquiv.symm (K.fixingSubgroupEquiv ⟨g, hg⟩)).1) = _
  rw [MulEquiv.symm_apply_apply]

theorem isLocallyConstant_restrictionCharacter (K : IntermediateField F L)
    [FiniteDimensional F K] (ψ : Gal(L/F) → ZMod p)
    (hψ : ∀ g ∈ K.fixingSubgroup, ∀ h ∈ K.fixingSubgroup, ψ (g * h) = ψ g + ψ h)
    (hloc : IsLocallyConstant ψ) : IsLocallyConstant (restrictionCharacter p K ψ hψ) :=
  (hloc.comp Multiplicative.ofAdd).comp_continuous
    (continuous_subtype_val.comp (B0198.RamifiedCharacters.continuous_restriction K))

end Characters

theorem frobenius_rectangle_p (hrect : Arith.GaloisRectangleP) (p : ℕ) [Fact p.Prime]
    (hp : p ≠ 2) (hin : CoreInputs p) (n : ℕ) (c : ℝ) (hc : 0 < c) : ∃ K₀ : ℝ, 0 < K₀ ∧
    ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
      (K : IntermediateField F L) [FiniteDimensional F K] [NumberField K],
    Module.finrank ℚ K ≤ n → (∃ ζ : K, IsPrimitiveRoot ζ p) →
    ∀ (A B C₀ : ℝ), 2 ≤ A → 2 ≤ B → 1 ≤ C₀ →
    ∀ {α β : Type} (rows : Finset α) (cols : Finset β) (ψ : α → Gal(L/F) → ZMod p)
      (Z : α → Finset (PrimeIdeal K)) (q : β → PrimeIdeal F) (φ : β → Gal(L/F)),
      (∀ a ∈ rows, IsLocallyConstant (ψ a)) →
      (∀ a ∈ rows, ∀ g ∈ K.fixingSubgroup, ∀ h ∈ K.fixingSubgroup,
        ψ a (g * h) = ψ a g + ψ a h) →
      (∀ a ∈ rows, ∀ w : PrimeIdeal K, (p : 𝓞 K) ∈ w.asIdeal → w ∈ Z a) →
      (∀ a ∈ rows, ∀ w : PrimeIdeal K, w ∉ Z a → ∀ Q : Ideal (𝓞 L), Q.IsPrime →
        Q.LiesOver w.asIdeal → ∀ g ∈ Q.inertia Gal(L/F), g ∈ K.fixingSubgroup → ψ a g = 0) →
      (∀ a ∈ rows, (Ideal.absNorm (Arith.rayModulusP p (Z a)) : ℝ) ≤ A ^ C₀) →
      (∀ a ∈ rows, ∀ a' ∈ rows, a ≠ a' → ∃ g ∈ K.fixingSubgroup, ψ a g ≠ ψ a' g) →
      Set.InjOn q cols →
      (∀ b ∈ cols, IsFrobenius L (q b) (primeAbove L (q b)) (φ b)) →
      (∀ b ∈ cols, φ b ∈ K.fixingSubgroup) →
      (∀ b ∈ cols, ∀ a ∈ rows, ∀ w ∈ Z a, ¬ w.asIdeal.LiesOver (q b).asIdeal) →
      (∀ b ∈ cols, primeNorm (q b) ∈ Set.Icc B (2 * B)) →
      (rows.card : ℝ) ≤ c * A → (cols.card : ℝ) ≤ c * B →
      ∀ (u : α → ℂ) (v : β → ℂ), (∀ a ∈ rows, ‖u a‖ ≤ 1) → (∀ b ∈ cols, ‖v b‖ ≤ 1) →
      ‖∑ a ∈ rows, ∑ b ∈ cols, u a * v b * (ZMod.stdAddChar (ψ a (φ b)) : ℂ)‖ ≤
        K₀ * A * B * ((1 + Real.log B) ^ n / Real.sqrt A +
          (absoluteDiscriminant K * A) ^ (20 * (n + 1 : ℝ) * (1 + C₀)) /
            B ^ (1 / 4 : ℝ)) := by
  classical
  obtain ⟨K₀, hK₀, h⟩ := rectangle_sum_p hrect p hp hin n c hc
  refine ⟨K₀, hK₀, ?_⟩
  intro F L _ _ _ _ _ K _ _ hn hζ A B C₀ hA hB hC α β rows cols ψ Z q φ hloc hadd hdy hram hmod
    hsep hinj hfrob hfix hZ hnorm hr hs u v hu hv
  have : IsAlgClosure K L :=
    ⟨IsAlgClosure.isAlgClosed F, Algebra.IsAlgebraic.tower_top (K := F) K⟩
  let χ : rows → Gal(L/K) →* Multiplicative (ZMod p) := fun a =>
    restrictionCharacter p K (ψ a) (hadd a a.2)
  have hPA : ∀ b, (primeAbove L (q b)).IsPrime ∧ (primeAbove L (q b)).LiesOver (q b).asIdeal :=
    fun b => B0198.RamifiedCharacters.primeAbove_spec (q b)
  let qK : β → PrimeIdeal K := fun b =>
    haveI := (hPA b).1
    haveI := (hPA b).2
    ⟨(primeAbove L (q b)).under (𝓞 K), inferInstance,
      Ideal.ne_bot_of_liesOver_of_ne_bot (q b).ne_bot _⟩
  let φK : β → Gal(L/K) := fun b =>
    if hb : φ b ∈ K.fixingSubgroup then K.fixingSubgroupEquiv ⟨φ b, hb⟩ else 1
  have hφK : ∀ b (hb : b ∈ cols), φK b = K.fixingSubgroupEquiv ⟨φ b, hfix b hb⟩ :=
    fun b hb => dite_eq_left (hfix b hb)
  have hunder : ∀ b ∈ cols, primeNorm (qK b) = primeNorm (q b) ∧
      (primeAbove L (q b)).LiesOver (qK b).asIdeal ∧
      IsFrobenius L (qK b) (primeAbove L (q b)) (φK b) := by
    intro b hb
    have := (hPA b).1
    have := (hPA b).2
    rw [hφK b hb]
    exact B0198.Moment.frobenius_under K (q b) (primeAbove L (q b)) (φ b) (hfrob b hb)
      (hfix b hb)
  have hover : ∀ b, (qK b).asIdeal.LiesOver (q b).asIdeal := by
    intro b
    have := (hPA b).1
    have := (hPA b).2
    exact Ideal.LiesOver.tower_bot (primeAbove L (q b)) _ (q b).asIdeal
  have key := h K L hn hζ A B C₀ hA hB hC (Finset.univ : Finset rows) cols χ (fun a => Z a) qK
    (fun b => primeAbove L (q b)) φK
    (fun a _ => isLocallyConstant_restrictionCharacter p K (ψ a) (hadd a a.2) (hloc a a.2))
    (fun a _ w hw => hdy a a.2 w hw)
    (fun a _ w hw Q hQ hl g hg => by
      have e := hram a a.2 w hw Q hQ hl _ (B0198.Moment.restriction_mem_inertia K Q hg)
        (K.fixingSubgroupEquiv.symm g).2
      change Multiplicative.ofAdd (ψ a (K.fixingSubgroupEquiv.symm g).1) = 1
      rw [e]
      rfl)
    (fun a _ => hmod a a.2)
    (fun a _ a' _ hne => by
      obtain ⟨g, hg, hne'⟩ := hsep a a.2 a' a'.2 fun e => hne (Subtype.ext e)
      refine ⟨K.fixingSubgroupEquiv ⟨g, hg⟩, ?_⟩
      change restrictionCharacter p K (ψ a) (hadd a a.2) _ ≠
        restrictionCharacter p K (ψ a') (hadd a' a'.2) _
      rw [restrictionCharacter_apply, restrictionCharacter_apply]
      exact fun e => hne' (Multiplicative.ofAdd.injective e))
    (fun b hb b' hb' e => by
      have := (hPA b).2
      have := (hPA b').2
      exact hinj hb hb' (B0198.Moment.under_injective K (primeAbove L (q b))
        (primeAbove L (q b')) (congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal e)))
    (fun b hb => ⟨(hPA b).1, (hunder b hb).2.1, (hunder b hb).2.2⟩)
    (fun b hb a _ hmem => hZ b hb a a.2 (qK b) hmem (hover b))
    (fun b hb => by
      rw [(hunder b hb).1]
      exact hnorm b hb)
    (by rw [Finset.card_univ, Fintype.card_coe]; exact hr) hs
    (fun a => u a) v (fun a _ => hu a a.2) hv
  refine le_of_eq_of_le (congrArg _ ?_) key
  rw [← Finset.sum_coe_sort rows]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b hb => ?_
  change _ = u a * v b * Arith.charValue p (restrictionCharacter p K (ψ a) (hadd a a.2) (φK b))
  rw [hφK b hb, restrictionCharacter_apply, charValue_ofAdd]

end B0199.Moment.Main
