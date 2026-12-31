module

public import B0198.Moment.Arith.Conditions
public import B0198.RamifiedCharacters.Arithmetic.UnramifiedLocalCondition
public import B0198.RamifiedCharacters.Arithmetic.AbsoluteRestriction
public import B0198.RamifiedCharacters.Core.CharacterExpansion
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import Mathlib.FieldTheory.Galois.Basic

@[expose] public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField

open Polynomial in
theorem card_le_of_pow_eq_self {k : Type*} [Field k] [Finite k] {n : ℕ} (hn : 1 < n)
    (h : ∀ z : k, z ^ n = z) : Nat.card k ≤ n := by
  classical
  have := Fintype.ofFinite k
  have hdeg : (X ^ n - X : k[X]).natDegree = n := by
    rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hn]
  have hp : (X ^ n - X : k[X]) ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hdeg
    omega
  have hsub : (Finset.univ : Finset k).val ⊆ (X ^ n - X : k[X]).roots := by
    intro z _
    rw [mem_roots hp, IsRoot, eval_sub, eval_pow, eval_X, h z, sub_self]
  have := card_le_degree_of_subset_roots hsub
  rw [hdeg, Finset.card_univ] at this
  rwa [Nat.card_eq_fintype_card]

section Transfer

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]

theorem card_under_eq (K : IntermediateField F L) [NumberField K] (p : PrimeIdeal F)
    (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver p.asIdeal] (φ : Gal(L/F))
    (hφ : IsFrobenius L p P φ) (hK : φ ∈ K.fixingSubgroup) :
    Nat.card (𝓞 K ⧸ P.under (𝓞 K)) = Nat.card (𝓞 F ⧸ p.asIdeal) := by
  set Q := P.under (𝓞 K)
  have hQ0 : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot Q
  have hp0 : p.asIdeal ≠ ⊥ := p.ne_bot
  have := Ring.HasFiniteQuotients.finiteQuotient hQ0
  have := Ring.HasFiniteQuotients.finiteQuotient hp0
  have hQm : Q.IsMaximal := Ring.HasFiniteQuotients.maximalOfPrime hQ0
  have hpm : p.asIdeal.IsMaximal := Ring.HasFiniteQuotients.maximalOfPrime hp0
  let _ : Field (𝓞 K ⧸ Q) := Ideal.Quotient.field Q
  have hover : Q.LiesOver p.asIdeal := Ideal.LiesOver.tower_bot P Q p.asIdeal
  have hcomap : Q.comap (algebraMap (𝓞 F) (𝓞 K)) = p.asIdeal := (Ideal.LiesOver.over).symm
  have hinj : Function.Injective (Ideal.quotientMap Q (algebraMap (𝓞 F) (𝓞 K)) hcomap.ge) :=
    Ideal.quotientMap_injective' hcomap.le
  have hge := Nat.card_le_card_of_injective _ hinj
  have hn : 1 < Nat.card (𝓞 F ⧸ p.asIdeal) := by
    have : Nontrivial (𝓞 F ⧸ p.asIdeal) := Ideal.Quotient.nontrivial_iff.mpr hpm.ne_top
    exact Finite.one_lt_card
  refine le_antisymm (card_le_of_pow_eq_self hn ?_) hge
  intro z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [← map_pow, Ideal.Quotient.eq, ← Ideal.neg_mem_iff, neg_sub]
  have hfix : φ • algebraMap (𝓞 K) (𝓞 L) x = algebraMap (𝓞 K) (𝓞 L) x :=
    RingOfIntegers.ext ((IntermediateField.mem_fixingSubgroup_iff K φ).mp hK _ x.val.2)
  have h := hφ (algebraMap (𝓞 K) (𝓞 L) x)
  rw [hfix, ← map_pow, ← map_sub] at h
  exact Ideal.mem_comap.mpr h

theorem frobenius_under (K : IntermediateField F L) [NumberField K] (p : PrimeIdeal F)
    (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver p.asIdeal] (φ : Gal(L/F))
    (hφ : IsFrobenius L p P φ) (hK : φ ∈ K.fixingSubgroup) :
    let q : PrimeIdeal K :=
      ⟨P.under (𝓞 K), inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot _⟩
    primeNorm q = primeNorm p ∧ P.LiesOver q.asIdeal ∧
      IsFrobenius L q P (K.fixingSubgroupEquiv ⟨φ, hK⟩) := by
  intro q
  have hc := card_under_eq K p P φ hφ hK
  refine ⟨?_, Ideal.over_under P, ?_⟩
  · simp only [primeNorm, Ideal.absNorm_apply, Submodule.cardQuot_apply]
    exact congrArg Nat.cast hc
  intro x
  change _ - x ^ Nat.card (𝓞 K ⧸ P.under (𝓞 K)) ∈ P
  rw [hc]
  exact hφ x

theorem under_injective (K : IntermediateField F L) {p p' : PrimeIdeal F}
    (P P' : Ideal (𝓞 L)) [P.LiesOver p.asIdeal] [P'.LiesOver p'.asIdeal]
    (h : P.under (𝓞 K) = P'.under (𝓞 K)) : p = p' := by
  have hQ : (P.under (𝓞 K)).LiesOver p.asIdeal := Ideal.LiesOver.tower_bot P _ p.asIdeal
  have hQ' : (P'.under (𝓞 K)).LiesOver p'.asIdeal := Ideal.LiesOver.tower_bot P' _ p'.asIdeal
  rw [h] at hQ
  ext1
  rw [Ideal.over_def (P'.under (𝓞 K)) p.asIdeal, Ideal.over_def (P'.under (𝓞 K)) p'.asIdeal]

omit [NumberField F] in
theorem restriction_mem_inertia (K : IntermediateField F L) (Q : Ideal (𝓞 L))
    {g : Gal(L/K)} (hg : g ∈ Q.inertia Gal(L/K)) :
    (K.fixingSubgroupEquiv.symm g).1 ∈ Q.inertia Gal(L/F) := by
  rw [Ideal.mem_inertia] at hg ⊢
  intro x
  have e : (K.fixingSubgroupEquiv.symm g).1 • x = g • x := RingOfIntegers.ext rfl
  rw [e]
  exact hg x

end Transfer

section Sums

open Finset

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

end Sums

section Signs

variable {F L : Type} [Field F] [Field L] [Algebra F L]

theorem units_neg_one_pow_val_add (x y : ZMod 2) :
    (-1 : ℤˣ) ^ (x + y).val = (-1) ^ x.val * (-1) ^ y.val := by
  fin_cases x <;> fin_cases y <;> rfl

theorem units_neg_one_pow_val_ne {x y : ZMod 2} (h : x ≠ y) :
    (-1 : ℤˣ) ^ x.val ≠ (-1) ^ y.val := by
  rcases zmod_two_cases x with rfl | rfl <;> rcases zmod_two_cases y with rfl | rfl <;>
    first | exact absurd rfl h | decide

theorem coe_units_neg_one_pow_val (x : ZMod 2) :
    ((((-1 : ℤˣ) ^ x.val : ℤˣ) : ℤ) : ℂ) = if x = 0 then 1 else -1 := by
  rcases zmod_two_cases x with rfl | rfl
  · simp
  · have h : (1 : ZMod 2).val = 1 := rfl
    simp [h]

def signCharacter (K : IntermediateField F L) (ψ : Gal(L/F) → ZMod 2)
    (hψ : ∀ g ∈ K.fixingSubgroup, ∀ h ∈ K.fixingSubgroup, ψ (g * h) = ψ g + ψ h) :
    Gal(L/K) →* ℤˣ :=
  MonoidHom.mk' (fun σ => (-1 : ℤˣ) ^ (ψ (K.fixingSubgroupEquiv.symm σ).1).val) fun σ τ => by
    simp only [map_mul, Subgroup.coe_mul]
    rw [hψ _ (K.fixingSubgroupEquiv.symm σ).2 _ (K.fixingSubgroupEquiv.symm τ).2,
      units_neg_one_pow_val_add]

theorem signCharacter_apply (K : IntermediateField F L) (ψ : Gal(L/F) → ZMod 2)
    (hψ : ∀ g ∈ K.fixingSubgroup, ∀ h ∈ K.fixingSubgroup, ψ (g * h) = ψ g + ψ h)
    (g : Gal(L/F)) (hg : g ∈ K.fixingSubgroup) :
    signCharacter K ψ hψ (K.fixingSubgroupEquiv ⟨g, hg⟩) = (-1 : ℤˣ) ^ (ψ g).val := by
  change (-1 : ℤˣ) ^ (ψ (K.fixingSubgroupEquiv.symm (K.fixingSubgroupEquiv ⟨g, hg⟩)).1).val = _
  rw [MulEquiv.symm_apply_apply]

theorem continuous_signCharacter (K : IntermediateField F L) [FiniteDimensional F K]
    (ψ : Gal(L/F) → ZMod 2)
    (hψ : ∀ g ∈ K.fixingSubgroup, ∀ h ∈ K.fixingSubgroup, ψ (g * h) = ψ g + ψ h)
    (hloc : IsLocallyConstant ψ) : Continuous (signCharacter K ψ hψ) :=
  ((hloc.comp fun t : ZMod 2 => (-1 : ℤˣ) ^ t.val).continuous).comp
    (continuous_subtype_val.comp (B0198.RamifiedCharacters.continuous_restriction K))

end Signs

theorem frobenius_rectangle (hrect : B0198.Moment.Arith.GaloisRectangleDyadic) (n : ℕ) (c : ℝ)
    (hc : 0 < c) : ∃ K₀ : ℝ, 0 < K₀ ∧
    ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
      (K : IntermediateField F L) [FiniteDimensional F K] [NumberField K],
    Module.finrank ℚ K ≤ n →
    ∀ (A B C₀ : ℝ), 2 ≤ A → 2 ≤ B → 1 ≤ C₀ →
    ∀ {α β : Type} (rows : Finset α) (cols : Finset β) (ψ : α → Gal(L/F) → ZMod 2)
      (Z : α → Finset (PrimeIdeal K)) (q : β → PrimeIdeal F) (φ : β → Gal(L/F)),
      (∀ a ∈ rows, IsLocallyConstant (ψ a)) →
      (∀ a ∈ rows, ∀ g ∈ K.fixingSubgroup, ∀ h ∈ K.fixingSubgroup,
        ψ a (g * h) = ψ a g + ψ a h) →
      (∀ a ∈ rows, ∀ p : PrimeIdeal K, (2 : 𝓞 K) ∈ p.asIdeal → p ∈ Z a) →
      (∀ a ∈ rows, ∀ p : PrimeIdeal K, p ∉ Z a → ∀ Q : Ideal (𝓞 L), Q.IsPrime →
        Q.LiesOver p.asIdeal → ∀ g ∈ Q.inertia Gal(L/F), g ∈ K.fixingSubgroup → ψ a g = 0) →
      (∀ a ∈ rows, (Ideal.absNorm (rayModulus (Z a)) : ℝ) ≤ A ^ C₀) →
      (∀ a ∈ rows, ∀ a' ∈ rows, a ≠ a' → ∃ g ∈ K.fixingSubgroup, ψ a g ≠ ψ a' g) →
      Set.InjOn q cols →
      (∀ b ∈ cols, IsFrobenius L (q b) (primeAbove L (q b)) (φ b)) →
      (∀ b ∈ cols, φ b ∈ K.fixingSubgroup) →
      (∀ b ∈ cols, ∀ a ∈ rows, ∀ p ∈ Z a, ¬ p.asIdeal.LiesOver (q b).asIdeal) →
      (∀ b ∈ cols, primeNorm (q b) ∈ Set.Icc B (2 * B)) →
      (rows.card : ℝ) ≤ c * A → (cols.card : ℝ) ≤ c * B →
      ∀ (u : α → ℂ) (v : β → ℂ), (∀ a ∈ rows, ‖u a‖ ≤ 1) → (∀ b ∈ cols, ‖v b‖ ≤ 1) →
      ‖∑ a ∈ rows, ∑ b ∈ cols, u a * v b * (if ψ a (φ b) = 0 then (1 : ℂ) else -1)‖ ≤
        K₀ * A * B * ((1 + Real.log B) ^ n / Real.sqrt A +
          (absoluteDiscriminant K * A) ^ (20 * (n + 1 : ℝ) * (1 + C₀)) /
            B ^ (1 / 4 : ℝ)) := by
  classical
  obtain ⟨K₀, hK₀, h⟩ := rectangle_sum hrect n c hc
  refine ⟨K₀, hK₀, ?_⟩
  intro F L _ _ _ _ _ K _ _ hn A B C₀ hA hB hC α β rows cols ψ Z q φ hloc hadd hdy hram hmod
    hsep hinj hfrob hfix hZ hnorm hr hs u v hu hv
  have : IsAlgClosure K L :=
    ⟨IsAlgClosure.isAlgClosed F, Algebra.IsAlgebraic.tower_top (K := F) K⟩
  let χ : rows → Gal(L/K) →* ℤˣ := fun a => signCharacter K (ψ a) (hadd a a.2)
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
    exact frobenius_under K (q b) (primeAbove L (q b)) (φ b) (hfrob b hb) (hfix b hb)
  have hover : ∀ b, (qK b).asIdeal.LiesOver (q b).asIdeal := by
    intro b
    have := (hPA b).1
    have := (hPA b).2
    exact Ideal.LiesOver.tower_bot (primeAbove L (q b)) _ (q b).asIdeal
  have key := h K L hn A B C₀ hA hB hC (Finset.univ : Finset rows) cols χ (fun a => Z a) qK
    (fun b => primeAbove L (q b)) φK
    (fun a _ => continuous_signCharacter K (ψ a) (hadd a a.2) (hloc a a.2))
    (fun a _ p hp => hdy a a.2 p hp)
    (fun a _ p hp Q hQ hl g hg => by
      have e := hram a a.2 p hp Q hQ hl _ (restriction_mem_inertia K Q hg)
        (K.fixingSubgroupEquiv.symm g).2
      change (-1 : ℤˣ) ^ (ψ a (K.fixingSubgroupEquiv.symm g).1).val = 1
      rw [e]
      rfl)
    (fun a _ => hmod a a.2)
    (fun a _ a' _ hne => by
      obtain ⟨g, hg, hne'⟩ := hsep a a.2 a' a'.2 fun e => hne (Subtype.ext e)
      refine ⟨K.fixingSubgroupEquiv ⟨g, hg⟩, ?_⟩
      change signCharacter K (ψ a) (hadd a a.2) _ ≠ signCharacter K (ψ a') (hadd a' a'.2) _
      rw [signCharacter_apply, signCharacter_apply]
      exact units_neg_one_pow_val_ne hne')
    (fun b hb b' hb' e => by
      have := (hPA b).2
      have := (hPA b').2
      exact hinj hb hb' (under_injective K (primeAbove L (q b)) (primeAbove L (q b'))
        (congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal e)))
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
  change _ = u a * v b * ((((signCharacter K (ψ a) (hadd a a.2) (φK b)) : ℤˣ) : ℤ) : ℂ)
  rw [hφK b hb, signCharacter_apply, coe_units_neg_one_pow_val]

end B0198.Moment
