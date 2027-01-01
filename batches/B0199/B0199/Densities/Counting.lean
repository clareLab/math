module

public import B0199.Densities.Discriminant
public import B0199.Statements.Realizations
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField Filter Topology

theorem rpow_le_max_mul (e a : ℝ) (ha : 0 < a) {x y : ℝ} (hx : 0 < x) (hxy : a * y ≤ x)
    (hyx : x ≤ y) : x ^ e ≤ max 1 (a ^ e) * y ^ e := by
  have hy : 0 < y := hx.trans_le hyx
  rcases le_or_gt 0 e with he | he
  · calc x ^ e ≤ y ^ e := Real.rpow_le_rpow hx.le hyx he
      _ = 1 * y ^ e := (one_mul _).symm
      _ ≤ max 1 (a ^ e) * y ^ e :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hy.le e)
  · calc x ^ e ≤ (a * y) ^ e := Real.rpow_le_rpow_of_nonpos (by positivity) hxy he.le
      _ = a ^ e * y ^ e := Real.mul_rpow ha.le hy.le
      _ ≤ max 1 (a ^ e) * y ^ e :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hy.le e)

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F] {L : Type} [Field L]
  [Algebra F L]

theorem one_le_absoluteDiscriminant : 1 ≤ absoluteDiscriminant F := by
  rw [absoluteDiscriminant_eq_natAbs]
  exact_mod_cast Int.natAbs_pos.mpr (discr_ne_zero F)

theorem cast_sub_one : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
  have := (Fact.out : p.Prime).one_lt
  rw [Nat.cast_sub this.le, Nat.cast_one]

theorem sub_one_pos_real : (0 : ℝ) < (p : ℝ) - 1 := by
  have : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  linarith

variable (p F) in
theorem supportBound_pow (H : ℝ) (hH : 0 ≤ H) :
    supportBound p F (absoluteDiscriminant F ^ p * H ^ (p - 1)) = H := by
  have hd : 0 < absoluteDiscriminant F ^ p := pow_pos (one_pos.trans_le
    one_le_absoluteDiscriminant) p
  unfold supportBound
  rw [mul_div_cancel_left₀ _ hd.ne', one_div, ← cast_sub_one,
    Real.pow_rpow_inv_natCast hH (by have := (Fact.out : p.Prime).two_le; omega)]

theorem supportNorm_nonneg (S : Finset (PrimeIdeal F)) (χ : PChar p F L) :
    0 ≤ supportNorm p L S χ :=
  finprod_mem_induction (fun x => 0 ≤ x) zero_le_one (fun _ _ => mul_nonneg)
    fun q _ => by unfold primeNorm; positivity

theorem supportNorm_le_supportBound [IsAlgClosure F L] (S : Finset (PrimeIdeal F))
    (χ : PChar p F L) (hχ : χ.1 ≠ 1) {X : ℝ} (hX : discAbs L (fieldOf p L χ) ≤ X) :
    supportNorm p L S χ ≤ supportBound p F X := by
  have hd : 0 < absoluteDiscriminant F ^ p := pow_pos (one_pos.trans_le
    one_le_absoluteDiscriminant) p
  have h := (supportNorm_bound χ hχ S).2
  have hs := supportNorm_nonneg S χ
  have h1 : supportNorm p L S χ ^ (p - 1) ≤ X / absoluteDiscriminant F ^ p := by
    rw [le_div_iff₀ hd]
    linarith
  unfold supportBound
  rw [one_div, ← cast_sub_one]
  calc supportNorm p L S χ = (supportNorm p L S χ ^ (p - 1)) ^ (((p - 1 : ℕ) : ℝ)⁻¹) :=
        (Real.pow_rpow_inv_natCast hs (by have := (Fact.out : p.Prime).two_le; omega)).symm
    _ ≤ (X / absoluteDiscriminant F ^ p) ^ (((p - 1 : ℕ) : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) h1 (by positivity)

theorem discSample_subset [IsAlgClosure F L] (S : Finset (PrimeIdeal F)) (X : ℝ) :
    discSample p L X ⊆ charSample p L S (supportBound p F X) :=
  fun χ hχ => ⟨hχ.1, supportNorm_le_supportBound S χ hχ.1 hχ.2⟩

variable (p L) in
def fieldCharacter (B : IntermediateField F L) : PChar p F L :=
  @Classical.epsilon (PChar p F L) ⟨⟨1, IsLocallyConstant.const 1⟩⟩ fun χ => fieldOf p L χ = B

theorem fieldCharacter_spec [IsAlgClosure F L] {X : ℝ} {B : IntermediateField F L}
    (hB : B ∈ cyclicFields p F L X) :
    (fieldCharacter p L B).1 ≠ 1 ∧ fieldOf p L (fieldCharacter p L B) = B := by
  obtain ⟨hfd, hgal, hp, -⟩ := hB
  obtain ⟨χ, hχ, hχB⟩ := exists_character_of_field B hp
  have hspec : fieldOf p L (fieldCharacter p L B) = B :=
    Classical.epsilon_spec (p := fun χ : PChar p F L => fieldOf p L χ = B) ⟨χ, hχB⟩
  refine ⟨fun h1 => ?_, hspec⟩
  have hbot : fieldOf p L (fieldCharacter p L B) = ⊥ := by
    unfold fieldOf
    rw [h1, MonoidHom.ker_one]
    exact InfiniteGalois.fixedField_bot
  rw [hspec] at hbot
  rw [hbot, IntermediateField.finrank_bot] at hp
  exact (Fact.out : p.Prime).one_lt.ne hp

theorem fieldCharacter_mem_discSample [IsAlgClosure F L] {X : ℝ} {B : IntermediateField F L}
    (hB : B ∈ cyclicFields p F L X) : fieldCharacter p L B ∈ discSample p L X := by
  obtain ⟨h1, h2⟩ := fieldCharacter_spec hB
  exact ⟨h1, by rw [h2]; exact hB.2.2.2⟩

theorem fieldCharacter_injOn [IsAlgClosure F L] (X : ℝ) :
    Set.InjOn (fieldCharacter p L) (cyclicFields p F L X) := by
  intro B hB B' hB' h
  rw [← (fieldCharacter_spec hB).2, ← (fieldCharacter_spec hB').2, h]

theorem ncard_cyclicFields_le [IsAlgClosure F L] {X : ℝ} {T : Set (PChar p F L)}
    (hT : discSample p L X ⊆ T) (hfin : T.Finite) :
    (cyclicFields p F L X).ncard ≤ T.ncard :=
  Set.ncard_le_ncard_of_injOn _ (fun _ hB => hT (fieldCharacter_mem_discSample hB))
    (fieldCharacter_injOn X) hfin

variable (p F L) in
theorem eventually_scale_le_cyclicFields [IsAlgClosure F L] (hW : CyclicFieldsLowerBound) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X in atTop,
      c * scale p F L (supportBound p F X) ≤ ((cyclicFields p F L X).ncard : ℝ) := by
  obtain ⟨c, hc, hev⟩ := hW p F L
  set d := absoluteDiscriminant F with hd
  have hd1 : 1 ≤ d := one_le_absoluteDiscriminant
  have hp1 := sub_one_pos_real (p := p)
  set e := kappa p F L - 1
  set a : ℝ := 1 / (2 * ((p : ℝ) - 1)) with ha
  have ha0 : 0 < a := by positivity
  set M := max 1 (a ^ e)
  have hM : 0 < M := lt_max_of_lt_left one_pos
  refine ⟨c / M, div_pos hc hM, ?_⟩
  have hlogd : 0 ≤ Real.log d := Real.log_nonneg hd1
  filter_upwards [hev, eventually_ge_atTop (Real.exp (2 * p * Real.log d + 1))] with X hX hXl
  have hX1 : 1 < X := by
    refine lt_of_lt_of_le ?_ hXl
    rw [Real.one_lt_exp_iff]
    positivity
  have hX0 : 0 < X := one_pos.trans hX1
  have hlogX : 2 * p * Real.log d + 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hX0]
    exact hXl
  have hdp : 0 < d ^ p := pow_pos (one_pos.trans_le hd1) p
  have hsb : supportBound p F X ≤ X ^ (1 / ((p : ℝ) - 1)) := by
    unfold supportBound
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    rw [div_le_iff₀ hdp]
    exact le_mul_of_one_le_right hX0.le (one_le_pow₀ hd1)
  have hsb0 : 0 < supportBound p F X := by
    unfold supportBound
    positivity
  have hlogsb : Real.log (supportBound p F X) = (Real.log X - p * Real.log d) / ((p : ℝ) - 1) := by
    unfold supportBound
    rw [Real.log_rpow (by positivity), Real.log_div hX0.ne' hdp.ne', Real.log_pow]
    ring
  have hpd : 0 ≤ (p : ℝ) * Real.log d := mul_nonneg (Nat.cast_nonneg p) hlogd
  have hlx : 1 ≤ Real.log X := by linarith
  have hp2 : (1 : ℝ) ≤ (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
    linarith
  have hlow : a * Real.log X ≤ Real.log (supportBound p F X) := by
    rw [hlogsb, ha, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) hp1]
    nlinarith
  have hupp : Real.log (supportBound p F X) ≤ Real.log X := by
    rw [hlogsb, div_le_iff₀ hp1]
    nlinarith
  have hlogsb0 : 0 < Real.log (supportBound p F X) := by
    refine lt_of_lt_of_le ?_ hlow
    positivity
  have hcomp := rpow_le_max_mul e a ha0 hlogsb0 hlow hupp
  have hscale : scale p F L (supportBound p F X) ≤
      M * (X ^ (1 / ((p : ℝ) - 1)) * Real.log X ^ e) := by
    unfold scale
    calc supportBound p F X * Real.log (supportBound p F X) ^ (kappa p F L - 1)
        ≤ X ^ (1 / ((p : ℝ) - 1)) * (M * Real.log X ^ e) :=
          mul_le_mul hsb hcomp (Real.rpow_nonneg hlogsb0.le _) (by positivity)
      _ = M * (X ^ (1 / ((p : ℝ) - 1)) * Real.log X ^ e) := by ring
  calc c / M * scale p F L (supportBound p F X)
      ≤ c / M * (M * (X ^ (1 / ((p : ℝ) - 1)) * Real.log X ^ e)) :=
        mul_le_mul_of_nonneg_left hscale (div_pos hc hM).le
    _ = c * X ^ (1 / ((p : ℝ) - 1)) * Real.log X ^ e := by
        field_simp
    _ ≤ _ := hX

variable (p F L) in
theorem eventually_scale_le_charSample [IsAlgClosure F L] (hW : CyclicFieldsLowerBound)
    (S : Finset (PrimeIdeal F)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ H in atTop, (charSample p L S H).Finite →
      c * scale p F L H ≤ ((charSample p L S H).ncard : ℝ) := by
  obtain ⟨c, hc, hev⟩ := eventually_scale_le_cyclicFields p F L hW
  refine ⟨c, hc, ?_⟩
  have hd : 0 < absoluteDiscriminant F ^ p := pow_pos (one_pos.trans_le
    one_le_absoluteDiscriminant) p
  have htend : Tendsto (fun H : ℝ => absoluteDiscriminant F ^ p * H ^ (p - 1)) atTop atTop :=
    Tendsto.const_mul_atTop hd (tendsto_pow_atTop (by
      have := (Fact.out : p.Prime).two_le; omega))
  filter_upwards [htend.eventually hev, eventually_ge_atTop 0] with H hH hH0 hfin
  rw [supportBound_pow p F H hH0] at hH
  refine hH.trans ?_
  have hsub := discSample_subset (p := p) (L := L) S
    (absoluteDiscriminant F ^ p * H ^ (p - 1))
  rw [supportBound_pow p F H hH0] at hsub
  exact_mod_cast ncard_cyclicFields_le hsub hfin

end B0199.Cyclic
