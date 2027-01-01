module

public import B0199.Moment.Means.LabelUniverse
public import B0199.Moment.Means.BoxExistence

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment B0199.Moment.Cube B0198.Sums
open NumberField Filter Topology

def ShapeWeight : Prop :=
  ∀ (D : Datum) (d : LowDatum D) (R m : ℕ), 1 ≤ R → 3 ≤ m → ∃ C : ℝ, ∀ᶠ H : ℝ in atTop,
    ∀ J : Finset (Triple D d m), (∀ j ∈ J, j.1.H = H ∧ j.1.R = R ∧ ∃ t, GoodLift R H j t) →
      ∑ j ∈ J, paddedCard j.1 ≤ sc D H * Real.exp (C * (1 + Real.log (Real.log H)) ^ 3)

theorem abs_expansionWeight_le (p : ℕ) (hp : 1 ≤ p) {n : ℕ} {α : Type} (f : Fin n → Option α) :
    |expansionWeight p f| ≤ 1 := by
  unfold expansionWeight
  rw [abs_neg, Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun i _ => abs_nonneg _) fun i _ => ?_
  rcases f i with _ | a
  · simp
  · have h1 : (1 : ℝ) ≤ (p : ℝ) ^ i.val := one_le_pow₀ (by exact_mod_cast hp)
    simp only [Option.elim_some, abs_neg, one_div, abs_inv]
    rw [abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ h1

theorem weight_sum_le (p : ℕ) (hp : 1 ≤ p) (n : ℕ) {α : Type} (T : Finset α) :
    ∑ f : Fin (n + 1) → Option T, |expansionWeight p f| ≤ ((T.card + 1 : ℕ) : ℝ) ^ (n + 1) := by
  calc ∑ f : Fin (n + 1) → Option T, |expansionWeight p f|
      ≤ ∑ _f : Fin (n + 1) → Option T, (1 : ℝ) :=
        Finset.sum_le_sum fun f _ => abs_expansionWeight_le p hp f
    _ = ((T.card + 1 : ℕ) : ℝ) ^ (n + 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_option,
          Fintype.card_coe, Fintype.card_fin, nsmul_one]
        push_cast
        ring

theorem pow_eq_exp {p : ℕ} (hp : 0 < p) (k : ℕ) :
    (p : ℝ) ^ k = Real.exp (Real.log p * k) := by
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by exact_mod_cast hp)]

theorem labelUniverseWeight_of (hshape : ShapeWeight) (hlat : Main.LowLatticesSpec)
    (hLF : Arith.LocalCocycleFiniteness) (hSS : SeparatingSetSpec)
    (htame : Local.TameGeneratorP) (hζ : Main.ZetaSpec) (hCF : Arith.CharacterFibres)
    (hES : Arith.EnlargedSetSpec)
    (hsec : ∀ (D : Datum) (d : LowDatum D), IsSectionData d (sectionData d)) :
    LabelUniverseWeight := by
  intro D d R m hR hm
  obtain ⟨B, hB, hT⟩ := label_universe hlat hLF hSS htame hζ hCF hES hsec d m
  choose T hTcard hTmem using hT
  obtain ⟨C, hC⟩ := hshape D d R m hR hm
  have hp2 : 2 ≤ D.p := D.prime.out.two_le
  have hp0 : 0 < D.p := by omega
  set C₀ := |(regConst D).1|
  set K : ℝ := B * (1 + C₀) + 1
  refine ⟨C + Real.log D.p * K ^ 2, ?_⟩
  filter_upwards [hC, eventually_gt_atTop 1, tendsto_loglog.eventually_ge_atTop 0]
    with H hCH hH hb
  intro J hJ
  set b := Real.log (Real.log H)
  refine ⟨T, fun j => B * (1 + j.1.inactive.card), fun j => ?_, fun j t ht ℓ' hℓ' =>
    hTmem j t ht ℓ' hℓ', ?_⟩
  · have hBp : B ≤ D.p ^ B :=
      (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hp2 B)
    calc (T j).card ≤ B ^ (1 + j.1.inactive.card) := hTcard j
      _ ≤ (D.p ^ B) ^ (1 + j.1.inactive.card) := Nat.pow_le_pow_left hBp _
      _ = D.p ^ (B * (1 + j.1.inactive.card)) := by rw [← pow_mul]
  have hlogp : 0 ≤ Real.log D.p := Real.log_nonneg (by exact_mod_cast hp0)
  have hC₀ : 0 ≤ C₀ := abs_nonneg _
  have hW : ∀ j ∈ J, (∑ f : Fin (B * (1 + j.1.inactive.card) + 1) → Option (T j),
      |expansionWeight D.p f|) ≤ Real.exp (Real.log D.p * K ^ 2 * (1 + b) ^ 3) := by
    intro j hj
    obtain ⟨t, htj⟩ := (hJ j hj).2.2
    have hr := inactive_card_le htame hES hsec hCF hb htj
    set n := B * (1 + j.1.inactive.card)
    have hcard : (T j).card + 1 ≤ D.p ^ (n + 1) := by
      have h1 := hTcard j
      have hBp : B ≤ D.p ^ B :=
        (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hp2 B)
      have h2 : (T j).card ≤ D.p ^ n := by
        calc (T j).card ≤ B ^ (1 + j.1.inactive.card) := h1
          _ ≤ (D.p ^ B) ^ (1 + j.1.inactive.card) := Nat.pow_le_pow_left hBp _
          _ = D.p ^ n := by rw [← pow_mul]
      have h3 : 1 ≤ D.p ^ n := Nat.one_le_pow _ _ hp0
      rw [pow_succ]
      nlinarith
    have hn : ((n + 1 : ℕ) : ℝ) ≤ K * (1 + b) := by
      have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
      push_cast [n]
      nlinarith [mul_nonneg hB0 (sub_nonneg.mpr hr), mul_nonneg hB0 hb]
    have hK : 0 ≤ K := by positivity
    have hn2 : (((n + 1) * (n + 1) : ℕ) : ℝ) ≤ K ^ 2 * (1 + b) ^ 3 := by
      have h0 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have h1 : (1 + b) ^ 2 ≤ (1 + b) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
      push_cast
      calc ((n : ℝ) + 1) * ((n : ℝ) + 1) ≤ (K * (1 + b)) * (K * (1 + b)) := by
            push_cast at hn
            exact mul_le_mul hn hn (by positivity) (by positivity)
        _ = K ^ 2 * (1 + b) ^ 2 := by ring
        _ ≤ K ^ 2 * (1 + b) ^ 3 := mul_le_mul_of_nonneg_left h1 (by positivity)
    calc (∑ f : Fin (n + 1) → Option (T j), |expansionWeight D.p f|)
        ≤ (((T j).card + 1 : ℕ) : ℝ) ^ (n + 1) := weight_sum_le D.p (by omega) n (T j)
      _ ≤ ((D.p : ℝ) ^ (n + 1)) ^ (n + 1) := by
          refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _
          exact_mod_cast hcard
      _ = Real.exp (Real.log D.p * (((n + 1) * (n + 1) : ℕ) : ℝ)) := by
          rw [← pow_mul, pow_eq_exp hp0]
      _ ≤ Real.exp (Real.log D.p * K ^ 2 * (1 + b) ^ 3) := by
          rw [mul_assoc]
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hn2 hlogp)
  have hpc : ∀ j ∈ J, 0 ≤ paddedCard j.1 := fun j _ => Nat.cast_nonneg _
  calc ∑ j ∈ J, (∑ f : Fin (B * (1 + j.1.inactive.card) + 1) → Option (T j),
        |expansionWeight D.p f|) * paddedCard j.1
      ≤ ∑ j ∈ J, Real.exp (Real.log D.p * K ^ 2 * (1 + b) ^ 3) * paddedCard j.1 :=
        Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hW j hj) (hpc j hj)
    _ = Real.exp (Real.log D.p * K ^ 2 * (1 + b) ^ 3) * ∑ j ∈ J, paddedCard j.1 := by
        rw [Finset.mul_sum]
    _ ≤ Real.exp (Real.log D.p * K ^ 2 * (1 + b) ^ 3) *
          (sc D H * Real.exp (C * (1 + b) ^ 3)) :=
        mul_le_mul_of_nonneg_left (hCH J hJ) (Real.exp_pos _).le
    _ = sc D H * Real.exp ((C + Real.log D.p * K ^ 2) * (1 + b) ^ 3) := by
        rw [mul_left_comm, ← Real.exp_add]
        ring_nf

end B0199.Moment.Means
