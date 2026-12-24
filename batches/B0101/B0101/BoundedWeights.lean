module

public import B0101.Bounded

@[expose] public section

namespace B0101

open Finset Filter Real

theorem card_inclusion_exclusion (W : Finset ℕ) (b A₁ A₂ : ℕ → Prop) [DecidablePred b]
    [DecidablePred A₁] [DecidablePred A₂] :
    (#{x ∈ W | b x ∧ ¬ A₁ x ∧ ¬ A₂ x} : ℝ) = #{x ∈ W | b x} - #{x ∈ W | b x ∧ A₁ x} -
      #{x ∈ W | b x ∧ A₂ x} + #{x ∈ W | b x ∧ A₁ x ∧ A₂ x} := by
  simp only [← sum_boole]
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases hb : b x <;> by_cases h1 : A₁ x <;> by_cases h2 : A₂ x <;> simp [hb, h1, h2]

set_option maxHeartbeats 1000000 in
theorem bounded_reproducing_weights {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {d : ℕ} (hd : 1 ≤ d) :
    ∀ᶠ B : ℕ in atTop, ∀ (S : Finset ℕ) (D C₁ C₂ : ℕ → Finset ℕ) (n N : ℕ),
      SieveConditions B S D →
      (∀ p ∈ primesIoc (B ^ 2) (B ^ (2 * d)),
        C₁ p ⊆ range p ∧ #(C₁ p) ≤ 2 ∧ C₂ p ⊆ range p ∧ #(C₂ p) ≤ 2) →
      sieveFactor C₁ (primesIoc (B ^ 2) (B ^ (2 * d))) +
        sieveFactor C₂ (primesIoc (B ^ 2) (B ^ (2 * d))) ≤ a / 4 →
      B ^ (2 + 200 * d * (Nat.log 2 B + 1)) ≤ N →
      ∃ w : ℕ → ℝ,
        Reproduces B {x ∈ Ico n (n + N) | ∀ p ∈ S, x % p ∉ D p} w
          {x ∈ Ico n (n + N) | ∀ p ∈ S, x % p ∉ D p} ∧
        ∀ x ∈ Ico n (n + N), (∀ p ∈ S, x % p ∉ D p) → 0 ≤ w x ∧ w x ≤ 1 + a ∧
          (w x ≠ 0 → (∃ p ∈ primesIoc (B ^ 2) (B ^ (2 * d)), x % p ∈ C₁ p) ∧
            ∃ p ∈ primesIoc (B ^ 2) (B ^ (2 * d)), x % p ∈ C₂ p) := by
  filter_upwards [eventually_sieve_parameters ha d] with B hB
  intro S D C₁ C₂ n N hS hC hprodC hN
  have hB16 : 16 ≤ B := hB.1
  set Bd := primesIoc (B ^ 2) (B ^ (2 * d)) with hBd
  set L := {x ∈ Ico n (n + N) | ∀ p ∈ S, x % p ∉ D p} with hL
  have hBR : (16 : ℝ) ≤ B := by exact_mod_cast hB16
  have hBpos : (0 : ℝ) < B := by linarith
  have hBdbig : ∀ p ∈ Bd, 4 < p := by
    intro p hp
    have h1 := (mem_Ioc.1 (mem_filter.1 hp).1).1
    have : 4 < B ^ 2 := by nlinarith
    omega
  have hrange : ∀ C : ℕ → Finset ℕ, (∀ p ∈ Bd, #(C p) ≤ 4) →
      0 ≤ sieveFactor C Bd ∧ sieveFactor C Bd ≤ 1 := fun C hC4 =>
    sieveFactor_nonneg_le_one fun p hp => ⟨by have := hBdbig p hp; omega,
      by have := hBdbig p hp; have := hC4 p hp; omega⟩
  have hC0 : ∀ p ∈ Bd, (∅ : Finset ℕ) ⊆ range p ∧ #(∅ : Finset ℕ) ≤ 4 := fun p _ =>
    ⟨empty_subset _, by simp⟩
  have hC1 : ∀ p ∈ Bd, C₁ p ⊆ range p ∧ #(C₁ p) ≤ 4 := fun p hp =>
    ⟨(hC p hp).1, by have := (hC p hp).2.1; omega⟩
  have hC2 : ∀ p ∈ Bd, C₂ p ⊆ range p ∧ #(C₂ p) ≤ 4 := fun p hp =>
    ⟨(hC p hp).2.2.1, by have := (hC p hp).2.2.2; omega⟩
  have hC12 : ∀ p ∈ Bd, C₁ p ∪ C₂ p ⊆ range p ∧ #(C₁ p ∪ C₂ p) ≤ 4 := fun p hp =>
    ⟨union_subset (hC p hp).1 (hC p hp).2.2.1,
      (card_union_le _ _).trans (by have := (hC p hp).2.1; have := (hC p hp).2.2.2; omega)⟩
  have hprod12r := hrange (fun p => C₁ p ∪ C₂ p) fun p hp => (hC12 p hp).2
  set prod₁ := sieveFactor C₁ Bd with hprod₁
  set prod₂ := sieveFactor C₂ Bd with hprod₂
  set prod₁₂ := sieveFactor (fun p => C₁ p ∪ C₂ p) Bd with hprod₁₂
  have hprod0 : sieveFactor (fun _ => (∅ : Finset ℕ)) Bd = 1 := by simp [sieveFactor]
  set κ := 1 - prod₁ - prod₂ + prod₁₂ with hκdef
  have hκ : 1 - a / 4 ≤ κ := by linarith [hprod12r.1]
  have hκ34 : 3 / 4 ≤ κ := by linarith
  have hSprime : ∀ p ∈ S, p.Prime := fun p hp => (hS p hp).1
  have hprodSub : ∀ T ⊆ S, 4 / (B : ℝ) ^ 4 ≤ sieveFactor D T := by
    intro T hT
    refine prod_one_sub_div_ge (by omega) T D fun p hp => ?_
    obtain ⟨h1, h2, _, h4, h5, h6⟩ := hS p (hT hp)
    exact ⟨h1, h2, h4, h5, h6⟩
  have hB4 : (0 : ℝ) < 4 / (B : ℝ) ^ 4 := div_pos (by norm_num) (pow_pos hBpos 4)
  let J : ℕ → ℝ := fun ℓ => ℓ * sieveFactor D {p ∈ S | p ∣ ℓ}
  have hJpos : ∀ ℓ, 1 ≤ ℓ → 0 < J ℓ := by
    intro ℓ hℓ
    have h1 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
    exact mul_pos h1 (lt_of_lt_of_le hB4 (hprodSub _ (filter_subset _ _)))
  have hNpos : (0 : ℝ) < N := by
    have : 1 ≤ B ^ (2 + 200 * d * (Nat.log 2 B + 1)) := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast lt_of_lt_of_le this hN
  set U : ℝ := N * sieveFactor D S with hU
  have hUpos : 0 < U := mul_pos hNpos (lt_of_lt_of_le hB4 (hprodSub S subset_rfl))
  set V : ℝ := κ * U with hV
  have hVpos : 0 < V := mul_pos (by linarith) hUpos
  have hV0 : V ≠ 0 := hVpos.ne'
  have hU0 : U ≠ 0 := hUpos.ne'
  have hκ0 : κ ≠ 0 := (by linarith : (0 : ℝ) < κ).ne'
  set e : ℝ := a / (8 * B ^ 2) with he
  have hB2pos : (0 : ℝ) < (B : ℝ) ^ 2 := pow_pos hBpos 2
  have he0 : 0 ≤ e := div_nonneg ha.le (by positivity)
  have hJU : ∀ ℓ, 1 ≤ ℓ → J ℓ * (N / ℓ * sieveFactor D {p ∈ S | ¬ p ∣ ℓ}) = U := by
    intro ℓ hℓ
    have h1 : (ℓ : ℝ) ≠ 0 := by exact_mod_cast (by omega : ℓ ≠ 0)
    rw [hU, ← sieveFactor_filter_mul D S ℓ]
    simp only [J, div_eq_mul_inv]
    linear_combination ((N : ℝ) * sieveFactor D {p ∈ S | p ∣ ℓ} *
      sieveFactor D {p ∈ S | ¬ p ∣ ℓ}) * mul_inv_cancel₀ h1
  have hAdm : ∀ x ∈ L, ∀ ℓ, ∀ p ∈ S, p ∣ ℓ → x % p ∉ D p := by
    intro x hx ℓ p hp _
    exact (mem_filter.1 hx).2 p hp
  have hcnt : ∀ (C : ℕ → Finset ℕ), (∀ p ∈ Bd, C p ⊆ range p ∧ #(C p) ≤ 4) →
      ∀ ℓ r, 1 ≤ ℓ → ℓ ≤ B ^ 2 → (∀ p ∈ S, p ∣ ℓ → r % p ∉ D p) →
      |J ℓ * #{x ∈ Ico n (n + N) | x ≡ r [MOD ℓ] ∧ (∀ p ∈ S, x % p ∉ D p) ∧
          ∀ p ∈ Bd, x % p ∉ C p} - U * sieveFactor C Bd| ≤ a / (64 * B ^ 2) * U := by
    intro C hCC ℓ r hℓ1 hℓ hadm
    have h := count_admissible (n := n) ha hd hB S D C hS hCC r hN hℓ1 hℓ hadm
    have hJ := hJpos ℓ hℓ1
    have e1 : J ℓ * (#{x ∈ Ico n (n + N) | x ≡ r [MOD ℓ] ∧ (∀ p ∈ S, x % p ∉ D p) ∧
          ∀ p ∈ Bd, x % p ∉ C p} : ℝ) - U * sieveFactor C Bd =
        J ℓ * ((#{x ∈ Ico n (n + N) | x ≡ r [MOD ℓ] ∧ (∀ p ∈ S, x % p ∉ D p) ∧
          ∀ p ∈ Bd, x % p ∉ C p} : ℝ) -
          N / ℓ * (sieveFactor D {p ∈ S | ¬ p ∣ ℓ} * sieveFactor C Bd)) := by
      rw [← hJU ℓ hℓ1]
      ring
    rw [e1, abs_mul, abs_of_pos hJ]
    calc J ℓ * |(#{x ∈ Ico n (n + N) | x ≡ r [MOD ℓ] ∧ (∀ p ∈ S, x % p ∉ D p) ∧
          ∀ p ∈ Bd, x % p ∉ C p} : ℝ) -
          N / ℓ * (sieveFactor D {p ∈ S | ¬ p ∣ ℓ} * sieveFactor C Bd)|
        ≤ J ℓ * (a / (64 * B ^ 2) * (N / ℓ) * sieveFactor D {p ∈ S | ¬ p ∣ ℓ}) :=
          mul_le_mul_of_nonneg_left h hJ.le
      _ = a / (64 * B ^ 2) * U := by
          rw [← hJU ℓ hℓ1]
          ring
  have hE2a : ∀ ℓ r, 1 ≤ ℓ → ℓ ≤ B ^ 2 → (∀ p ∈ S, p ∣ ℓ → r % p ∉ D p) →
      |J ℓ * #{x ∈ L | x ≡ r [MOD ℓ]} - U| ≤ e / 8 * U := by
    intro ℓ r hℓ1 hℓ hadm
    have h := hcnt (fun _ => ∅) hC0 ℓ r hℓ1 hℓ hadm
    rw [hprod0, mul_one] at h
    have hset : {x ∈ L | x ≡ r [MOD ℓ]} = {x ∈ Ico n (n + N) | x ≡ r [MOD ℓ] ∧
        (∀ p ∈ S, x % p ∉ D p) ∧ ∀ p ∈ Bd, x % p ∉ (∅ : Finset ℕ)} := by
      rw [hL, filter_filter]
      refine filter_congr fun x _ => ?_
      simp only [notMem_empty, not_false_eq_true, implies_true, and_true]
      tauto
    rw [hset]
    have e1 : a / (64 * B ^ 2) = e / 8 := by
      rw [he]
      ring
    rw [← e1]
    exact h
  have hE2b : ∀ ℓ r, 1 ≤ ℓ → ℓ ≤ B ^ 2 → (∀ p ∈ S, p ∣ ℓ → r % p ∉ D p) →
      |J ℓ * #{x ∈ L | x ≡ r [MOD ℓ] ∧
        ((∃ p ∈ Bd, x % p ∈ C₁ p) ∧ ∃ p ∈ Bd, x % p ∈ C₂ p)} - V| ≤ e * V := by
    intro ℓ r hℓ1 hℓ hadm
    have h0 := hcnt (fun _ => ∅) hC0 ℓ r hℓ1 hℓ hadm
    have h1 := hcnt C₁ hC1 ℓ r hℓ1 hℓ hadm
    have h2 := hcnt C₂ hC2 ℓ r hℓ1 hℓ hadm
    have h12 := hcnt (fun p => C₁ p ∪ C₂ p) hC12 ℓ r hℓ1 hℓ hadm
    rw [hprod0, mul_one] at h0
    rw [← hprod₁] at h1
    rw [← hprod₂] at h2
    rw [← hprod₁₂] at h12
    have hie := card_inclusion_exclusion (Ico n (n + N))
      (fun x => x ≡ r [MOD ℓ] ∧ ∀ p ∈ S, x % p ∉ D p)
      (fun x => ∀ p ∈ Bd, x % p ∉ C₁ p) (fun x => ∀ p ∈ Bd, x % p ∉ C₂ p)
    have s0 : {x ∈ L | x ≡ r [MOD ℓ] ∧ ((∃ p ∈ Bd, x % p ∈ C₁ p) ∧ ∃ p ∈ Bd, x % p ∈ C₂ p)} =
        {x ∈ Ico n (n + N) | (x ≡ r [MOD ℓ] ∧ ∀ p ∈ S, x % p ∉ D p) ∧
          ¬ (∀ p ∈ Bd, x % p ∉ C₁ p) ∧ ¬ (∀ p ∈ Bd, x % p ∉ C₂ p)} := by
      rw [hL, filter_filter]
      refine filter_congr fun x _ => ?_
      simp only [not_forall, not_not, exists_prop]
      tauto
    have s1 : {x ∈ Ico n (n + N) | x ≡ r [MOD ℓ] ∧ ∀ p ∈ S, x % p ∉ D p} =
        {x ∈ Ico n (n + N) | x ≡ r [MOD ℓ] ∧ (∀ p ∈ S, x % p ∉ D p) ∧
          ∀ p ∈ Bd, x % p ∉ (∅ : Finset ℕ)} := by
      refine filter_congr fun x _ => ?_
      simp only [notMem_empty, not_false_eq_true, implies_true, and_true]
    have s2 : {x ∈ Ico n (n + N) | (x ≡ r [MOD ℓ] ∧ ∀ p ∈ S, x % p ∉ D p) ∧
        ∀ p ∈ Bd, x % p ∉ C₁ p} =
        {x ∈ Ico n (n + N) | x ≡ r [MOD ℓ] ∧ (∀ p ∈ S, x % p ∉ D p) ∧
          ∀ p ∈ Bd, x % p ∉ C₁ p} := filter_congr fun x _ => and_assoc
    have s3 : {x ∈ Ico n (n + N) | (x ≡ r [MOD ℓ] ∧ ∀ p ∈ S, x % p ∉ D p) ∧
        ∀ p ∈ Bd, x % p ∉ C₂ p} =
        {x ∈ Ico n (n + N) | x ≡ r [MOD ℓ] ∧ (∀ p ∈ S, x % p ∉ D p) ∧
          ∀ p ∈ Bd, x % p ∉ C₂ p} := filter_congr fun x _ => and_assoc
    have s4 : {x ∈ Ico n (n + N) | (x ≡ r [MOD ℓ] ∧ ∀ p ∈ S, x % p ∉ D p) ∧
        (∀ p ∈ Bd, x % p ∉ C₁ p) ∧ ∀ p ∈ Bd, x % p ∉ C₂ p} =
        {x ∈ Ico n (n + N) | x ≡ r [MOD ℓ] ∧ (∀ p ∈ S, x % p ∉ D p) ∧
          ∀ p ∈ Bd, x % p ∉ C₁ p ∪ C₂ p} := by
      refine filter_congr fun x _ => ?_
      simp only [mem_union, not_or]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        exact ⟨h1, h2, fun p hp => ⟨h3 p hp, h4 p hp⟩⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨h1, h2⟩, fun p hp => (h3 p hp).1, fun p hp => (h3 p hp).2⟩
    rw [s0, hie, s1, s2, s3, s4]
    have hJ := hJpos ℓ hℓ1
    have hU0 : 0 < U := hUpos
    have e1 : a / (64 * B ^ 2) = e / 8 := by
      rw [he]
      ring
    rw [e1] at h0 h1 h2 h12
    have hsum : J ℓ * ((#{x ∈ Ico n (n + N) | x ≡ r [MOD ℓ] ∧ (∀ p ∈ S, x % p ∉ D p) ∧
          ∀ p ∈ Bd, x % p ∉ (∅ : Finset ℕ)} : ℝ) -
        #{x ∈ Ico n (n + N) | x ≡ r [MOD ℓ] ∧ (∀ p ∈ S, x % p ∉ D p) ∧
          ∀ p ∈ Bd, x % p ∉ C₁ p} -
        #{x ∈ Ico n (n + N) | x ≡ r [MOD ℓ] ∧ (∀ p ∈ S, x % p ∉ D p) ∧
          ∀ p ∈ Bd, x % p ∉ C₂ p} +
        #{x ∈ Ico n (n + N) | x ≡ r [MOD ℓ] ∧ (∀ p ∈ S, x % p ∉ D p) ∧
          ∀ p ∈ Bd, x % p ∉ C₁ p ∪ C₂ p}) - V =
        (J ℓ * #{x ∈ Ico n (n + N) | x ≡ r [MOD ℓ] ∧ (∀ p ∈ S, x % p ∉ D p) ∧
          ∀ p ∈ Bd, x % p ∉ (∅ : Finset ℕ)} - U) -
        (J ℓ * #{x ∈ Ico n (n + N) | x ≡ r [MOD ℓ] ∧ (∀ p ∈ S, x % p ∉ D p) ∧
          ∀ p ∈ Bd, x % p ∉ C₁ p} - U * prod₁) -
        (J ℓ * #{x ∈ Ico n (n + N) | x ≡ r [MOD ℓ] ∧ (∀ p ∈ S, x % p ∉ D p) ∧
          ∀ p ∈ Bd, x % p ∉ C₂ p} - U * prod₂) +
        (J ℓ * #{x ∈ Ico n (n + N) | x ≡ r [MOD ℓ] ∧ (∀ p ∈ S, x % p ∉ D p) ∧
          ∀ p ∈ Bd, x % p ∉ C₁ p ∪ C₂ p} - U * prod₁₂) := by
      rw [hV, hκdef]
      ring
    rw [hsum]
    have hVU : U / 2 ≤ V := by
      have := mul_le_mul_of_nonneg_right hκ34 hUpos.le
      rw [hV]
      linarith
    have hEV := mul_le_mul_of_nonneg_left hVU he0
    rw [abs_le] at h0 h1 h2 h12 ⊢
    constructor <;> linarith
  have hBB2 : B ≤ B ^ 2 := Nat.le_self_pow (by norm_num) B
  have hJ' : ∀ m ∈ Icc 1 B, 0 < J m := fun m hm => hJpos m (mem_Icc.1 hm).1
  have he1 : e ≤ 1 / 2 := by
    rw [he, div_le_iff₀ (mul_pos (by norm_num) hB2pos)]
    nlinarith
  have hsmall : 6 * (B : ℝ) ^ 2 * e ≤ 1 := by
    rw [he]
    have : 6 * (B : ℝ) ^ 2 * (a / (8 * B ^ 2)) = 3 * a / 4 := by
      linear_combination (3 * a / 4) * mul_inv_cancel₀ hB2pos.ne'
    rw [this]
    linarith
  have hw0 : ∀ k : {x // x ∈ L}, 0 ≤ (if ((∃ p ∈ Bd, k.1 % p ∈ C₁ p) ∧
      ∃ p ∈ Bd, k.1 % p ∈ C₂ p) then V⁻¹ else 0) := fun k => by
    split_ifs
    · exact (inv_pos.2 hVpos).le
    · exact le_rfl
  have hsumT : ∀ P : ℕ → Prop, ∀ [DecidablePred P],
      ∑ k ∈ (univ : Finset {x // x ∈ L}) with P k.1,
        (if ((∃ p ∈ Bd, k.1 % p ∈ C₁ p) ∧ ∃ p ∈ Bd, k.1 % p ∈ C₂ p) then V⁻¹ else 0) =
      #{x ∈ L | P x ∧ ((∃ p ∈ Bd, x % p ∈ C₁ p) ∧ ∃ p ∈ Bd, x % p ∈ C₂ p)} * V⁻¹ := by
    intro P _
    rw [sum_subtype_filter_val L P (fun x => if ((∃ p ∈ Bd, x % p ∈ C₁ p) ∧
      ∃ p ∈ Bd, x % p ∈ C₂ p) then V⁻¹ else 0), ← sum_filter, filter_filter, sum_const,
      nsmul_eq_mul]
  have hsumU : ∀ P : ℕ → Prop, ∀ [DecidablePred P],
      ∑ k ∈ (univ : Finset {x // x ∈ L}) with P k.1, U⁻¹ = #{x ∈ L | P x} * U⁻¹ := by
    intro P _
    rw [sum_subtype_filter_val L P (fun _ => U⁻¹), sum_const, nsmul_eq_mul]
  have hone : ∀ m ∈ Icc 1 B, ∀ i : {x // x ∈ L},
      |J m * ∑ k ∈ (univ : Finset {x // x ∈ L}) with k.1 ≡ i.1 [MOD m],
        (if ((∃ p ∈ Bd, k.1 % p ∈ C₁ p) ∧ ∃ p ∈ Bd, k.1 % p ∈ C₂ p) then V⁻¹ else 0) - 1|
        ≤ e := by
    intro m hm i
    obtain ⟨hm1, hmB⟩ := mem_Icc.1 hm
    rw [hsumT (fun x => x ≡ i.1 [MOD m])]
    have h := hE2b m i.1 hm1 (hmB.trans hBB2) (hAdm i.1 i.2 m)
    have e1 : J m * (#{x ∈ L | x ≡ i.1 [MOD m] ∧
        ((∃ p ∈ Bd, x % p ∈ C₁ p) ∧ ∃ p ∈ Bd, x % p ∈ C₂ p)} * V⁻¹) - 1 =
        (J m * #{x ∈ L | x ≡ i.1 [MOD m] ∧
          ((∃ p ∈ Bd, x % p ∈ C₁ p) ∧ ∃ p ∈ Bd, x % p ∈ C₂ p)} - V) * V⁻¹ := by
      linear_combination mul_inv_cancel₀ hV0
    rw [e1, abs_mul, abs_of_pos (inv_pos.2 hVpos), ← div_eq_mul_inv, div_le_iff₀ hVpos]
    exact h
  have hu : ∀ m ∈ Icc 1 B, ∀ i : {x // x ∈ L},
      |J m * ∑ k ∈ (univ : Finset {x // x ∈ L}) with k.1 ≡ i.1 [MOD m], U⁻¹ - 1| ≤ e := by
    intro m hm i
    obtain ⟨hm1, hmB⟩ := mem_Icc.1 hm
    rw [hsumU (fun x => x ≡ i.1 [MOD m])]
    have h := hE2a m i.1 hm1 (hmB.trans hBB2) (hAdm i.1 i.2 m)
    have e1 : J m * (#{x ∈ L | x ≡ i.1 [MOD m]} * U⁻¹) - 1 =
        (J m * #{x ∈ L | x ≡ i.1 [MOD m]} - U) * U⁻¹ := by
      linear_combination mul_inv_cancel₀ hU0
    rw [e1, abs_mul, abs_of_pos (inv_pos.2 hUpos), ← div_eq_mul_inv, div_le_iff₀ hUpos]
    have : e / 8 * U ≤ e * U := by nlinarith [mul_nonneg he0 hUpos.le]
    linarith
  have htwo : ∀ m ∈ Icc 1 B, ∀ q ∈ Icc 1 B, ∀ i j : {x // x ∈ L},
      |J m * J q * ∑ k ∈ (univ : Finset {x // x ∈ L}) with
          k.1 ≡ i.1 [MOD m] ∧ k.1 ≡ j.1 [MOD q],
          (if ((∃ p ∈ Bd, k.1 % p ∈ C₁ p) ∧ ∃ p ∈ Bd, k.1 % p ∈ C₂ p) then V⁻¹ else 0) -
        (if i.1 ≡ j.1 [MOD Nat.gcd m q] then J (Nat.gcd m q) else 0)| ≤
      e * (if i.1 ≡ j.1 [MOD Nat.gcd m q] then J (Nat.gcd m q) else 0) := by
    intro m hm q hq i j
    obtain ⟨hm1, hmB⟩ := mem_Icc.1 hm
    obtain ⟨hq1, hqB⟩ := mem_Icc.1 hq
    rw [hsumT (fun x => x ≡ i.1 [MOD m] ∧ x ≡ j.1 [MOD q])]
    by_cases hij : i.1 ≡ j.1 [MOD Nat.gcd m q]
    · rw [ite_eq_left hij]
      obtain ⟨t, ht⟩ := exists_modEq_lcm_iff hij
      have hl1 : 1 ≤ Nat.lcm m q := Nat.lcm_pos hm1 hq1
      have hlB : Nat.lcm m q ≤ B ^ 2 := by
        calc Nat.lcm m q ≤ m * q := Nat.le_of_dvd (Nat.mul_pos hm1 hq1) (Nat.lcm_dvd_mul m q)
          _ ≤ B * B := Nat.mul_le_mul hmB hqB
          _ = B ^ 2 := (sq B).symm
      have htadm : ∀ p ∈ S, p ∣ Nat.lcm m q → t % p ∉ D p := by
        intro p hp hpl
        have htt := (ht t).2 (Nat.ModEq.refl t)
        rcases (Nat.Prime.dvd_mul (hSprime p hp)).1 (hpl.trans (Nat.lcm_dvd_mul m q)) with h | h
        · have : t % p = i.1 % p := Nat.ModEq.of_dvd h htt.1
          rw [this]
          exact hAdm i.1 i.2 m p hp h
        · have : t % p = j.1 % p := Nat.ModEq.of_dvd h htt.2
          rw [this]
          exact hAdm j.1 j.2 q p hp h
      have h := hE2b (Nat.lcm m q) t hl1 hlB htadm
      have hset : {x ∈ L | (x ≡ i.1 [MOD m] ∧ x ≡ j.1 [MOD q]) ∧
          ((∃ p ∈ Bd, x % p ∈ C₁ p) ∧ ∃ p ∈ Bd, x % p ∈ C₂ p)} =
          {x ∈ L | x ≡ t [MOD Nat.lcm m q] ∧
            ((∃ p ∈ Bd, x % p ∈ C₁ p) ∧ ∃ p ∈ Bd, x % p ∈ C₂ p)} :=
        filter_congr fun x _ => by rw [ht x]
      rw [hset]
      have hJJ : J m * J q = J (Nat.lcm m q) * J (Nat.gcd m q) := by
        simp only [J]
        have h1 : ((Nat.lcm m q : ℕ) : ℝ) * (Nat.gcd m q : ℕ) = (m : ℝ) * q := by
          rw [mul_comm]
          exact_mod_cast Nat.gcd_mul_lcm m q
        have h2 := sieveFactor_mul_lcm_gcd D S hSprime m q
        calc (m : ℝ) * sieveFactor D {p ∈ S | p ∣ m} * ((q : ℝ) * sieveFactor D {p ∈ S | p ∣ q})
            = ((m : ℝ) * q) * (sieveFactor D {p ∈ S | p ∣ m} * sieveFactor D {p ∈ S | p ∣ q}) := by
              ring
          _ = (((Nat.lcm m q : ℕ) : ℝ) * (Nat.gcd m q : ℕ)) *
              (sieveFactor D {p ∈ S | p ∣ Nat.lcm m q} *
                sieveFactor D {p ∈ S | p ∣ Nat.gcd m q}) := by rw [h1, h2]
          _ = _ := by ring
      rw [hJJ]
      have hg := hJpos (Nat.gcd m q) (Nat.gcd_pos_of_pos_left q hm1)
      have e1 : J (Nat.lcm m q) * J (Nat.gcd m q) * (#{x ∈ L | x ≡ t [MOD Nat.lcm m q] ∧
          ((∃ p ∈ Bd, x % p ∈ C₁ p) ∧ ∃ p ∈ Bd, x % p ∈ C₂ p)} * V⁻¹) - J (Nat.gcd m q) =
          J (Nat.gcd m q) * ((J (Nat.lcm m q) * #{x ∈ L | x ≡ t [MOD Nat.lcm m q] ∧
            ((∃ p ∈ Bd, x % p ∈ C₁ p) ∧ ∃ p ∈ Bd, x % p ∈ C₂ p)} - V) * V⁻¹) := by
        linear_combination J (Nat.gcd m q) * mul_inv_cancel₀ hV0
      rw [e1, abs_mul (J (Nat.gcd m q)), abs_of_pos hg, abs_mul, abs_of_pos (inv_pos.2 hVpos)]
      have h3 : |J (Nat.lcm m q) * #{x ∈ L | x ≡ t [MOD Nat.lcm m q] ∧
          ((∃ p ∈ Bd, x % p ∈ C₁ p) ∧ ∃ p ∈ Bd, x % p ∈ C₂ p)} - V| * V⁻¹ ≤ e := by
        rw [← div_eq_mul_inv, div_le_iff₀ hVpos]
        exact h
      calc J (Nat.gcd m q) * (|J (Nat.lcm m q) * #{x ∈ L | x ≡ t [MOD Nat.lcm m q] ∧
            ((∃ p ∈ Bd, x % p ∈ C₁ p) ∧ ∃ p ∈ Bd, x % p ∈ C₂ p)} - V| * V⁻¹)
          ≤ J (Nat.gcd m q) * e := mul_le_mul_of_nonneg_left h3 hg.le
        _ = e * J (Nat.gcd m q) := mul_comm _ _
    · rw [ite_eq_right hij]
      have hempty : {x ∈ L | (x ≡ i.1 [MOD m] ∧ x ≡ j.1 [MOD q]) ∧
          ((∃ p ∈ Bd, x % p ∈ C₁ p) ∧ ∃ p ∈ Bd, x % p ∈ C₂ p)} = ∅ := by
        rw [filter_eq_empty_iff]
        rintro x _ ⟨⟨h1, h2⟩, _⟩
        exact hij ((Nat.ModEq.of_dvd (Nat.gcd_dvd_left m q) h1.symm).trans
          (Nat.ModEq.of_dvd (Nat.gcd_dvd_right m q) h2))
      rw [hempty, card_empty]
      simp
  obtain ⟨f, hf, hcls⟩ := exists_weight_perturbation {x // x ∈ L} (fun k => k.1) J B
    (fun k => if ((∃ p ∈ Bd, k.1 % p ∈ C₁ p) ∧ ∃ p ∈ Bd, k.1 % p ∈ C₂ p) then V⁻¹ else 0)
    (fun _ => U⁻¹) e hw0 hJ' he0 he1 hsmall hone htwo hu
  have hfa : ∀ k, |f k| ≤ a / 2 := by
    intro k
    have h := hf k
    have : 4 * (B : ℝ) ^ 2 * e = a / 2 := by
      rw [he]
      linear_combination (a / 2) * mul_inv_cancel₀ hB2pos.ne'
    linarith
  refine ⟨fun x => if hx : x ∈ L then
    U * ((if ((∃ p ∈ Bd, x % p ∈ C₁ p) ∧ ∃ p ∈ Bd, x % p ∈ C₂ p) then V⁻¹ else 0) *
      (1 + f ⟨x, hx⟩)) else 0, fun q hq r => ?_, fun x hxW hxS => ?_⟩
  · by_cases hex : ∃ i ∈ L, i ≡ r [MOD q]
    · obtain ⟨i, hiL, hir⟩ := hex
      have hcl := hcls q hq ⟨i, hiL⟩
      have hset : ∀ x, x ≡ r [MOD q] ↔ x ≡ i [MOD q] := fun x =>
        ⟨fun h => h.trans hir.symm, fun h => h.trans hir⟩
      rw [filter_congr (fun x _ => hset x)]
      have e1 := sum_subtype_filter L (fun x => x ≡ i [MOD q]) (fun k =>
        U * ((if ((∃ p ∈ Bd, k.1 % p ∈ C₁ p) ∧ ∃ p ∈ Bd, k.1 % p ∈ C₂ p) then V⁻¹ else 0) *
          (1 + f k)))
      rw [← e1, ← mul_sum]
      have hcl' : ∑ k ∈ (univ : Finset {x // x ∈ L}) with k.1 ≡ i [MOD q],
          (if ((∃ p ∈ Bd, k.1 % p ∈ C₁ p) ∧ ∃ p ∈ Bd, k.1 % p ∈ C₂ p) then V⁻¹ else 0) *
            (1 + f k) = #{x ∈ L | x ≡ i [MOD q]} * U⁻¹ := by
        rw [hcl, hsumU (fun x => x ≡ i [MOD q])]
      rw [hcl']
      linear_combination (#{x ∈ L | x ≡ i [MOD q]} : ℝ) * mul_inv_cancel₀ hU0
    · push Not at hex
      have h1 : {x ∈ L | x ≡ r [MOD q]} = ∅ := by
        rw [filter_eq_empty_iff]
        exact fun x hx => hex x hx
      rw [h1, sum_empty, card_empty, Nat.cast_zero]
  · have hxL : x ∈ L := mem_filter.2 ⟨hxW, hxS⟩
    simp only [dite_eq_left hxL]
    obtain ⟨hf1, hf2⟩ := abs_le.1 (hfa ⟨x, hxL⟩)
    by_cases hT : (∃ p ∈ Bd, x % p ∈ C₁ p) ∧ ∃ p ∈ Bd, x % p ∈ C₂ p
    · rw [ite_eq_left hT]
      have e2 : U * (V⁻¹ * (1 + f ⟨x, hxL⟩)) = (1 + f ⟨x, hxL⟩) / κ := by
        rw [hV, mul_inv]
        linear_combination ((1 + f ⟨x, hxL⟩) * κ⁻¹) * mul_inv_cancel₀ hU0
      rw [e2]
      have hκpos : 0 < κ := by linarith
      refine ⟨div_nonneg (by linarith) hκpos.le, ?_, fun _ => hT⟩
      rw [div_le_iff₀ hκpos]
      nlinarith [mul_le_mul_of_nonneg_left hκ (by linarith : (0 : ℝ) ≤ 1 + a),
        mul_nonneg ha.le (by linarith : (0 : ℝ) ≤ 1 - a)]
    · rw [ite_eq_right hT]
      refine ⟨by simp, by rw [zero_mul, mul_zero]; linarith, fun h => absurd (by simp) h⟩

end B0101
