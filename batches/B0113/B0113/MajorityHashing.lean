module

public import B0113.QueryHashing
public import B0113.LowerTail

@[expose] public section

namespace B0113

open Finset

variable {h w t B E : ℕ}

def majorityHits (B : ℕ) (Λ : (Fin h ⊕ Fin w) × Fin E → Fin h → ZMod 2)
    (σv : Fin w × Word (Fin h) → Word (Fin E)) (A : Finset (Fin w × Address B E))
    (x : Word (Fin h)) : ℕ :=
  (univ.filter fun j : Fin w => (j, (majorityAddress B Λ σv j x : Address B E)) ∈ A).card

theorem card_word (E : ℕ) : Fintype.card (Word (Fin E)) = 2 ^ E := by
  simp [Word]

theorem sum_pow_majorityHits_le (Λ : (Fin h ⊕ Fin w) × Fin E → Fin h → ZMod 2)
    (A : Finset (Fin w × Address B E)) (x : Word (Fin h)) (ℓ : ℕ) :
    ∑ σ : Fin w × Word (Fin h) → Word (Fin E), ((1 : ℝ) + ℓ) ^ majorityHits B Λ σ A x ≤
      Fintype.card (Fin w × Word (Fin h) → Word (Fin E)) *
        (1 + ℓ * ((A.card : ℝ) / 2 ^ E)) ^ w := by
  set φ : Fin w × Word (Fin h) → Word (Fin E) → ℝ := fun i e =>
    if (i.1, ((window B h i.2, signature (fun k => Λ (Sum.inr i.1, k)) h i.2, e) : Address B E)) ∈ A
    then 1 + ℓ else 1 with hφ
  set T : Finset (Fin w × Word (Fin h)) := univ.image fun j : Fin w => (j, x) with hT
  have hinj : Set.InjOn (fun j : Fin w => (j, x)) (univ : Finset (Fin w)) :=
    fun j _ j' _ he => congrArg Prod.fst he
  have hTc : T.card = w := by
    rw [hT, card_image_of_injOn hinj, card_univ, Fintype.card_fin]
  have hpow : ∀ σ : Fin w × Word (Fin h) → Word (Fin E),
      ((1 : ℝ) + ℓ) ^ majorityHits B Λ σ A x = ∏ i ∈ T, φ i (σ i) := by
    intro σ
    rw [hT, prod_image hinj]
    have e : ∀ j : Fin w, φ (j, x) (σ (j, x)) =
        if (j, (majorityAddress B Λ σ j x : Address B E)) ∈ A then (1 : ℝ) + ℓ else 1 :=
          fun j => rfl
    simp only [e]
    rw [Finset.prod_ite, prod_const, prod_const_one, mul_one]
    rfl
  have hsum1 : ∀ i : Fin w × Word (Fin h), ∑ e, φ i e ≤ 2 ^ E + ℓ * A.card := by
    intro i
    rw [hφ]
    simp only
    rw [Finset.sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
    have hc := card_filter_add_card_filter_not (s := (univ : Finset (Word (Fin E))))
      (p := fun e => (i.1, ((window B h i.2, signature (fun k => Λ (Sum.inr i.1, k)) h i.2, e) :
        Address B E)) ∈ A)
    rw [card_univ, card_word] at hc
    have hA : (univ.filter fun e : Word (Fin E) =>
        (i.1, ((window B h i.2, signature (fun k => Λ (Sum.inr i.1, k)) h i.2, e) :
          Address B E)) ∈ A).card ≤ A.card := by
      refine card_le_card_of_injOn
        (fun e => (i.1, ((window B h i.2, signature (fun k => Λ (Sum.inr i.1, k)) h i.2, e) :
          Address B E))) ?_ ?_
      · intro e he
        rw [coe_filter] at he
        exact he.2
      · intro e _ e' _ he
        simp only [Prod.mk.injEq] at he
        exact he.2.2.2
    have hc': ((univ.filter fun e : Word (Fin E) =>
        (i.1, ((window B h i.2, signature (fun k => Λ (Sum.inr i.1, k)) h i.2, e) :
          Address B E)) ∈ A).card : ℝ) +
        ((univ.filter fun e : Word (Fin E) => ¬ (i.1, ((window B h i.2,
          signature (fun k => Λ (Sum.inr i.1, k)) h i.2, e) : Address B E)) ∈ A).card : ℝ) =
        2 ^ E := by exact_mod_cast hc
    have hA' : ((univ.filter fun e : Word (Fin E) =>
        (i.1, ((window B h i.2, signature (fun k => Λ (Sum.inr i.1, k)) h i.2, e) :
          Address B E)) ∈ A).card : ℝ) ≤ A.card := by exact_mod_cast hA
    have hl : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
    nlinarith
  have hprod : ∏ i ∈ T, ∑ e, φ i e ≤ ((2 : ℝ) ^ E + ℓ * A.card) ^ w := by
    calc ∏ i ∈ T, ∑ e, φ i e ≤ ∏ _i ∈ T, ((2 : ℝ) ^ E + ℓ * A.card) := by
          refine Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun e _ => ?_)
            fun i _ => hsum1 i
          rw [hφ]
          simp only
          split_ifs <;> positivity
      _ = ((2 : ℝ) ^ E + ℓ * A.card) ^ w := by rw [prod_const, hTc]
  have hcoord := sum_prod_coord T φ
  have hN : (Fintype.card (Fin w × Word (Fin h) → Word (Fin E)) : ℝ) =
      ((2 : ℝ) ^ E) ^ Fintype.card (Fin w × Word (Fin h)) := by
    rw [Fintype.card_fun, card_word]
    push_cast
    ring
  have hTle : T.card ≤ Fintype.card (Fin w × Word (Fin h)) := card_le_univ T
  have hE0 : (0 : ℝ) < 2 ^ E := by positivity
  calc ∑ σ : Fin w × Word (Fin h) → Word (Fin E), ((1 : ℝ) + ℓ) ^ majorityHits B Λ σ A x
      = ∑ σ : Fin w × Word (Fin h) → Word (Fin E), ∏ i ∈ T, φ i (σ i) :=
        Finset.sum_congr rfl fun σ _ => hpow σ
    _ = (∏ i ∈ T, ∑ e, φ i e) *
        ((Fintype.card (Word (Fin E)) : ℝ)) ^ (Fintype.card (Fin w × Word (Fin h)) - T.card) :=
        hcoord
    _ ≤ ((2 : ℝ) ^ E + ℓ * A.card) ^ w *
        ((2 : ℝ) ^ E) ^ (Fintype.card (Fin w × Word (Fin h)) - T.card) := by
        rw [card_word]
        push_cast
        gcongr
    _ = ((2 : ℝ) ^ E) ^ Fintype.card (Fin w × Word (Fin h)) *
        (1 + ℓ * ((A.card : ℝ) / 2 ^ E)) ^ w := by
        have e1 : (2 : ℝ) ^ E + ℓ * A.card = 2 ^ E * (1 + ℓ * (A.card / 2 ^ E)) := by
          field_simp
        rw [e1, mul_pow, hTc]
        have hTle' : w ≤ Fintype.card (Fin w × Word (Fin h)) := hTc.symm.le.trans hTle
        have e2 : ((2 : ℝ) ^ E) ^ Fintype.card (Fin w × Word (Fin h)) =
            ((2 : ℝ) ^ E) ^ w * ((2 : ℝ) ^ E) ^ (Fintype.card (Fin w × Word (Fin h)) -
              w) := by
          rw [← pow_add, Nat.add_sub_cancel' hTle']
        rw [e2]
        ring
    _ = _ := by rw [hN]

theorem sum_lowerTail_majorityHits_le (Λ : (Fin h ⊕ Fin w) × Fin E → Fin h → ZMod 2)
    (A : Finset (Fin w × Address B E)) (x : Word (Fin h)) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hwp : (w : ℝ) * (ℓ * ((A.card : ℝ) / 2 ^ E)) ≤ 1) :
    ∑ σ : Fin w × Word (Fin h) → Word (Fin E), lowerTail ℓ (majorityHits B Λ σ A x) ≤
      Fintype.card (Fin w × Word (Fin h) → Word (Fin E)) *
        (3 * (w * (ℓ * ((A.card : ℝ) / 2 ^ E)))) / 2 ^ ℓ := by
  set N : ℝ := ((Fintype.card (Fin w × Word (Fin h) → Word (Fin E)) : ℕ) : ℝ) with hN
  set y : ℝ := ℓ * ((A.card : ℝ) / 2 ^ E) with hy
  have hy0 : 0 ≤ y := by positivity
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have h1 := sum_pow_majorityHits_le (B := B) Λ A x ℓ
  have h2 := one_add_pow_sub_one_le_three hy0 hwp
  have h3 : (0 : ℝ) < 2 ^ ℓ := by positivity
  calc ∑ σ : Fin w × Word (Fin h) → Word (Fin E), lowerTail ℓ (majorityHits B Λ σ A x)
      ≤ ∑ σ : Fin w × Word (Fin h) → Word (Fin E),
          (((1 : ℝ) + ℓ) ^ majorityHits B Λ σ A x - 1) / 2 ^ ℓ :=
        Finset.sum_le_sum fun σ _ => lowerTail_le_pow_sub hℓ _
    _ = ((∑ σ : Fin w × Word (Fin h) → Word (Fin E), ((1 : ℝ) + ℓ) ^ majorityHits B Λ σ A x) -
          N) / 2 ^ ℓ := by
        rw [← Finset.sum_div, Finset.sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
          mul_one]
    _ ≤ (N * (1 + y) ^ w - N) / 2 ^ ℓ := by gcongr
    _ = N * ((1 + y) ^ w - 1) / 2 ^ ℓ := by ring
    _ ≤ N * (3 * (w * y)) / 2 ^ ℓ := by gcongr

theorem card_majorityHash_bad_mul_le (Λ : (Fin h ⊕ Fin w) × Fin E → Fin h → ZMod 2)
    (ℓ : Word (Fin h) → ℕ) (A : Finset (Fin w × Address B E)) {q K : ℕ} (ht : 1 ≤ t)
    (hℓ : ∀ x, ℓ x ≤ h) (hA : A.card ≤ q) (hE : 3 * w * h * q * 2 ^ (15 * t) ≤ 2 ^ E)
    (hK : 2 * K ≤ 2 ^ (4 * t)) (hM : ∑ x, ((2 : ℝ) ^ ℓ x)⁻¹ ≤ 2 ^ (10 * t)) :
    (univ.filter fun σ : Fin w × Word (Fin h) → Word (Fin E) =>
        1 ≤ ∑ x ∈ univ.filter (fun x => 64 * t ≤ ℓ x),
          lowerTail (ℓ x) (majorityHits B Λ σ A x)).card * 2 ^ (4 * t * K) ≤
      Fintype.card (Fin w × Word (Fin h) → Word (Fin E)) := by
  classical
  set N : ℝ := ((Fintype.card (Fin w × Word (Fin h) → Word (Fin E)) : ℕ) : ℝ) with hN
  set L := univ.filter (fun x : Word (Fin h) => 64 * t ≤ ℓ x) with hL
  set Z : Word (Fin h) → (Fin w × Word (Fin h) → Word (Fin E)) → ℝ :=
    fun x σ => lowerTail (ℓ x) (majorityHits B Λ σ A x) with hZ
  set u : ℝ := ((2 : ℝ) ^ (8 * t))⁻¹ with hu
  set p : ℝ := (A.card : ℝ) / 2 ^ E with hp
  have hNpos : 0 < N := by
    rw [hN]
    exact_mod_cast Fintype.card_pos
  have hE0 : (0 : ℝ) < 2 ^ E := by positivity
  have hu0 : 0 ≤ u := by positivity
  have hp0 : 0 ≤ p := by positivity
  let C : Word (Fin h) → Finset (Fin w × Word (Fin h)) := fun x => univ.image fun j => (j, x)
  have hC : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → Disjoint (C a) (C b) := by
    intro a _ b _ hab
    rw [disjoint_left]
    intro i hia hib
    simp only [C, mem_image, mem_univ, true_and] at hia hib
    obtain ⟨j, rfl⟩ := hia
    obtain ⟨j', hj'⟩ := hib
    exact hab (congrArg Prod.snd hj').symm
  have hZc : ∀ a ∈ L, ∀ σ σ', (∀ i ∈ C a, σ i = σ' i) → Z a σ = Z a σ' := by
    intro a _ σ σ' hσ
    simp only [hZ, majorityHits, majorityAddress]
    congr 2
    refine Finset.filter_congr fun j _ => ?_
    rw [hσ (j, a) (mem_image_of_mem _ (mem_univ j))]
  have hZ0 : ∀ a ∈ L, ∀ σ, 0 ≤ Z a σ := fun a _ σ => lowerTail_nonneg _ _
  have hZu : ∀ a ∈ L, ∀ σ, Z a σ ≤ u := by
    intro a ha σ
    have h1 := lowerTail_le_of_le (mem_filter.mp ha).2 (majorityHits B Λ σ A a)
    have h2 : ((1 : ℝ) / 256) ^ t = u := by
      rw [hu, pow_mul, ← inv_pow]
      norm_num
    rw [← h2]
    exact h1
  have hwhp : (w : ℝ) * (h * p) * 2 ^ (15 * t) ≤ 1 / 3 := by
    have h1 : ((3 * w * h * q * 2 ^ (15 * t) : ℕ) : ℝ) ≤ ((2 ^ E : ℕ) : ℝ) := by
      exact_mod_cast hE
    push_cast at h1
    have h2 : (A.card : ℝ) ≤ q := by exact_mod_cast hA
    rw [hp]
    have h3 : (w : ℝ) * (h * (A.card / 2 ^ E)) * 2 ^ (15 * t) =
        w * h * A.card * 2 ^ (15 * t) / 2 ^ E := by ring
    rw [h3, div_le_iff₀ hE0]
    have h4 : (0 : ℝ) ≤ w * h * 2 ^ (15 * t) := by positivity
    nlinarith
  have h15 : (1 : ℝ) ≤ 2 ^ (15 * t) := one_le_pow₀ (by norm_num)
  have hmean1 : ∀ x ∈ L, ∑ σ, Z x σ ≤ N * (3 * (w * (h * p))) * ((2 : ℝ) ^ ℓ x)⁻¹ := by
    intro x hx
    have hℓ1 : 1 ≤ ℓ x := by
      have := (mem_filter.mp hx).2
      omega
    have hℓh : (ℓ x : ℝ) ≤ h := by exact_mod_cast hℓ x
    have hwp : (w : ℝ) * (ℓ x * p) ≤ 1 := by
      have : (w : ℝ) * (ℓ x * p) ≤ w * (h * p) := by gcongr
      have h5 : (w : ℝ) * (h * p) ≤ 1 / 3 := by
        have h6 : (0 : ℝ) ≤ w * (h * p) := by positivity
        nlinarith
      linarith
    have key := sum_lowerTail_majorityHits_le (B := B) Λ A x hℓ1 hwp
    calc ∑ σ, Z x σ ≤ N * (3 * (w * (ℓ x * p))) / 2 ^ ℓ x := key
      _ ≤ N * (3 * (w * (h * p))) / 2 ^ ℓ x := by gcongr
      _ = N * (3 * (w * (h * p))) * ((2 : ℝ) ^ ℓ x)⁻¹ := by rw [div_eq_mul_inv]
  have hmean : ∑ x ∈ L, ∑ σ, Z x σ ≤ N * (3 * (w * (h * p)) * 2 ^ (10 * t)) := by
    calc ∑ x ∈ L, ∑ σ, Z x σ ≤ ∑ x ∈ L, N * (3 * (w * (h * p))) * ((2 : ℝ) ^ ℓ x)⁻¹ :=
          Finset.sum_le_sum hmean1
      _ = N * (3 * (w * (h * p))) * ∑ x ∈ L, ((2 : ℝ) ^ ℓ x)⁻¹ := by rw [Finset.mul_sum]
      _ ≤ N * (3 * (w * (h * p))) * ∑ x, ((2 : ℝ) ^ ℓ x)⁻¹ := by
          gcongr
          exact subset_univ _
      _ ≤ N * (3 * (w * (h * p))) * 2 ^ (10 * t) := by gcongr
      _ = N * (3 * (w * (h * p)) * 2 ^ (10 * t)) := by ring
  set c : ℝ := 3 * (w * (h * p)) * 2 ^ (10 * t) + K * u with hc
  have hc0 : 0 ≤ c := by positivity
  have hmom : ∀ j, j ≤ K → ∑ σ, (∑ x ∈ L, Z x σ) ^ j ≤ N * c ^ j := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [pow_zero, sum_const, card_univ, nsmul_eq_mul, mul_one]
      exact le_refl _
    | succ j ih =>
      intro hj
      have ih' := ih (by omega)
      have hstep := sum_pow_bounded_step L C Z hC hZc hu0 hZ0 hZu j
      have hS0 : 0 ≤ ∑ σ, (∑ x ∈ L, Z x σ) ^ j :=
        Finset.sum_nonneg fun σ _ => pow_nonneg (Finset.sum_nonneg fun x hx => hZ0 x hx σ) j
      have hju : (j : ℝ) * u ≤ K * u := by
        have : (j : ℝ) ≤ K := by exact_mod_cast (show j ≤ K by omega)
        exact mul_le_mul_of_nonneg_right this hu0
      have hfac : (∑ x ∈ L, ∑ σ, Z x σ) + j * u * N ≤ N * c := by
        rw [hc]
        nlinarith
      have h1 : (∑ σ, (∑ x ∈ L, Z x σ) ^ (j + 1)) * N ≤ (N * c) * (N * c ^ j) := by
        calc (∑ σ, (∑ x ∈ L, Z x σ) ^ (j + 1)) * N
            ≤ ((∑ x ∈ L, ∑ σ, Z x σ) + j * u * N) * ∑ σ, (∑ x ∈ L, Z x σ) ^ j := hstep
          _ ≤ (N * c) * (N * c ^ j) := by
              apply mul_le_mul hfac ih' hS0
              positivity
      have h2 : (∑ σ, (∑ x ∈ L, Z x σ) ^ (j + 1)) * N ≤ (N * c ^ (j + 1)) * N := by
        calc _ ≤ (N * c) * (N * c ^ j) := h1
          _ = (N * c ^ (j + 1)) * N := by ring
      exact le_of_mul_le_mul_right h2 hNpos
  set bad := (univ.filter fun σ : Fin w × Word (Fin h) → Word (Fin E) =>
    1 ≤ ∑ x ∈ L, Z x σ) with hbad
  have hmark : (bad.card : ℝ) ≤ N * c ^ K := by
    have h1 := card_mul_le_sum (fun σ : Fin w × Word (Fin h) → Word (Fin E) =>
      (∑ x ∈ L, Z x σ) ^ K) (fun σ => pow_nonneg (Finset.sum_nonneg fun x hx => hZ0 x hx σ) K) 1
    rw [mul_one] at h1
    have hsub : bad ⊆ univ.filter fun σ : Fin w × Word (Fin h) → Word (Fin E) =>
        1 ≤ (∑ x ∈ L, Z x σ) ^ K := by
      intro σ hσ
      rw [hbad, mem_filter] at hσ
      rw [mem_filter]
      exact ⟨mem_univ _, one_le_pow₀ hσ.2⟩
    have h2 : (bad.card : ℝ) ≤ (univ.filter fun σ : Fin w × Word (Fin h) → Word (Fin E) =>
        1 ≤ (∑ x ∈ L, Z x σ) ^ K).card := by exact_mod_cast card_le_card hsub
    linarith [hmom K le_rfl]
  have hc4 : c * 2 ^ (4 * t) ≤ 1 := by
    have h1 : 3 * (w * (h * p)) * 2 ^ (10 * t) * 2 ^ (4 * t) ≤ 1 / 2 := by
      have e : (3 : ℝ) * (w * (h * p)) * 2 ^ (10 * t) * 2 ^ (4 * t) * 2 ^ t =
          3 * (w * (h * p) * 2 ^ (15 * t)) := by
        rw [show 15 * t = 10 * t + 4 * t + t by ring, pow_add, pow_add]
        ring
      have h2t : (2 : ℝ) ≤ 2 ^ t := by
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ t := pow_le_pow_right₀ (by norm_num) ht
      have h0 : (0 : ℝ) ≤ 3 * (w * (h * p)) * 2 ^ (10 * t) * 2 ^ (4 * t) := by positivity
      nlinarith
    have h2 : (K : ℝ) * u * 2 ^ (4 * t) ≤ 1 / 2 := by
      have hK' : ((2 * K : ℕ) : ℝ) ≤ ((2 ^ (4 * t) : ℕ) : ℝ) := by exact_mod_cast hK
      push_cast at hK'
      have e : (K : ℝ) * u * 2 ^ (4 * t) = K * 2 ^ (4 * t) / 2 ^ (8 * t) := by
        rw [hu]
        field_simp
      have e2 : (2 : ℝ) ^ (8 * t) = 2 ^ (4 * t) * 2 ^ (4 * t) := by
        rw [← pow_add]
        ring_nf
      rw [e, e2, div_le_iff₀ (by positivity)]
      have h4 : (0 : ℝ) < 2 ^ (4 * t) := by positivity
      nlinarith
    rw [hc]
    linarith [h1, h2, show (3 * (w * (h * p)) * 2 ^ (10 * t) + K * u) * 2 ^ (4 * t) =
      3 * (w * (h * p)) * 2 ^ (10 * t) * 2 ^ (4 * t) + K * u * 2 ^ (4 * t) by ring]
  have hfin : (bad.card : ℝ) * 2 ^ (4 * t * K) ≤ N := by
    calc (bad.card : ℝ) * 2 ^ (4 * t * K) ≤ N * c ^ K * 2 ^ (4 * t * K) := by gcongr
      _ = N * (c * 2 ^ (4 * t)) ^ K := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ N * 1 ^ K := by gcongr
      _ = N := by rw [one_pow, mul_one]
  rw [hN] at hfin
  exact_mod_cast hfin

theorem exists_majorityHash (Λ : (Fin h ⊕ Fin w) × Fin E → Fin h → ZMod 2)
    (σg : Fin h × Word (Fin h) → Word (Fin E)) {q K L : ℕ} (ht : 1 ≤ t)
    (hE : 3 * w * h * q * 2 ^ (15 * t) ≤ 2 ^ E) (hK : 2 * K ≤ 2 ^ (4 * t))
    (hM : ∀ G : Finset (Fin h × Address B E), G.card ≤ 2 * q →
      ∑ x, ((2 : ℝ) ^ cleanCount t B Λ G σg x)⁻¹ ≤ 2 ^ (10 * t))
    (hLg : Fintype.card (Fin h × Address B E) + 1 ≤ 2 ^ L)
    (hLv : Fintype.card (Fin w × Address B E) + 1 ≤ 2 ^ L) (hKL : 3 * q * L < 4 * t * K) :
    ∃ σv : Fin w × Word (Fin h) → Word (Fin E), ∀ (G : Finset (Fin h × Address B E))
      (A : Finset (Fin w × Address B E)), G.card ≤ 2 * q → A.card ≤ q →
        ∑ x ∈ univ.filter (fun x => 64 * t ≤ cleanCount t B Λ G σg x),
          lowerTail (cleanCount t B Λ G σg x) (majorityHits B Λ σv A x) < 1 := by
  classical
  set Gs := (univ : Finset (Finset (Fin h × Address B E))).filter fun G => G.card ≤ 2 * q
    with hGsdef
  set As := (univ : Finset (Finset (Fin w × Address B E))).filter fun A => A.card ≤ q
    with hAsdef
  set P := Gs ×ˢ As with hP
  let bad : Finset (Fin h × Address B E) × Finset (Fin w × Address B E) →
      Finset (Fin w × Word (Fin h) → Word (Fin E)) := fun GA =>
    univ.filter fun σ => 1 ≤ ∑ x ∈ univ.filter (fun x => 64 * t ≤ cleanCount t B Λ GA.1 σg x),
      lowerTail (cleanCount t B Λ GA.1 σg x) (majorityHits B Λ σ GA.2 x)
  set N := Fintype.card (Fin w × Word (Fin h) → Word (Fin E)) with hN
  have hNpos : 0 < N := Fintype.card_pos
  have hGs : Gs.card ≤ 2 ^ (2 * q * L) := by
    calc Gs.card ≤ (Fintype.card (Fin h × Address B E) + 1) ^ (2 * q) := card_small_finsets_le _
      _ ≤ (2 ^ L) ^ (2 * q) := Nat.pow_le_pow_left hLg _
      _ = 2 ^ (2 * q * L) := by rw [← pow_mul, mul_comm L]
  have hAs : As.card ≤ 2 ^ (q * L) := by
    calc As.card ≤ (Fintype.card (Fin w × Address B E) + 1) ^ q := card_small_finsets_le _
      _ ≤ (2 ^ L) ^ q := Nat.pow_le_pow_left hLv _
      _ = 2 ^ (q * L) := by rw [← pow_mul, mul_comm L]
  have hPc : P.card ≤ 2 ^ (3 * q * L) := by
    rw [hP, card_product]
    calc Gs.card * As.card ≤ 2 ^ (2 * q * L) * 2 ^ (q * L) := Nat.mul_le_mul hGs hAs
      _ = 2 ^ (3 * q * L) := by rw [← pow_add]; ring_nf
  have hclean : ∀ G : Finset (Fin h × Address B E), ∀ x, cleanCount t B Λ G σg x ≤ h := by
    intro G x
    unfold cleanCount
    exact (card_filter_le _ _).trans (by rw [card_univ, Fintype.card_fin])
  have hsum : (∑ GA ∈ P, (bad GA).card) * 2 ^ (4 * t * K) ≤ P.card * N := by
    rw [Finset.sum_mul]
    calc ∑ GA ∈ P, (bad GA).card * 2 ^ (4 * t * K) ≤ ∑ _GA ∈ P, N := by
          refine Finset.sum_le_sum fun GA hGA => ?_
          rw [hP, mem_product] at hGA
          exact card_majorityHash_bad_mul_le Λ (fun x => cleanCount t B Λ GA.1 σg x) GA.2 ht
            (hclean GA.1) (mem_filter.mp hGA.2).2 hE hK (hM GA.1 (mem_filter.mp hGA.1).2)
      _ = P.card * N := by rw [sum_const, smul_eq_mul]
  have hlt : ∑ GA ∈ P, (bad GA).card < N := by
    by_contra hc
    push Not at hc
    have h1 : N * 2 ^ (4 * t * K) ≤ N * 2 ^ (3 * q * L) := by
      calc N * 2 ^ (4 * t * K) ≤ (∑ GA ∈ P, (bad GA).card) * 2 ^ (4 * t * K) :=
            Nat.mul_le_mul_right _ hc
        _ ≤ P.card * N := hsum
        _ ≤ 2 ^ (3 * q * L) * N := Nat.mul_le_mul_right _ hPc
        _ = N * 2 ^ (3 * q * L) := mul_comm _ _
    have h2 : 2 ^ (3 * q * L) < 2 ^ (4 * t * K) := Nat.pow_lt_pow_right (by norm_num) hKL
    have h3 : N * 2 ^ (3 * q * L) < N * 2 ^ (4 * t * K) := (Nat.mul_lt_mul_left hNpos).2 h2
    exact absurd h1 (not_le.mpr h3)
  obtain ⟨σ, hσ⟩ : ∃ σ, σ ∉ P.biUnion bad := by
    by_contra hc
    push Not at hc
    have : (univ : Finset (Fin w × Word (Fin h) → Word (Fin E))).card ≤
        (P.biUnion bad).card := card_le_card fun σ _ => hc σ
    rw [card_univ] at this
    exact absurd (this.trans card_biUnion_le) (not_le.mpr hlt)
  refine ⟨σ, fun G A hG hA => ?_⟩
  have hmem : (G, A) ∈ P := by
    rw [hP, mem_product]
    exact ⟨mem_filter.mpr ⟨mem_univ _, hG⟩, mem_filter.mpr ⟨mem_univ _, hA⟩⟩
  have hnot : σ ∉ bad (G, A) := fun hb => hσ (mem_biUnion.mpr ⟨(G, A), hmem, hb⟩)
  simp only [bad, mem_filter, mem_univ, true_and, not_le] at hnot
  exact hnot

end B0113
