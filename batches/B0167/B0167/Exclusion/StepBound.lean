module

public import B0167.Exclusion.Reveal
public import B0167.Subset.TransportMain

@[expose] public section

namespace B0167

open Finset Real

noncomputable section

variable {n s : ℕ}

theorem sum_powersetCard_map_perm (m : ℕ) (ρ : Equiv.Perm (Fin n)) (G : Finset (Fin n) → ℝ) :
    ∑ B ∈ powersetCard m (univ : Finset (Fin n)), G (B.map ρ.toEmbedding) =
      ∑ B ∈ powersetCard m (univ : Finset (Fin n)), G B := by
  refine Finset.sum_nbij' (fun B => B.map ρ.toEmbedding) (fun B => B.map ρ.symm.toEmbedding)
    ?_ ?_ ?_ ?_ ?_
  · intro B hB
    simp only [mem_powersetCard] at hB ⊢
    exact ⟨subset_univ _, by rw [Finset.card_map, hB.2]⟩
  · intro B hB
    simp only [mem_powersetCard] at hB ⊢
    exact ⟨subset_univ _, by rw [Finset.card_map, hB.2]⟩
  · intro B _
    ext z
    simp [Finset.mem_map_equiv]
  · intro B _
    ext z
    simp [Finset.mem_map_equiv]
  · intro B _
    rfl

theorem sum_powersetCard_mem (hn : 0 < n) (m : ℕ) (y : Fin n) :
    ∑ B ∈ powersetCard m (univ : Finset (Fin n)), (if y ∈ B then (1 : ℝ) else 0) =
      m * n.choose m / n := by
  set T : Fin n → ℝ := fun y => ∑ B ∈ powersetCard m (univ : Finset (Fin n)),
    if y ∈ B then (1 : ℝ) else 0 with hT
  have hsym : ∀ y', T y' = T y := fun y' => by
    simp only [hT]
    conv_lhs => rw [← sum_powersetCard_map_perm m (Equiv.swap y y')]
    refine Finset.sum_congr rfl fun B _ => ?_
    simp only [Finset.mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_right]
  have htot : ∑ y', T y' = m * n.choose m := by
    simp only [hT]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun B hB => (show ∑ y', (if y' ∈ B then (1 : ℝ) else 0) = m by
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
        (mem_powersetCard.1 hB).2])]
    rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  rw [Finset.sum_congr rfl fun y' _ => hsym y', Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at htot
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  show T y = _
  rw [eq_div_iff hn', mul_comm]
  exact htot

theorem swap_mem_iff {P : Finset (Fin n)} {x x' : Fin n} (hx : x ∈ P) (hx' : x' ∈ P)
    (z : Fin n) : Equiv.swap x x' z ∈ P ↔ z ∈ P := by
  rcases eq_or_ne z x with h1 | h1
  · subst h1
    simp [Equiv.swap_apply_left, hx, hx']
  rcases eq_or_ne z x' with h2 | h2
  · subst h2
    simp [Equiv.swap_apply_right, hx, hx']
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem map_swap_inter {P : Finset (Fin n)} {x x' : Fin n} (hx : x ∈ P) (hx' : x' ∈ P)
    (B : Finset (Fin n)) :
    B.map (Equiv.swap x x').toEmbedding ∩ P = (B ∩ P).map (Equiv.swap x x').toEmbedding := by
  ext z
  simp only [mem_inter, Finset.mem_map_equiv, Equiv.symm_swap]
  rw [swap_mem_iff hx hx' z]

theorem avgSub_pair_le {P : Finset (Fin n)} {x y : Fin n} (hx : x ∈ P) (hy : y ∉ P) {m : ℕ}
    (hmn : m ≤ n) (hn : 0 < n) :
    avgSub n m (fun B => if x ∈ B ∧ y ∈ B then (((B ∩ P).card : ℕ) : ℝ)⁻¹ else 0) ≤
      (m : ℝ) / n / P.card := by
  set S : Fin n → ℝ := fun x' => ∑ B ∈ powersetCard m (univ : Finset (Fin n)),
    if x' ∈ B ∧ y ∈ B then (((B ∩ P).card : ℕ) : ℝ)⁻¹ else 0 with hS
  have hsym : ∀ x' ∈ P, S x' = S x := fun x' hx' => by
    have hyx : y ≠ x := fun h => hy (h ▸ hx)
    have hyx' : y ≠ x' := fun h => hy (h ▸ hx')
    simp only [hS]
    conv_lhs => rw [← sum_powersetCard_map_perm m (Equiv.swap x x')]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [map_swap_inter hx hx' B, Finset.card_map]
    simp only [Finset.mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hyx hyx']
  have hsum : ∑ x' ∈ P, S x' ≤
      ∑ B ∈ powersetCard m (univ : Finset (Fin n)), (if y ∈ B then (1 : ℝ) else 0) := by
    simp only [hS]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun B _ => ?_
    by_cases hyB : y ∈ B
    · rw [ite_eq_left hyB]
      have hf : P.filter (fun x' => x' ∈ B ∧ y ∈ B) = B ∩ P := by
        ext z
        simp [hyB, and_comm]
      rw [← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul]
      rcases eq_or_ne (((B ∩ P).card : ℕ) : ℝ) 0 with h | h
      · rw [h]
        norm_num
      · rw [mul_inv_cancel₀ h]
    · rw [ite_eq_right hyB]
      exact le_of_eq (Finset.sum_eq_zero fun x' _ => by rw [ite_eq_right fun h => hyB h.2])
  rw [Finset.sum_congr rfl hsym, Finset.sum_const, nsmul_eq_mul, sum_powersetCard_mem hn] at hsum
  have hP : (0 : ℝ) < P.card := by exact_mod_cast Finset.card_pos.2 ⟨x, hx⟩
  have hC : (0 : ℝ) < n.choose m := by exact_mod_cast Nat.choose_pos hmn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold avgSub
  show S x / n.choose m ≤ _
  rw [div_le_iff₀ hC]
  have e : (m : ℝ) / n / P.card * n.choose m = (m * n.choose m / n) / P.card := by ring
  rw [e, le_div_iff₀ hP, mul_comm]
  exact hsum

theorem sq_sqrt_siteClassMass_sub_le {μ : (Fin n → Fin s) → ℝ} (hμ0 : ∀ σ, 0 ≤ μ σ)
    (hμs : ∀ σ (x y : Fin n), μ (σ ∘ Equiv.swap x y) = μ σ) {B : Finset (Fin n)} {x y : Fin n}
    (hx : x ∈ B) (hy : y ∈ B) (c : Fin s) (f : (Fin n → Fin s) → ℝ)
    (p : (Fin n → Fin s) × Fin s) :
    (√(siteClassMass B c (fun σ => μ σ * f σ ^ 2) x p) -
        √(siteClassMass B c (fun σ => μ σ * f σ ^ 2) y p)) ^ 2 ≤
      siteClassMass B c (fun σ => μ σ * (f σ - f (σ ∘ Equiv.swap x y)) ^ 2) x p := by
  by_cases hxy : x = y
  · subst hxy
    rw [sub_self, zero_pow two_ne_zero]
    exact siteClassMass_nonneg (fun σ => mul_nonneg (hμ0 σ) (sq_nonneg _)) x p
  have hw : ∀ σ, 0 ≤ (if restrictCompl B c σ = p.1 ∧ σ x = p.2 then μ σ else 0) :=
    fun σ => by split_ifs <;> first | exact hμ0 σ | exact le_rfl
  have hx' : siteClassMass B c (fun σ => μ σ * f σ ^ 2) x p =
      ∑ σ, (if restrictCompl B c σ = p.1 ∧ σ x = p.2 then μ σ else 0) * f σ ^ 2 := by
    simp only [siteClassMass]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs <;> ring
  rw [hx', siteClassMass_mul_sq_comp_swap hμs hx hy c f p]
  refine (sq_sqrt_sub_sqrt_le hw _ _).trans (le_of_eq ?_)
  simp only [siteClassMass]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs <;> ring

theorem variance_unifOn {m : ℕ} {B : Finset (Fin n)} (hB : B.card = m) (hm : 1 ≤ m)
    (g : Fin n → ℝ) :
    variance (unifOn m B) g = ((2 : ℝ) * m ^ 2)⁻¹ * ∑ x ∈ B, ∑ y ∈ B, (g x - g y) ^ 2 := by
  unfold variance
  rw [sum_unifOn_mul, sum_unifOn_mul]
  set a := (m : ℝ)⁻¹ * ∑ y ∈ B, g y with ha
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hsum : ∑ x ∈ B, (g x - a) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hB, nsmul_eq_mul, ha, ← mul_assoc,
      mul_inv_cancel₀ hm0, one_mul, sub_self]
  have hsum' : ∑ x ∈ B, (g x - a) * 2 = 0 := by
    rw [← Finset.sum_mul, hsum, zero_mul]
  have e : ∑ x ∈ B, ∑ y ∈ B, (g x - g y) ^ 2 = 2 * m * ∑ x ∈ B, (g x - a) ^ 2 := by
    have h1 : ∀ x y, (g x - g y) ^ 2 =
        (g x - a) ^ 2 + (g y - a) ^ 2 - (g x - a) * 2 * (g y - a) := fun x y => by ring
    simp only [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, hB,
      nsmul_eq_mul, ← Finset.mul_sum, hsum, mul_zero, sub_zero]
    ring
  rw [e]
  field_simp

theorem posLog_max_div_le {t M : ℝ} (ht : 0 ≤ t) (hM : 1 ≤ M) : posLog (max 1 t / M) ≤ t / M := by
  have hM0 : 0 < M := by linarith
  have htM : 0 ≤ t / M := div_nonneg ht hM0.le
  simp only [posLog]
  refine max_le htM ?_
  rcases le_total t 1 with h | h
  · rw [max_eq_left h]
    have : Real.log (1 / M) ≤ 0 :=
      Real.log_nonpos (div_nonneg zero_le_one hM0.le) (by rw [div_le_one hM0]; exact hM)
    linarith
  · rw [max_eq_right h]
    have := Real.log_le_sub_one_of_pos (div_pos (show (0 : ℝ) < t by linarith) hM0)
    linarith

theorem ent_siteClassMass_le {μ : (Fin n → Fin s) → ℝ} {k : Fin s → ℕ} (hμ0 : ∀ σ, 0 ≤ μ σ)
    (hμc : ∀ σ, μ σ ≠ 0 → σ ∈ colourings k) (f : (Fin n → Fin s) → ℝ) {M : ℝ} (hM : 1 ≤ M)
    {B : Finset (Fin n)} {m : ℕ} (hB : B.card = m) (hm : 1 ≤ m) (c : Fin s)
    (p : (Fin n → Fin s) × Fin s) :
    ent (unifOn m B) (fun x => siteClassMass B c (fun σ => μ σ * f σ ^ 2) x p) ≤
      2 * truncatedEnergy M (unifOn m B)
          (fun x => √(siteClassMass B c (fun σ => μ σ * f σ ^ 2) x p)) +
        4 * ((m : ℝ) / remainingCount k B p.1 p.2 / M) *
          variance (unifOn m B)
            (fun x => √(siteClassMass B c (fun σ => μ σ * f σ ^ 2) x p)) := by
  have hν0 : ∀ σ, 0 ≤ μ σ * f σ ^ 2 := fun σ => mul_nonneg (hμ0 σ) (sq_nonneg _)
  have hνc : ∀ σ, μ σ * f σ ^ 2 ≠ 0 → σ ∈ colourings k := fun σ h =>
    hμc σ fun h' => h (by rw [h', zero_mul])
  have hg2 : ∀ x, √(siteClassMass B c (fun σ => μ σ * f σ ^ 2) x p) ^ 2 =
      siteClassMass B c (fun σ => μ σ * f σ ^ 2) x p := fun x =>
    Real.sq_sqrt (siteClassMass_nonneg hν0 x p)
  have hp0 : ∀ x, 0 ≤ unifOn m B x := unifOn_nonneg m B
  have hp1 : ∑ x, unifOn m B x = 1 := sum_unifOn hm hB
  have hM0 : 0 < M := by linarith
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hΦ := truncatedEnergy_nonneg hM hp0
    (fun x => √(siteClassMass B c (fun σ => μ σ * f σ ^ 2) x p))
  have hV : 0 ≤ variance (unifOn m B)
      (fun x => √(siteClassMass B c (fun σ => μ σ * f σ ^ 2) x p)) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hp0 i) (sq_nonneg _)
  have hsum := sum_mem_siteClassMass_eq hνc B c p
  have hent : ent (unifOn m B) (fun x => siteClassMass B c (fun σ => μ σ * f σ ^ 2) x p) =
      ent (unifOn m B) (fun x => √(siteClassMass B c (fun σ => μ σ * f σ ^ 2) x p) ^ 2) := by
    simp only [hg2]
  rw [hent]
  have hq : 0 ≤ (m : ℝ) / remainingCount k B p.1 p.2 / M := by positivity
  rcases Nat.eq_zero_or_pos (remainingCount k B p.1 p.2) with hr0 | hr1
  · have hz : ∀ x ∈ B, siteClassMass B c (fun σ => μ σ * f σ ^ 2) x p = 0 := by
      have h0 : ∑ y ∈ B, siteClassMass B c (fun σ => μ σ * f σ ^ 2) y p = 0 := by
        rw [hsum, hr0]
        simp
      exact (Finset.sum_eq_zero_iff_of_nonneg fun y _ => siteClassMass_nonneg hν0 y p).1 h0
    have he : ent (unifOn m B)
        (fun x => √(siteClassMass B c (fun σ => μ σ * f σ ^ 2) x p) ^ 2) = 0 := by
      rw [ent_unifOn_eq, Finset.sum_eq_zero fun x hx => by rw [hg2, hz x hx, zero_mul],
        mul_zero]
    rw [he]
    have := mul_nonneg hq hV
    linarith
  · set r : ℝ := (remainingCount k B p.1 p.2 : ℝ) with hrdef
    have hrpos : (0 : ℝ) < r := Nat.cast_pos.2 hr1
    set C := classMass B c (fun σ => μ σ * f σ ^ 2) p.1 with hCdef
    have hC0 : 0 ≤ C := Finset.sum_nonneg fun σ _ => by
      split_ifs <;> first | exact hν0 σ | exact le_rfl
    set R : ℝ := max 1 ((m : ℝ) / r) with hR
    have hR1 : 1 ≤ R := le_max_left _ _
    have hl2 : l2Norm (unifOn m B)
        (fun x => √(siteClassMass B c (fun σ => μ σ * f σ ^ 2) x p)) ^ 2 =
        (m : ℝ)⁻¹ * (C * r) := by
      rw [l2Norm_sq hp0, sum_unifOn_mul]
      simp only [hg2]
      rw [hsum]
    have hgR : ∀ x, √(siteClassMass B c (fun σ => μ σ * f σ ^ 2) x p) ^ 2 ≤
        R * l2Norm (unifOn m B)
          (fun x => √(siteClassMass B c (fun σ => μ σ * f σ ^ 2) x p)) ^ 2 := fun x => by
      rw [hg2, hl2]
      have h1 := siteClassMass_le_classMass hν0 x p (B := B) (c := c)
      have e : (m : ℝ) / r * ((m : ℝ)⁻¹ * (C * r)) = C * (((m : ℝ) * (m : ℝ)⁻¹) * (r⁻¹ * r)) := by
        ring
      calc siteClassMass B c (fun σ => μ σ * f σ ^ 2) x p ≤ C := h1
        _ = (m : ℝ) / r * ((m : ℝ)⁻¹ * (C * r)) := by
          rw [e, mul_inv_cancel₀ hm0, inv_mul_cancel₀ hrpos.ne', mul_one, mul_one]
        _ ≤ R * ((m : ℝ)⁻¹ * (C * r)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have hmain := ent_sq_le_truncatedEnergy hM hp0 hp1 (fun x => Real.sqrt_nonneg _) hR1 hgR
    have hpl : posLog (R / M) ≤ (m : ℝ) / r / M := posLog_max_div_le (by positivity) hM
    have := mul_le_mul_of_nonneg_right hpl hV
    linarith

theorem minCount_le (k : Fin s → ℕ) (a : Fin s) : minCount k ≤ k a :=
  ciInf_le (OrderBot.bddBelow _) a

theorem minCount_le_two_mul_card {k : Fin s → ℕ} {σ : Fin n → Fin s} (hσ : σ ∈ colourings k)
    {x y : Fin n} (hxy : x ≠ y) :
    minCount k ≤ 2 * ((univ.filter fun z => σ z = σ x).erase y).card := by
  have hk : (univ.filter fun z => σ z = σ x).card = k (σ x) := (mem_filter.1 hσ).2 (σ x)
  have h1 : 1 ≤ ((univ.filter fun z => σ z = σ x).erase y).card :=
    Finset.card_pos.2 ⟨x, Finset.mem_erase.2 ⟨hxy, by simp⟩⟩
  have h2 := Finset.pred_card_le_card_erase (s := univ.filter fun z => σ z = σ x) (a := y)
  have h3 := minCount_le k (σ x)
  omega

theorem sum_ent_le_of_isTruncatedBound {k : Fin s → ℕ} (hn : 2 ≤ n) {M H : ℝ} (hM1 : 1 ≤ M)
    (hMn : M ≤ n) {v : Fin n → Pt n} (hH : IsTruncatedBound M v H) (f : (Fin n → Fin s) → ℝ)
    (hv : ∀ x y, swapDefect k f x y ≤ ‖v x - v y‖ ^ 2) {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    {B : Finset (Fin n)} (hB : B.card = m) (c : Fin s) :
    ∑ p, ent (unifOn m B)
        (fun x => siteClassMass B c (fun σ => fieldLaw k (fun _ _ => 1) σ * f σ ^ 2) x p) ≤
      4 * (360 * H + 72 * (1 + log M) *
          transportCost v (topLevel n m hm1 hmn) (chainKernel v m hm1 hmn) m B) +
        4 * ∑ p, ((m : ℝ) / remainingCount k B p.1 p.2 / M) * variance (unifOn m B)
          (fun x => √(siteClassMass B c
            (fun σ => fieldLaw k (fun _ _ => 1) σ * f σ ^ 2) x p)) := by
  set μ : (Fin n → Fin s) → ℝ := fieldLaw k (fun _ _ => 1) with hμ
  have hμ0 : ∀ σ, 0 ≤ μ σ := fun σ => fieldLaw_one_nonneg σ
  have hμc : ∀ σ, μ σ ≠ 0 → σ ∈ colourings k := fun σ h => mem_colourings_of_fieldLaw_ne h
  have hμs : ∀ σ (x y : Fin n), μ (σ ∘ Equiv.swap x y) = μ σ := fun σ x y =>
    fieldLaw_one_comp (Equiv.swap x y) σ
  have hstep := fun p => ent_siteClassMass_le hμ0 hμc f hM1 hB hm1 c p
  refine (Finset.sum_le_sum fun p _ => hstep p).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hmul : ∀ p, 4 * ((m : ℝ) / remainingCount k B p.1 p.2 / M) * variance (unifOn m B)
      (fun x => √(siteClassMass B c (fun σ => μ σ * f σ ^ 2) x p)) =
      4 * (((m : ℝ) / remainingCount k B p.1 p.2 / M) * variance (unifOn m B)
      (fun x => √(siteClassMass B c (fun σ => μ σ * f σ ^ 2) x p))) := fun p => by ring
  rw [Finset.sum_congr rfl fun p _ => hmul p, ← Finset.mul_sum]
  have hp0 : ∀ x, 0 ≤ unifOn m B x := unifOn_nonneg m B
  set F : Fin n → (Fin n → Fin s) × Fin s → ℝ := fun x p =>
    √(siteClassMass B c (fun σ => μ σ * f σ ^ 2) x p) / √2 with hF
  have hF0 : ∀ x p, 0 ≤ F x p := fun x p => div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hs2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2' : √(2 : ℝ) ≠ 0 := by positivity
  have hFL : ∀ x ∈ B, ∀ y ∈ B, ∑ p, (F x p - F y p) ^ 2 ≤ ‖v x - v y‖ ^ 2 := by
    intro x hx y hy
    have h1 := sum_sqrt_siteClassMass_sub_sq_le hμ0 hμs hx hy c f
    have e : ∑ p, (F x p - F y p) ^ 2 = (∑ p, (√(siteClassMass B c
        (fun σ => μ σ * f σ ^ 2) x p) - √(siteClassMass B c
        (fun σ => μ σ * f σ ^ 2) y p)) ^ 2) / 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [hF]
      rw [← sub_div, div_pow, hs2]
    rw [e]
    refine le_trans ?_ (hv x y)
    unfold swapDefect
    exact div_le_div_of_nonneg_right h1 zero_le_two
  have hT := sum_truncatedEnergy_unifOn_le hn hM1 hMn hH hm1 hmn hB F hF0 hFL
  have hsc : ∀ p, truncatedEnergy M (unifOn m B)
      (fun x => √(siteClassMass B c (fun σ => μ σ * f σ ^ 2) x p)) =
      2 * truncatedEnergy M (unifOn m B) (fun x => F x p) := fun p => by
    have e : (fun x => √(siteClassMass B c (fun σ => μ σ * f σ ^ 2) x p)) =
        fun x => √2 * F x p := by
      funext x
      simp only [hF]
      field_simp
    rw [e, truncatedEnergy_smul hM1 hp0 _ (Real.sqrt_nonneg 2), hs2]
  rw [Finset.sum_congr rfl fun p _ => hsc p, ← Finset.mul_sum]
  linarith

theorem sum_variance_le {k : Fin s → ℕ} {M : ℝ} (hM : 1 ≤ M) (f : (Fin n → Fin s) → ℝ) {m : ℕ}
    (hm1 : 1 ≤ m) {B : Finset (Fin n)} (hB : B.card = m) (c : Fin s) :
    ∑ p, ((m : ℝ) / remainingCount k B p.1 p.2 / M) * variance (unifOn m B)
        (fun x => √(siteClassMass B c (fun σ => fieldLaw k (fun _ _ => 1) σ * f σ ^ 2) x p)) ≤
      ((2 : ℝ) * m ^ 2)⁻¹ * ∑ x, ∑ y, if x ∈ B ∧ y ∈ B then
        ∑ σ, fieldLaw k (fun _ _ => 1) σ * (f σ - f (σ ∘ Equiv.swap x y)) ^ 2 *
          ((m : ℝ) / ((B ∩ (univ.filter fun z => σ z = σ x).erase y).card : ℕ) / M) else 0 := by
  set μ : (Fin n → Fin s) → ℝ := fieldLaw k (fun _ _ => 1) with hμ
  have hμ0 : ∀ σ, 0 ≤ μ σ := fun σ => fieldLaw_one_nonneg σ
  have hμc : ∀ σ, μ σ ≠ 0 → σ ∈ colourings k := fun σ h => mem_colourings_of_fieldLaw_ne h
  have hμs : ∀ σ (x y : Fin n), μ (σ ∘ Equiv.swap x y) = μ σ := fun σ x y =>
    fieldLaw_one_comp (Equiv.swap x y) σ
  have hM0 : 0 < M := by linarith
  simp only [variance_unifOn hB hm1]
  have e1 : ∀ p, ((m : ℝ) / remainingCount k B p.1 p.2 / M) * (((2 : ℝ) * m ^ 2)⁻¹ *
      ∑ x ∈ B, ∑ y ∈ B, (√(siteClassMass B c (fun σ => μ σ * f σ ^ 2) x p) -
        √(siteClassMass B c (fun σ => μ σ * f σ ^ 2) y p)) ^ 2) =
      ((2 : ℝ) * m ^ 2)⁻¹ * ∑ x ∈ B, ∑ y ∈ B, ((m : ℝ) / remainingCount k B p.1 p.2 / M) *
        (√(siteClassMass B c (fun σ => μ σ * f σ ^ 2) x p) -
          √(siteClassMass B c (fun σ => μ σ * f σ ^ 2) y p)) ^ 2 := fun p => by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [Finset.sum_congr rfl fun p _ => e1 p, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have e2 : ∀ G : Fin n → Fin n → ℝ, ∑ x ∈ B, ∑ y ∈ B, G x y =
      ∑ x, ∑ y, if x ∈ B ∧ y ∈ B then G x y else 0 := fun G => by
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun x => x ∈ B)]
    rw [Finset.sum_eq_zero (s := univ.filter fun x => ¬ x ∈ B) fun x hx => Finset.sum_eq_zero
      fun y _ => by rw [ite_eq_right fun h => (mem_filter.1 hx).2 h.1], add_zero,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun y => y ∈ B)]
    rw [Finset.sum_eq_zero (s := univ.filter fun y => ¬ y ∈ B) fun y hy => by
      rw [ite_eq_right fun h => (mem_filter.1 hy).2 h.2], add_zero, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
    exact Finset.sum_congr rfl fun y hy => by rw [ite_eq_left ⟨hx, hy⟩]
  have e3 : ∀ T : (Fin n → Fin s) × Fin s → Fin n → Fin n → ℝ,
      ∑ p, ∑ x ∈ B, ∑ y ∈ B, T p x y = ∑ x ∈ B, ∑ y ∈ B, ∑ p, T p x y := fun T => by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
  rw [e3, e2]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  by_cases hxyB : x ∈ B ∧ y ∈ B
  · simp only [ite_eq_left hxyB]
    have h1 : ∀ p, ((m : ℝ) / remainingCount k B p.1 p.2 / M) *
        (√(siteClassMass B c (fun σ => μ σ * f σ ^ 2) x p) -
          √(siteClassMass B c (fun σ => μ σ * f σ ^ 2) y p)) ^ 2 ≤
        siteClassMass B c (fun σ => μ σ * (f σ - f (σ ∘ Equiv.swap x y)) ^ 2) x p *
          ((m : ℝ) / remainingCount k B p.1 p.2 / M) := fun p => by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (sq_sqrt_siteClassMass_sub_le hμ0 hμs hxyB.1 hxyB.2 c f p)
        (by positivity)
    refine (Finset.sum_le_sum fun p _ => h1 p).trans ?_
    rw [sum_siteClassMass_mul B c _ x (fun p => (m : ℝ) / remainingCount k B p.1 p.2 / M)]
    refine Finset.sum_le_sum fun σ _ => ?_
    by_cases hu : μ σ * (f σ - f (σ ∘ Equiv.swap x y)) ^ 2 = 0
    · rw [hu, zero_mul, zero_mul]
    have hμσ : μ σ ≠ 0 := fun h => hu (by rw [h, zero_mul])
    have hσ := hμc σ hμσ
    have hxy : x ≠ y := fun h => hu (by
      subst h
      rw [Equiv.swap_self, Equiv.coe_refl, Function.comp_id, sub_self]
      ring)
    have hu0 : 0 ≤ μ σ * (f σ - f (σ ∘ Equiv.swap x y)) ^ 2 :=
      mul_nonneg (hμ0 σ) (sq_nonneg _)
    refine mul_le_mul_of_nonneg_left ?_ hu0
    have hr := card_filter_mem_eq_remainingCount hσ B c (σ x)
    have hsub : B ∩ (univ.filter fun z => σ z = σ x).erase y ⊆ B.filter fun z => σ z = σ x := by
      intro z hz
      rw [mem_inter, Finset.mem_erase, mem_filter] at hz
      exact mem_filter.2 ⟨hz.1, hz.2.2.2⟩
    have hle := Finset.card_le_card hsub
    have hpos : 0 < (B ∩ (univ.filter fun z => σ z = σ x).erase y).card :=
      Finset.card_pos.2 ⟨x, mem_inter.2 ⟨hxyB.1, Finset.mem_erase.2 ⟨hxy, by simp⟩⟩⟩
    rw [hr] at hle
    have hle' : ((B ∩ (univ.filter fun z => σ z = σ x).erase y).card : ℝ) ≤
        remainingCount k B (restrictCompl B c σ) (σ x) := by exact_mod_cast hle
    have hpos' : (0 : ℝ) < (B ∩ (univ.filter fun z => σ z = σ x).erase y).card := by
      exact_mod_cast hpos
    exact div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos' hle') hM0.le
  · simp only [ite_eq_right hxyB]
    exact le_rfl

end

end B0167
