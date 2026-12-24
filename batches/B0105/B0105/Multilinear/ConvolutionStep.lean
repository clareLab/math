module

public import B0105.Multilinear.CharacterSum

@[expose] public section

namespace B0105

open B0055
open B0057

open Finset Function Module
open scoped Classical BigOperators ComplexConjugate

noncomputable section

section Phase

variable {K : Type*} [Field K] [Fintype K] {ι V : Type*} [DecidableEq ι] [AddCommGroup V]
  [Module K V] [Fintype V] {κ : Type*} [Fintype κ]

omit [Fintype K] [Fintype V] in
theorem phase_update {I : Finset ι} {β : κ → (ι → V) → K} (hβ : ∀ i, IsMultiaffine K I (β i))
    {c : ι} (hc : c ∈ I) (μ ν : κ → K) (x : ι → V) (y : V) :
    ∑ i, μ i * β i (update x c (x c + y)) - ∑ i, ν i * β i (update x c y) =
      (∑ i, μ i * β i x - ∑ i, ν i * β i (update x c 0)) +
        ∑ i, (μ i - ν i) * columnDifference c (β i) x y := by
  have key : ∀ i, β i (update x c (x c + y)) =
      β i x + β i (update x c y) - β i (update x c 0) := fun i => by
    have h := (hβ i).update_add hc x (x c) y
    rw [update_eq_self] at h
    linear_combination h
  simp only [columnDifference]
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [key i]
  ring

theorem expect_addCharacter_phase {I : Finset ι} {β : κ → (ι → V) → K}
    (hβ : ∀ i, IsMultiaffine K I (β i)) {c : ι} (hc : c ∈ I) (μ ν : κ → K) (x : ι → V) :
    𝔼 y, addCharacter K (∑ i, μ i * β i (update x c (x c + y)) -
        ∑ i, ν i * β i (update x c y)) =
      addCharacter K (∑ i, μ i * β i x - ∑ i, ν i * β i (update x c 0)) *
        (if ∑ i, (μ i - ν i) • columnDifference c (β i) x = 0 then 1 else 0) := by
  simp only [phase_update hβ hc μ ν x, AddChar.map_add_eq_mul]
  rw [← Finset.mul_expect]
  congr 1
  let L : V →ₗ[K] K := ∑ i, (μ i - ν i) • columnForm (β i) c x
  have hL : ∀ y, L y = ∑ i, (μ i - ν i) * columnDifference c (β i) x y := fun y => by
    simp only [L, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [columnForm_apply (hβ i) hc]
    rfl
  have h1 := expect_addCharacter_linearMap L
  simp only [hL] at h1
  rw [h1]
  refine if_congr ⟨fun h => funext fun y => ?_, fun h => LinearMap.ext fun y => ?_⟩ rfl rfl
  · have := LinearMap.congr_fun h y
    rw [hL] at this
    simpa [Finset.sum_apply] using this
  · have := congr_fun h y
    rw [hL]
    simpa [Finset.sum_apply] using this

end Phase

theorem inv_pow_bound {q : ℝ} (hq : 2 ≤ q) (e : ℕ) :
    2 * (q ^ (2 * e + 6))⁻¹ + 4 * (q ^ (e + 3))⁻¹ ≤ (q ^ e)⁻¹ := by
  have hQ : 0 < q ^ e := pow_pos (by linarith) e
  have h3 : 8 * q ^ e ≤ q ^ (e + 3) := by
    rw [pow_add]
    have h8 : (2 : ℝ) ^ 3 ≤ q ^ 3 := pow_le_pow_left₀ (by norm_num) hq 3
    norm_num at h8
    nlinarith
  have h6 : q ^ (e + 3) ≤ q ^ (2 * e + 6) := pow_le_pow_right₀ (by linarith) (by omega)
  have i3 : (q ^ (e + 3))⁻¹ ≤ (8 * q ^ e)⁻¹ := inv_anti₀ (by positivity) h3
  have i6 : (q ^ (2 * e + 6))⁻¹ ≤ (8 * q ^ e)⁻¹ := inv_anti₀ (by positivity) (h3.trans h6)
  have e8 : (8 * q ^ e)⁻¹ = (q ^ e)⁻¹ / 8 := by rw [mul_inv]; ring
  have hpos : 0 < (q ^ e)⁻¹ := inv_pos.2 hQ
  rw [e8] at i3 i6
  linarith

theorem norm_mul_sub_mul_conj_le {fa fb : ℝ} {ga gb : ℂ} (h0b : 0 ≤ fb) (h1b : fb ≤ 1)
    (hga : ‖ga‖ ≤ 1) :
    ‖((fa * fb : ℝ) : ℂ) - ga * conj gb‖ ≤ ‖(fa : ℂ) - ga‖ + ‖(fb : ℂ) - gb‖ := by
  have e : ((fa * fb : ℝ) : ℂ) - ga * conj gb =
      ((fa : ℂ) - ga) * (fb : ℂ) + ga * conj ((fb : ℂ) - gb) := by
    rw [map_sub, Complex.conj_ofReal]
    push_cast
    ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0b]
    exact mul_le_of_le_one_right (norm_nonneg _) h1b
  · rw [norm_mul, Complex.norm_conj]
    exact mul_le_of_le_one_left (norm_nonneg _) hga

theorem exists_convolution_step {m Cin : ℕ} (hIn : InnerApproxWith m Cin) {K V ι : Type}
    [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Fintype V] [Fintype ι] [DecidableEq ι]
    (I : Finset ι) {c : ι} (hc : c ∈ I) (hI : (I.erase c).card = m) {κ : Type} [Fintype κ]
    (β : κ → (ι → V) → K) (hβ : ∀ j, IsMultiaffine K I (β j)) {g : (ι → V) → ℂ}
    (hg : IsCharacterSum β g) {f : (ι → V) → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (E : Set (ι → V)) (e : ℕ)
    (hfg : ∀ x, x ∉ E → ‖(f x : ℂ) - g x‖ ≤ ((Fintype.card K : ℝ) ^ (2 * e + 6))⁻¹)
    (FY : Finset ((ι → V) → K)) (Y : Set (ι → V))
    (hFY : ∀ f ∈ FY, IsMultiaffine K (I.erase c) f) (hYs : IsSaturated FY Y)
    (hYc : #{x | x ∈ Y} * Fintype.card K ^ (e + 2) ≤ Fintype.card (ι → V))
    (hYX : ∀ x, ((Fintype.card K : ℝ) ^ (e + 3))⁻¹ * Fintype.card V ≤
      #{t | update x c t ∈ E} → x ∈ Y) :
    ∃ (κ' : Type) (_ : Fintype κ') (β' : κ' → (ι → V) → K) (g' : (ι → V) → ℂ)
      (G : Finset ((ι → V) → K)) (E' : Set (ι → V)),
      Fintype.card κ' = Fintype.card κ + Fintype.card κ + Fintype.card κ *
        (Fintype.card κ + (e + 2 + Fintype.card κ + 1)) ∧
      G.card ≤ FY.card + (polyBound Cin (Fintype.card κ + (e + 2 + Fintype.card κ + 1)) +
        Fintype.card κ * (Fintype.card κ + (e + 2 + Fintype.card κ + 1))) ∧
      (∀ j, IsMultiaffine K I (β' j)) ∧ IsCharacterSum β' g' ∧
      (∀ f ∈ G, IsMultiaffine K (I.erase c) f) ∧ IsSaturated G E' ∧
      #{x | x ∈ E'} * Fintype.card K ^ e ≤ Fintype.card (ι → V) ∧
      ∀ x, x ∉ E' → ‖(convolution c f x : ℂ) - g' x‖ ≤ ((Fintype.card K : ℝ) ^ e)⁻¹ := by
  obtain ⟨J, _, a, μ, ha1, hgx⟩ := hg
  let B : κ → (ι → V) → V → K := fun i => columnDifference c (β i)
  have hB : ∀ i, IsMultiaffine K (I.erase c) (B i) := fun i =>
    isMultiaffine_columnDifference (hβ i) c
  obtain ⟨u, h, G₁, P, hu, hG₁c, hG₁m, hPs, hPc, hP⟩ :=
    exists_zero_pattern hIn (I.erase c) hI B hB (e + 2)
  let β' : κ ⊕ κ ⊕ (κ × Fin u) → (ι → V) → K :=
    Sum.elim β (Sum.elim (fun i x => β i (update x c 0)) fun p x => h (B p.1 x) p.2)
  let μ' : J × J × (Fin u → K) → κ ⊕ κ ⊕ (κ × Fin u) → K := fun t =>
    Sum.elim (μ t.1) (Sum.elim (fun i => -μ t.2.1 i)
      fun p => t.2.2 p.2 * (μ t.1 p.1 - μ t.2.1 p.1))
  let a' : J × J × (Fin u → K) → ℂ := fun t =>
    a t.1 * conj (a t.2.1) * ((Fintype.card K : ℂ) ^ u)⁻¹
  let g' : (ι → V) → ℂ := fun x => ∑ t, a' t * addCharacter K (∑ i, μ' t i * β' i x)
  have hq2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hqR : (2 : ℝ) ≤ Fintype.card K := by exact_mod_cast hq2
  have hphase : ∀ t x, ∑ i, μ' t i * β' i x =
      (∑ i, μ t.1 i * β i x - ∑ i, μ t.2.1 i * β i (update x c 0)) +
        ∑ w, t.2.2 w * h (∑ i, (μ t.1 i - μ t.2.1 i) • B i x) w := by
    intro t x
    simp only [β', μ', Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type,
      map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
    rw [sum_comm (s := (univ : Finset (Fin u)))]
    simp only [neg_mul, sum_neg_distrib, sub_eq_add_neg, add_assoc]
    congr 2
    refine sum_congr rfl fun i _ => sum_congr rfl fun w _ => ?_
    ring
  have hmain : ∀ x, x ∉ P → 𝔼 y, g (update x c (x c + y)) * conj (g (update x c y)) = g' x := by
    intro x hx
    have hjk : ∀ j k, 𝔼 y, addCharacter K (∑ i, μ j i * β i (update x c (x c + y))) *
        conj (addCharacter K (∑ i, μ k i * β i (update x c y))) =
        𝔼 ν : Fin u → K, addCharacter K (∑ i, μ' (j, k, ν) i * β' i x) := by
      intro j k
      simp only [addCharacter_mul_conj]
      rw [expect_addCharacter_phase hβ hc (μ j) (μ k) x]
      have hz := hP x hx fun i => μ j i - μ k i
      have e1 : (if ∑ i, (μ j i - μ k i) • columnDifference c (β i) x = 0 then (1 : ℂ) else 0) =
          ((if h (∑ i, (μ j i - μ k i) • B i x) = 0 then (1 : ℝ) else 0 : ℝ) : ℂ) := by
        have hz' : (∑ i, (μ j i - μ k i) • columnDifference c (β i) x = 0) ↔
            h (∑ i, (μ j i - μ k i) • B i x) = 0 := hz
        by_cases h0 : h (∑ i, (μ j i - μ k i) • B i x) = 0
        · rw [ite_eq_left (hz'.2 h0), ite_eq_left h0, Complex.ofReal_one]
        · rw [ite_eq_right (fun h' => h0 (hz'.1 h')), ite_eq_right h0, Complex.ofReal_zero]
      rw [e1, indicator_eq_expect_addCharacter_pi, Finset.mul_expect]
      refine expect_congr rfl fun ν _ => ?_
      rw [← AddChar.map_add_eq_mul, hphase (j, k, ν) x]
    have hexp : ∀ y, g (update x c (x c + y)) * conj (g (update x c y)) =
        ∑ j, ∑ k, a j * conj (a k) *
          (addCharacter K (∑ i, μ j i * β i (update x c (x c + y))) *
            conj (addCharacter K (∑ i, μ k i * β i (update x c y)))) := by
      intro y
      rw [hgx, hgx, map_sum, sum_mul_sum]
      refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
      rw [map_mul]
      ring
    simp only [hexp]
    rw [expect_sum_comm]
    simp only [expect_sum_comm, ← Finset.mul_expect, hjk]
    simp only [g', a', Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    rw [expect_eq_sum_div_card, mul_div_assoc', div_eq_mul_inv, mul_sum, sum_mul]
    refine sum_congr rfl fun ν _ => ?_
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    ring
  refine ⟨κ ⊕ κ ⊕ (κ × Fin u), inferInstance, β', g', FY ∪ G₁, Y ∪ P, ?_, ?_, ?_,
    ⟨J × J × (Fin u → K), inferInstance, a', μ', ?_, fun x => rfl⟩, ?_, ?_, ?_, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hu]
    ring
  · rw [← hu]
    exact (card_union_le _ _).trans (Nat.add_le_add_left hG₁c _)
  · intro j
    rcases j with i | i | p
    · exact hβ i
    · exact (hβ i).update_zero c
    · exact ((hB p.1).linearMap_comp ((LinearMap.proj p.2).comp h)).mono (erase_subset c I)
  · have hn : ∀ t, ‖a' t‖ = ‖a t.1‖ * ‖a t.2.1‖ * ((Fintype.card K : ℝ) ^ u)⁻¹ := fun t => by
      simp only [a', norm_mul, Complex.norm_conj, norm_inv, norm_pow, Complex.norm_natCast]
    simp only [hn, Fintype.sum_prod_type, sum_const, card_univ, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    have hq0 : ((Fintype.card K : ℝ) ^ u) ≠ 0 := pow_ne_zero _ (by positivity)
    have e2 : ∀ j k, ((Fintype.card K : ℝ) ^ u) *
        (‖a j‖ * ‖a k‖ * ((Fintype.card K : ℝ) ^ u)⁻¹) = ‖a j‖ * ‖a k‖ := fun j k => by
      field_simp
    simp only [e2, ← mul_sum, ← sum_mul]
    have h0 : 0 ≤ ∑ j, ‖a j‖ := sum_nonneg fun j _ => norm_nonneg _
    nlinarith
  · intro f hf
    rcases mem_union.1 hf with hf | hf
    · exact hFY f hf
    · exact hG₁m f hf
  · intro x x' hxx' hx
    rcases hx with hx | hx
    · exact Or.inl (hYs x x' (fun f hf => hxx' f (mem_union_left _ hf)) hx)
    · exact Or.inr (hPs x x' (fun f hf => hxx' f (mem_union_right _ hf)) hx)
  · have key : ∀ N : ℕ, N ≤ #{x | x ∈ Y} + #{x | x ∈ P} →
        N * Fintype.card K ^ e ≤ Fintype.card (ι → V) := by
      intro N hle
      have hP2 : #{x | x ∈ P} * Fintype.card K ^ e * Fintype.card K ^ 2 ≤
          Fintype.card (ι → V) := by rw [mul_assoc, ← pow_add]; exact hPc
      have hY2 : #{x | x ∈ Y} * Fintype.card K ^ e * Fintype.card K ^ 2 ≤
          Fintype.card (ι → V) := by rw [mul_assoc, ← pow_add]; exact hYc
      have h4 : 2 ≤ Fintype.card K ^ 2 := le_trans hq2 (Nat.le_self_pow two_ne_zero _)
      have a1 := Nat.mul_le_mul_left (#{x | x ∈ P} * Fintype.card K ^ e) h4
      have a2 := Nat.mul_le_mul_left (#{x | x ∈ Y} * Fintype.card K ^ e) h4
      have a3 := Nat.mul_le_mul_right (Fintype.card K ^ e) hle
      rw [add_mul] at a3
      omega
    refine key _ ((card_le_card fun x hx => ?_).trans (card_union_le _ _))
    simp only [mem_filter, mem_univ, true_and, mem_union, Set.mem_union] at hx ⊢
    exact hx
  · intro x hx
    have hxY : x ∉ Y := fun h' => hx (Or.inl h')
    have hxP : x ∉ P := fun h' => hx (Or.inr h')
    have hcount : (#{t | update x c t ∈ E} : ℝ) <
        ((Fintype.card K : ℝ) ^ (e + 3))⁻¹ * Fintype.card V :=
      lt_of_not_ge fun h' => hxY (hYX x h')
    set ε := ((Fintype.card K : ℝ) ^ (2 * e + 6))⁻¹ with hε
    have hε0 : 0 ≤ ε := by positivity
    have hgn : ∀ z, ‖g z‖ ≤ 1 :=
      IsCharacterSum.norm_le_one ⟨J, inferInstance, a, μ, ha1, hgx⟩
    let d : V → ℝ := fun t => if update x c t ∈ E then 1 else 0
    have hd : ∀ t, ‖(f (update x c t) : ℂ) - g (update x c t)‖ ≤ ε + 2 * d t := by
      intro t
      by_cases ht : update x c t ∈ E
      · simp only [d, ite_eq_left ht, mul_one]
        refine (norm_sub_le _ _).trans ?_
        rw [Complex.norm_real, Real.norm_of_nonneg (hf0 _)]
        have := hf1 (update x c t)
        have := hgn (update x c t)
        linarith
      · simp only [d, ite_eq_right ht, mul_zero, add_zero]
        exact hfg _ ht
    have hconv : (convolution c f x : ℂ) =
        𝔼 y, (((f (update x c (x c + y)) * f (update x c y) : ℝ)) : ℂ) := by
      unfold convolution
      rw [Complex.ofReal_expect]
    have hd1 : 𝔼 t, d t ≤ ((Fintype.card K : ℝ) ^ (e + 3))⁻¹ := by
      have hV : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
      rw [expect_eq_sum_div_card, card_univ, div_le_iff₀ hV]
      have hs : ∑ t, d t = (#{t | update x c t ∈ E} : ℝ) := by
        simp only [d]
        rw [sum_boole]
      rw [hs]
      exact hcount.le
    have hshift : 𝔼 y, d (x c + y) = 𝔼 t, d t := expect_add_left (x c) d
    calc ‖(convolution c f x : ℂ) - g' x‖ =
          ‖𝔼 y, ((((f (update x c (x c + y)) * f (update x c y) : ℝ)) : ℂ) -
            g (update x c (x c + y)) * conj (g (update x c y)))‖ := by
          rw [hconv, ← hmain x hxP, expect_sub_distrib]
      _ ≤ 𝔼 y, ‖(((f (update x c (x c + y)) * f (update x c y) : ℝ)) : ℂ) -
            g (update x c (x c + y)) * conj (g (update x c y))‖ :=
            RCLike.norm_expect_le (K := ℝ)
      _ ≤ 𝔼 y, ((ε + 2 * d (x c + y)) + (ε + 2 * d y)) :=
          expect_le_expect fun y _ => (norm_mul_sub_mul_conj_le (hf0 _) (hf1 _) (hgn _)).trans
            (add_le_add (hd (x c + y)) (hd y))
      _ = 2 * ε + 2 * 𝔼 y, d (x c + y) + 2 * 𝔼 y, d y := by
          rw [expect_add_distrib, expect_add_distrib, expect_add_distrib, Fintype.expect_const,
            ← Finset.mul_expect, ← Finset.mul_expect]
          ring
      _ ≤ 2 * ε + 4 * ((Fintype.card K : ℝ) ^ (e + 3))⁻¹ := by
          rw [hshift]
          linarith
      _ ≤ ((Fintype.card K : ℝ) ^ e)⁻¹ := inv_pow_bound hqR e

end

end B0105
