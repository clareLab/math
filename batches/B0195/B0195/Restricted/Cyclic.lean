module

public import B0195.Criterion.FiniteWitness

@[expose] public section

namespace B0195

open Finset B0135 MeasureTheory Filter MulAction
open scoped Pointwise

section Equivariance

variable {Γ V L : Type*} [Group Γ] [MulAction Γ V] [MulAction Γ L] [Finite V]

omit [Finite V] in
theorem ncard_preimage_smul (g : Γ) (P : V → Prop) :
    {v : V | P (g • v)}.ncard = {v | P v}.ncard := by
  have e : {v : V | P (g • v)} = g⁻¹ • {v | P v} := by
    ext v
    simp only [Set.mem_smul_set_iff_inv_smul_mem, inv_inv, Set.mem_ofPred_eq]
  rw [e, Set.ncard_smul_set]

theorem ncard_ne_smul_mul_le (φ : V → L) (g h : Γ) :
    {v | φ ((g * h) • v) ≠ (g * h) • φ v}.ncard ≤
      {v | φ (g • v) ≠ g • φ v}.ncard + {v | φ (h • v) ≠ h • φ v}.ncard := by
  have hsub : {v | φ ((g * h) • v) ≠ (g * h) • φ v} ⊆
      {v | φ (g • h • v) ≠ g • φ (h • v)} ∪ {v | φ (h • v) ≠ h • φ v} := by
    intro v hv
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hv ⊢
    by_contra hcon
    push Not at hcon
    rw [mul_smul, mul_smul, hcon.1, hcon.2] at hv
    exact hv rfl
  have e : {v | φ (g • h • v) ≠ g • φ (h • v)}.ncard = {v | φ (g • v) ≠ g • φ v}.ncard :=
    ncard_preimage_smul h fun u => φ (g • u) ≠ g • φ u
  calc _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ _ := Set.ncard_union_le _ _
    _ = _ := by rw [e]

omit [Finite V] in
theorem ncard_ne_smul_inv (φ : V → L) (g : Γ) :
    {v | φ (g⁻¹ • v) ≠ g⁻¹ • φ v}.ncard = {v | φ (g • v) ≠ g • φ v}.ncard := by
  calc {v | φ (g⁻¹ • v) ≠ g⁻¹ • φ v}.ncard
      = {v | φ (g⁻¹ • g • v) ≠ g⁻¹ • φ (g • v)}.ncard :=
        (ncard_preimage_smul g fun v => φ (g⁻¹ • v) ≠ g⁻¹ • φ v).symm
    _ = {v | φ (g • v) ≠ g • φ v}.ncard := by
        congr 1
        ext v
        simp only [Set.mem_ofPred_eq, inv_smul_smul]
        constructor
        · intro h h'
          exact h (by rw [h', inv_smul_smul])
        · intro h h'
          exact h (by rw [h', smul_inv_smul])

theorem ncard_ne_smul_zpow_le (φ : V → L) (γ : Γ) (e : ℤ) :
    ({v | φ ((γ ^ e) • v) ≠ (γ ^ e) • φ v}.ncard : ℝ) ≤
      |(e : ℝ)| * {v | φ (γ • v) ≠ γ • φ v}.ncard := by
  have hnat : ∀ k : ℕ, ({v | φ ((γ ^ k) • v) ≠ (γ ^ k) • φ v}.ncard : ℝ) ≤
      k * {v | φ (γ • v) ≠ γ • φ v}.ncard := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      have h := ncard_ne_smul_mul_le φ (γ ^ k) γ
      have h' : ({v | φ ((γ ^ k * γ) • v) ≠ (γ ^ k * γ) • φ v}.ncard : ℝ) ≤
          {v | φ ((γ ^ k) • v) ≠ (γ ^ k) • φ v}.ncard + {v | φ (γ • v) ≠ γ • φ v}.ncard := by
        exact_mod_cast h
      push_cast
      linarith
  rcases Int.eq_nat_or_neg e with ⟨k, rfl | rfl⟩
  · simpa using hnat k
  · rw [zpow_neg, ncard_ne_smul_inv]
    simpa using hnat k

end Equivariance

theorem abs_div_sub_eq {a b N : ℝ} (hN : 0 < N) : |a / N - b| = |a - N * b| / N := by
  have h : a / N - b = (a - N * b) / N := by
    rw [sub_div, mul_div_cancel_left₀ _ hN.ne']
  rw [h, abs_div, abs_of_pos hN]

theorem partitionHom_nonempty_of_approx {Γ L V : Type*} [Group Γ] [MulAction Γ L] [Fintype L]
    [MeasurableSpace L] [MeasurableSingletonClass L] [MulAction Γ V] [Finite V] [Nonempty V]
    (ν : Measure L) [IsProbabilityMeasure ν] (α : FinitePartition L) (F : Finset Γ) {δ : ℝ}
    (φ : V → L)
    (hdef : ∀ s ∈ F, (Fintype.card α.ι : ℝ) * {v | φ (s⁻¹ • v) ≠ s⁻¹ • φ v}.ncard <
      δ * Nat.card V)
    (hdist : ∑ ℓ : L, |({v | φ v = ℓ}.ncard : ℝ) / Nat.card V - (ν {ℓ}).toReal| < δ) :
    (partitionHom ν α F δ V).Nonempty := by
  classical
  cases nonempty_fintype V
  set code := partCode α.cell (insert 1 F) with hcode
  set g : L → Set.range code := fun ℓ => ⟨code ℓ, ℓ, rfl⟩ with hg
  refine ⟨fun v => g (φ v), ?_, ?_⟩
  · intro s hs
    refine lt_of_le_of_lt ?_ (hdef s hs)
    calc ∑ a : α.ι, ({w : V | ((g (φ (s⁻¹ • w))).1 ⟨1, mem_insert_self 1 F⟩ = a) ≠
          ((g (φ w)).1 ⟨s, mem_insert_of_mem hs⟩ = a)}.ncard : ℝ)
        ≤ ∑ _a : α.ι, ({v | φ (s⁻¹ • v) ≠ s⁻¹ • φ v}.ncard : ℝ) := by
          refine sum_le_sum fun a _ => ?_
          have hsub : {w : V | ((g (φ (s⁻¹ • w))).1 ⟨1, mem_insert_self 1 F⟩ = a) ≠
              ((g (φ w)).1 ⟨s, mem_insert_of_mem hs⟩ = a)} ⊆
              {v | φ (s⁻¹ • v) ≠ s⁻¹ • φ v} := by
            intro w hw
            simp only [Set.mem_ofPred_eq] at hw ⊢
            intro heq
            apply hw
            show (α.cell ((1 : Γ)⁻¹ • φ (s⁻¹ • w)) = a) = (α.cell (s⁻¹ • φ w) = a)
            rw [inv_one, one_smul, heq]
          exact_mod_cast Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  · refine lt_of_le_of_lt ?_ hdist
    have key : ∀ c : Set.range code, ({v | g (φ v) = c}.ncard : ℝ) / Nat.card V -
        (ν (code ⁻¹' {c.1})).toReal = ∑ ℓ ∈ univ.filter (fun ℓ => g ℓ = c),
          (({v | φ v = ℓ}.ncard : ℝ) / Nat.card V - (ν {ℓ}).toReal) := by
      intro c
      have h1 : ({v | g (φ v) = c}.ncard : ℝ) =
          ∑ ℓ ∈ univ.filter (fun ℓ => g ℓ = c), ({v | φ v = ℓ}.ncard : ℝ) := by
        rw [ncard_setOf_eq_card_filter, card_eq_sum_card_fiberwise (f := φ)
          (t := univ.filter fun ℓ => g ℓ = c) (fun v hv => by simpa using hv)]
        push_cast
        refine sum_congr rfl fun ℓ hℓ => ?_
        rw [ncard_setOf_eq_card_filter, filter_filter]
        norm_cast
        congr 1
        refine filter_congr fun v _ => ?_
        simp only [mem_filter, mem_univ, true_and] at hℓ
        exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact hℓ, h⟩⟩
      have h2 : code ⁻¹' {c.1} = ↑(univ.filter fun ℓ => g ℓ = c) := by
        ext ℓ
        simp [hg, Subtype.ext_iff]
      rw [h2, ← sum_measure_singleton, ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _), h1,
        sum_div, ← sum_sub_distrib]
    rw [finsum_eq_sum_of_fintype]
    calc _ = ∑ c : Set.range code, |∑ ℓ ∈ univ.filter (fun ℓ => g ℓ = c),
          (({v | φ v = ℓ}.ncard : ℝ) / Nat.card V - (ν {ℓ}).toReal)| :=
          sum_congr rfl fun c _ => by rw [← key c]
      _ ≤ ∑ c : Set.range code, ∑ ℓ ∈ univ.filter (fun ℓ => g ℓ = c),
          |({v | φ v = ℓ}.ncard : ℝ) / Nat.card V - (ν {ℓ}).toReal| :=
          sum_le_sum fun c _ => abs_sum_le_sum_abs _ _
      _ = _ := sum_fiberwise _ _ _

theorem partitionEntropy_nonneg_of_approx {Γ L : Type} [Group Γ] (V : ℕ → Type)
    [∀ j, MulAction Γ (V j)] [∀ j, Finite (V j)] [∀ j, Nonempty (V j)] [Fintype L]
    [MeasurableSpace L] [MeasurableSingletonClass L] [MulAction Γ L] (ν : Measure L)
    [IsProbabilityMeasure ν]
    (happrox : ∀ (E : Finset Γ) (ε : ℝ), 0 < ε → ∀ᶠ j in atTop, ∃ φ : V j → L,
      (∀ g ∈ E, ({v | φ (g • v) ≠ g • φ v}.ncard : ℝ) ≤ ε * Nat.card (V j)) ∧
      ∑ ℓ : L, |({v | φ v = ℓ}.ncard : ℝ) / Nat.card (V j) - (ν {ℓ}).toReal| ≤ ε) :
    0 ≤ partitionEntropy (Γ := Γ) V ν := by
  classical
  let ξ : FinitePartition L := ⟨Unit, fun _ => (), fun _ => MeasurableSet.of_discrete⟩
  refine le_trans ?_ (le_iSup _ ξ)
  refine le_iInf fun α => le_iInf fun f => le_iInf fun _ => ?_
  refine le_iInf fun F => le_iInf fun δ => le_iInf fun hδ => ?_
  refine le_limsup_of_frequently_le (Eventually.frequently ?_) (by isBoundedDefault)
  set K : ℝ := (Fintype.card α.ι : ℝ) with hK
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  filter_upwards [happrox (F.image fun s => s⁻¹) (δ / (2 * (K + 1))) (by positivity)] with j hj
  obtain ⟨φ, hφdef, hφdist⟩ := hj
  have hN : (0 : ℝ) < Nat.card (V j) := Nat.cast_pos.2 Nat.card_pos
  have hsmall : K * (δ / (2 * (K + 1))) < δ := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  have hθ : (partitionHom ν α F δ (V j)).Nonempty := by
    refine partitionHom_nonempty_of_approx ν α F φ (fun s hs => ?_) (lt_of_le_of_lt hφdist ?_)
    · have h1 := hφdef s⁻¹ (mem_image_of_mem _ hs)
      calc K * ({v | φ (s⁻¹ • v) ≠ s⁻¹ • φ v}.ncard : ℝ)
          ≤ K * (δ / (2 * (K + 1)) * Nat.card (V j)) := mul_le_mul_of_nonneg_left h1 hK0
        _ < δ * Nat.card (V j) := by nlinarith [mul_lt_mul_of_pos_right hsmall hN]
    · rw [div_lt_iff₀ (by positivity)]
      nlinarith
  obtain ⟨θ, hθ⟩ := hθ
  refine EReal.div_nonneg ?_ (natCast_nonneg_ereal _)
  unfold logCard
  split_ifs with h0
  · rw [Set.ncard_eq_zero] at h0
    exact absurd h0 (Set.Nonempty.ne_empty ⟨_, θ, hθ, rfl⟩)
  · rw [EReal.coe_nonneg]
    exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0)

theorem card_filter_ne_succ_le {f : ℕ → ℕ} (hf : Monotone f) (N : ℕ) :
    ((range N).filter fun t => f (t + 1) ≠ f t).card ≤ f N - f 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [range_add_one, filter_insert]
    have h1 := hf (Nat.le_succ N)
    have h2 := hf (Nat.zero_le N)
    split_ifs with h
    · have h3 : f N < f (N + 1) := lt_of_le_of_ne h1 (Ne.symm h)
      have := card_insert_le N ((range N).filter fun t => f (t + 1) ≠ f t)
      omega
    · omega

theorem sum_Ico_period {F : ℕ → ℝ} {p : ℕ} (hF : ∀ t, F (t + p) = F t) (a : ℕ) :
    ∑ t ∈ Ico a (a + p), F t = ∑ t ∈ range p, F t := by
  induction a with
  | zero => rw [zero_add, range_eq_Ico]
  | succ a ih =>
    have h1 := sum_eq_sum_Ico_succ_bot (show a < a + p + 1 by omega) F
    have h2 := sum_Ico_succ_top (show a ≤ a + p by omega) F
    rw [show a + 1 + p = a + p + 1 by omega]
    linarith [hF a]

theorem sum_Ico_period_mul {F : ℕ → ℝ} {p : ℕ} (hF : ∀ t, F (t + p) = F t) (a k : ℕ) :
    ∑ t ∈ Ico a (a + p * k), F t = k * ∑ t ∈ range p, F t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← sum_Ico_consecutive _ (Nat.le_add_right a (p * k))
      (Nat.add_le_add_left (Nat.mul_le_mul_left p (Nat.le_succ k)) a), ih,
      show a + p * (k + 1) = a + p * k + p by ring, sum_Ico_period hF]
    push_cast
    ring

theorem sum_range_eq_sum_blocks (S : ℕ → ℕ) (hS : Monotone S) (hS0 : S 0 = 0) (f : ℕ → ℝ)
    (m : ℕ) : ∑ t ∈ range (S m), f t = ∑ i ∈ range m, ∑ t ∈ Ico (S i) (S (i + 1)), f t := by
  induction m with
  | zero => simp [hS0]
  | succ m ih =>
    rw [sum_range_succ, ← ih, sum_range_add_sum_Ico _ (hS (Nat.le_succ m))]

def blockIndex (S : ℕ → ℕ) (m t : ℕ) : ℕ := ((range m).filter fun i => S (i + 1) ≤ t).card

theorem blockIndex_mono (S : ℕ → ℕ) (m : ℕ) : Monotone (blockIndex S m) := by
  intro t t' h
  refine card_le_card fun i hi => ?_
  simp only [mem_filter] at hi ⊢
  exact ⟨hi.1, hi.2.trans h⟩

theorem blockIndex_le (S : ℕ → ℕ) (m t : ℕ) : blockIndex S m t ≤ m :=
  (card_filter_le _ _).trans (card_range m).le

theorem blockIndex_eq {S : ℕ → ℕ} (hS : Monotone S) {m i t : ℕ} (hi : i < m) (ht1 : S i ≤ t)
    (ht2 : t < S (i + 1)) : blockIndex S m t = i := by
  have e : (range m).filter (fun i' => S (i' + 1) ≤ t) = range i := by
    ext i'
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨-, h⟩
      by_contra hne
      push Not at hne
      have := hS (Nat.add_le_add_right hne 1)
      omega
    · intro h
      exact ⟨h.trans hi, (hS (Nat.succ_le_of_lt h)).trans ht1⟩
  rw [blockIndex, e, card_range]

theorem exists_sequence_approx {Γ L : Type*} [Group Γ] [MulAction Γ L] [Fintype L] [DecidableEq L]
    [MeasurableSpace L] [MeasurableSingletonClass L] (γ : Γ) (ν : Measure L)
    [IsProbabilityMeasure ν] (hν : ∀ h : Γ, ν.map (h • ·) = ν) :
    ∃ C : ℝ, ∀ n : ℕ, ∃ ψ : ℕ → L,
      (((range n).filter fun t => ψ (t + 1) ≠ γ • ψ t).card : ℝ) ≤ C ∧
      ∑ ℓ : L, |(((range n).filter fun t => ψ t = ℓ).card : ℝ) - n * (ν {ℓ}).toReal| ≤ C := by
  classical
  obtain ⟨p, hp, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1
    (isOfFinOrder_of_finite (MulAction.toPermHom Γ L γ))
  have hper : ∀ ℓ : L, γ ^ p • ℓ = ℓ := fun ℓ => by
    have h1 : MulAction.toPermHom Γ L (γ ^ p) = 1 := by rw [map_pow, hpow]
    simpa using congrArg (fun σ : Equiv.Perm L => σ ℓ) h1
  have hinv : ∀ (g : Γ) (ℓ : L), ν {g⁻¹ • ℓ} = ν {ℓ} := by
    intro g ℓ
    have h := congrArg (fun μ : Measure L => μ {ℓ}) (hν g)
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton ℓ)] at h
    rw [← h]
    congr 1
    ext x
    simp [eq_inv_smul_iff]
  obtain ⟨y₀⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure ν
  set m := Fintype.card L with hm
  obtain ⟨lab, hlab⟩ : ∃ lab : ℕ → L, ∀ F : L → ℝ, ∑ i ∈ range m, F (lab i) = ∑ ℓ, F ℓ := by
    refine ⟨fun i => if h : i < m then (Fintype.equivFin L).symm ⟨i, h⟩ else y₀, fun F => ?_⟩
    rw [sum_range, ← Equiv.sum_comp (Fintype.equivFin L).symm F]
    refine sum_congr rfl fun i _ => ?_
    simp only [i.2, ↓reduceDIte, Fin.eta]
  have hp' : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hνsum : ∑ ℓ : L, (ν {ℓ}).toReal = 1 := by
    rw [← ENNReal.toReal_sum fun _ _ => measure_ne_top _ _, sum_measure_singleton, coe_univ,
      measure_univ, ENNReal.toReal_one]
  have hc : ∀ (s : ℕ) (ℓ : L), ∑ ℓ' : L, (ν {ℓ'}).toReal *
      (if γ ^ s • ℓ' = ℓ then (1 : ℝ) else 0) = (ν {ℓ}).toReal := by
    intro s ℓ
    simp only [mul_ite, mul_one, mul_zero, smul_eq_iff_eq_inv_smul, sum_ite_eq', mem_univ,
      ↓reduceIte, hinv]
  have hcsum : ∀ i, ∑ ℓ : L, ∑ s ∈ range p, (if γ ^ s • lab i = ℓ then (1 : ℝ) else 0) = p := by
    intro i
    rw [sum_comm]
    simp only [sum_ite_eq, mem_univ, ↓reduceIte, sum_const, card_range, nsmul_eq_mul, mul_one]
  refine ⟨m + 2 * m * p, fun n => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ → ℕ, ∀ i, k i = ⌊(n : ℝ) * (ν {lab i}).toReal / p⌋₊ :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℕ, ∀ i, S i = ∑ i' ∈ range i, p * k i' := ⟨_, fun _ => rfl⟩
  have hSmono : Monotone S := fun a b hab => by
    rw [hS, hS]
    exact sum_le_sum_of_subset (range_subset_range.2 hab)
  have hS0 : S 0 = 0 := by rw [hS, range_zero, sum_empty]
  have hSsucc : ∀ i, S (i + 1) = S i + p * k i := fun i => by rw [hS, hS, sum_range_succ]
  have hk1 : ∀ i, (k i : ℝ) ≤ n * (ν {lab i}).toReal / p := fun i => by
    rw [hk]
    exact Nat.floor_le (by positivity)
  have hk2 : ∀ i, (n : ℝ) * (ν {lab i}).toReal / p < k i + 1 := fun i => by
    rw [hk]
    exact Nat.lt_floor_add_one _
  have hSreal : (S m : ℝ) = ∑ i ∈ range m, (p : ℝ) * k i := by
    rw [hS, Nat.cast_sum]
    simp_rw [Nat.cast_mul]
  have hSn : S m ≤ n := by
    have h : (S m : ℝ) ≤ n := by
      rw [hSreal]
      calc ∑ i ∈ range m, (p : ℝ) * k i ≤ ∑ i ∈ range m, (n : ℝ) * (ν {lab i}).toReal :=
            sum_le_sum fun i _ => by
              have := hk1 i
              rw [le_div_iff₀ hp'] at this
              linarith
        _ = n := by rw [← mul_sum, hlab fun ℓ => (ν {ℓ}).toReal, hνsum, mul_one]
    exact_mod_cast h
  have hSlow : (n : ℝ) - m * p ≤ S m := by
    rw [hSreal]
    have h : ∑ i ∈ range m, ((n : ℝ) * (ν {lab i}).toReal - p) ≤
        ∑ i ∈ range m, (p : ℝ) * k i :=
      sum_le_sum fun i _ => by
        have := hk2 i
        rw [div_lt_iff₀ hp'] at this
        linarith
    rw [sum_sub_distrib, ← mul_sum, hlab fun ℓ => (ν {ℓ}).toReal, hνsum, sum_const, card_range,
      nsmul_eq_mul] at h
    linarith
  refine ⟨fun t => γ ^ t • lab (blockIndex S m t), ?_, ?_⟩
  · dsimp only
    have hsub : (range n).filter (fun t => γ ^ (t + 1) • lab (blockIndex S m (t + 1)) ≠
        γ • (γ ^ t • lab (blockIndex S m t))) ⊆
        (range n).filter (fun t => blockIndex S m (t + 1) ≠ blockIndex S m t) := by
      intro t ht
      simp only [mem_filter] at ht ⊢
      refine ⟨ht.1, fun hb => ht.2 ?_⟩
      rw [hb, pow_succ', mul_smul]
    have h1 : (((range n).filter (fun t => γ ^ (t + 1) • lab (blockIndex S m (t + 1)) ≠
        γ • (γ ^ t • lab (blockIndex S m t)))).card : ℝ) ≤ m := by
      exact_mod_cast ((card_le_card hsub).trans
        (card_filter_ne_succ_le (blockIndex_mono S m) n)).trans
        ((Nat.sub_le _ _).trans (blockIndex_le S m n))
    have h2 : (0 : ℝ) ≤ 2 * m * p := by positivity
    linarith
  · dsimp only
    have hblock : ∀ ℓ : L,
        (((range n).filter fun t => γ ^ t • lab (blockIndex S m t) = ℓ).card : ℝ) =
        ∑ i ∈ range m, (k i : ℝ) * ∑ s ∈ range p, (if γ ^ s • lab i = ℓ then (1 : ℝ) else 0) +
        ∑ t ∈ Ico (S m) n, (if γ ^ t • lab (blockIndex S m t) = ℓ then (1 : ℝ) else 0) := by
      intro ℓ
      rw [natCast_card_filter, ← sum_range_add_sum_Ico _ hSn,
        sum_range_eq_sum_blocks S hSmono hS0]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      rw [hSsucc, ← sum_Ico_period_mul (F := fun t => if γ ^ t • lab i = ℓ then (1 : ℝ) else 0)
        (p := p) (fun t => by simp only [pow_add, mul_smul, hper]) (S i) (k i)]
      refine sum_congr rfl fun t ht => ?_
      rw [mem_Ico, ← hSsucc] at ht
      rw [blockIndex_eq hSmono hi ht.1 ht.2]
    have htarget : ∀ ℓ : L, ∑ i ∈ range m, ((n : ℝ) * (ν {lab i}).toReal / p) *
        ∑ s ∈ range p, (if γ ^ s • lab i = ℓ then (1 : ℝ) else 0) = n * (ν {ℓ}).toReal := by
      intro ℓ
      have e1 : ∀ i ∈ range m, ((n : ℝ) * (ν {lab i}).toReal / p) *
          ∑ s ∈ range p, (if γ ^ s • lab i = ℓ then (1 : ℝ) else 0) =
          (n / p) * ((ν {lab i}).toReal *
            ∑ s ∈ range p, (if γ ^ s • lab i = ℓ then (1 : ℝ) else 0)) := fun i _ => by ring
      have e2 : ∑ ℓ' : L, (ν {ℓ'}).toReal *
          ∑ s ∈ range p, (if γ ^ s • ℓ' = ℓ then (1 : ℝ) else 0) = p * (ν {ℓ}).toReal := by
        simp_rw [mul_sum]
        rw [sum_comm, sum_congr rfl fun s _ => hc s ℓ, sum_const, card_range, nsmul_eq_mul]
      rw [sum_congr rfl e1, ← mul_sum,
        hlab fun ℓ' => (ν {ℓ'}).toReal * ∑ s ∈ range p, (if γ ^ s • ℓ' = ℓ then (1 : ℝ) else 0),
        e2, ← mul_assoc, div_mul_cancel₀ _ hp'.ne']
    have hfloor : ∀ i, |(k i : ℝ) - n * (ν {lab i}).toReal / p| ≤ 1 := fun i => by
      rw [abs_le]
      constructor <;> linarith [hk1 i, hk2 i]
    have hc0 : ∀ i (ℓ : L), 0 ≤ ∑ s ∈ range p, (if γ ^ s • lab i = ℓ then (1 : ℝ) else 0) :=
      fun i ℓ => sum_nonneg fun s _ => by split_ifs <;> norm_num
    have hR0 : ∀ ℓ : L,
        0 ≤ ∑ t ∈ Ico (S m) n, (if γ ^ t • lab (blockIndex S m t) = ℓ then (1 : ℝ) else 0) :=
      fun ℓ => sum_nonneg fun t _ => by split_ifs <;> norm_num
    have hpoint : ∀ ℓ : L,
        |(((range n).filter fun t => γ ^ t • lab (blockIndex S m t) = ℓ).card : ℝ) -
          n * (ν {ℓ}).toReal| ≤
        ∑ i ∈ range m, ∑ s ∈ range p, (if γ ^ s • lab i = ℓ then (1 : ℝ) else 0) +
        ∑ t ∈ Ico (S m) n, (if γ ^ t • lab (blockIndex S m t) = ℓ then (1 : ℝ) else 0) := by
      intro ℓ
      rw [hblock ℓ, ← htarget ℓ, add_sub_right_comm, ← sum_sub_distrib]
      refine (abs_add_le _ _).trans (add_le_add ?_ (abs_of_nonneg (hR0 ℓ)).le)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      rw [← sub_mul, abs_mul, abs_of_nonneg (hc0 i ℓ)]
      exact mul_le_of_le_one_left (hc0 i ℓ) (hfloor i)
    have hsum1 : ∑ ℓ : L, ∑ i ∈ range m,
        ∑ s ∈ range p, (if γ ^ s • lab i = ℓ then (1 : ℝ) else 0) = m * p := by
      rw [sum_comm, sum_congr rfl fun i _ => hcsum i, sum_const, card_range, nsmul_eq_mul]
    have hsum2 : ∑ ℓ : L, ∑ t ∈ Ico (S m) n,
        (if γ ^ t • lab (blockIndex S m t) = ℓ then (1 : ℝ) else 0) = n - S m := by
      rw [sum_comm]
      simp only [sum_ite_eq, mem_univ, ↓reduceIte, sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
      rw [Nat.cast_sub hSn]
    calc _ ≤ ∑ ℓ : L, (∑ i ∈ range m,
          ∑ s ∈ range p, (if γ ^ s • lab i = ℓ then (1 : ℝ) else 0) +
          ∑ t ∈ Ico (S m) n, (if γ ^ t • lab (blockIndex S m t) = ℓ then (1 : ℝ) else 0)) :=
          sum_le_sum fun ℓ _ => hpoint ℓ
      _ = m * p + (n - S m) := by rw [sum_add_distrib, hsum1, hsum2]
      _ ≤ m + 2 * m * p := by
          have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
          nlinarith

theorem card_filter_fin_eq (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((univ : Finset (Fin n)).filter fun t : Fin n => P (t : ℕ)).card =
      ((range n).filter P).card := by
  refine card_bij (fun t _ => (t : ℕ)) (fun t ht => ?_) (fun a _ b _ h => Fin.ext h)
    (fun b hb => ?_)
  · simp only [mem_filter, mem_univ, true_and, mem_range] at ht ⊢
    exact ⟨t.2, ht⟩
  · simp only [mem_filter, mem_range] at hb
    exact ⟨⟨b, hb.1⟩, by simpa using hb.2, rfl⟩

theorem exists_map_of_cycle {Γ V L : Type*} [Group Γ] [MulAction Γ V] [MulAction Γ L] [Finite V]
    [DecidableEq L]
    (γ : Γ) (n : ℕ) (v₀ : V) (hcard : Nat.card V = n)
    (hinj : ∀ t t' : ℕ, t < n → t' < n → γ ^ t • v₀ = γ ^ t' • v₀ → t = t') (ψ : ℕ → L) :
    ∃ φ : V → L,
      ({v | φ (γ • v) ≠ γ • φ v}.ncard : ℝ) ≤
        (((range n).filter fun t => ψ (t + 1) ≠ γ • ψ t).card : ℝ) + 1 ∧
      ∀ ℓ, {v | φ v = ℓ}.ncard = ((range n).filter fun t => ψ t = ℓ).card := by
  classical
  set f : Fin n → V := fun t => γ ^ (t : ℕ) • v₀ with hf
  have hfb : Function.Bijective f := by
    refine Function.Injective.bijective_of_nat_card_le
      (fun t t' h => Fin.ext (hinj _ _ t.2 t'.2 h)) ?_
    rw [hcard, Nat.card_eq_fintype_card, Fintype.card_fin]
  set E := Equiv.ofBijective f hfb with hE
  refine ⟨fun v => ψ (E.symm v : ℕ), ?_, fun ℓ => ?_⟩
  · have hsub : {v | ψ (E.symm (γ • v) : ℕ) ≠ γ • ψ (E.symm v : ℕ)} ⊆
        E '' ↑((univ : Finset (Fin n)).filter fun t : Fin n =>
          (t : ℕ) + 1 = n ∨ ψ ((t : ℕ) + 1) ≠ γ • ψ t) := by
      intro v hv
      refine ⟨E.symm v, ?_, E.apply_symm_apply v⟩
      simp only [mem_coe, mem_filter, mem_univ, true_and]
      by_contra hcon
      push Not at hcon
      obtain ⟨hlt, heq⟩ := hcon
      have hlt' : (E.symm v : ℕ) + 1 < n := lt_of_le_of_ne (E.symm v).2 hlt
      have hs : E.symm (γ • v) = ⟨(E.symm v : ℕ) + 1, hlt'⟩ := by
        rw [Equiv.symm_apply_eq]
        show γ • v = γ ^ ((E.symm v : ℕ) + 1) • v₀
        rw [pow_succ', mul_smul]
        congr 1
        exact (E.apply_symm_apply v).symm
      apply hv
      rw [hs]
      exact heq
    have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_image_of_injective _ E.injective, Set.ncard_coe_finset, filter_or] at h1
    have h2 := card_union_le ((univ : Finset (Fin n)).filter fun t : Fin n => (t : ℕ) + 1 = n)
      ((univ : Finset (Fin n)).filter fun t : Fin n => ψ ((t : ℕ) + 1) ≠ γ • ψ (t : ℕ))
    rw [card_filter_fin_eq n (fun t => t + 1 = n),
      card_filter_fin_eq n (fun t => ψ (t + 1) ≠ γ • ψ t)] at h2
    have h3 : ((range n).filter fun t => t + 1 = n).card ≤ 1 :=
      card_le_one.2 fun a ha b hb => by
        simp only [mem_filter] at ha hb
        omega
    have h4 := h1.trans h2
    have h5 : {v | ψ (E.symm (γ • v) : ℕ) ≠ γ • ψ (E.symm v : ℕ)}.ncard ≤
        ((range n).filter fun t => ψ (t + 1) ≠ γ • ψ t).card + 1 := by omega
    exact_mod_cast h5
  · have e : {v | ψ (E.symm v : ℕ) = ℓ} = E '' ↑((univ : Finset (Fin n)).filter fun t : Fin n =>
        ψ t = ℓ) := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_image, mem_coe, mem_filter, mem_univ, true_and]
      constructor
      · intro h
        exact ⟨E.symm v, h, E.apply_symm_apply v⟩
      · rintro ⟨t, ht, rfl⟩
        rw [E.symm_apply_apply]
        exact ht
    rw [e, Set.ncard_image_of_injective _ E.injective, Set.ncard_coe_finset,
      card_filter_fin_eq n (fun t => ψ t = ℓ)]

theorem partitionEntropy_eq_zero_of_cycle {Γ : Type} [Group Γ] [Infinite Γ] (V : ℕ → Type)
    [∀ j, MulAction Γ (V j)] [∀ j, Finite (V j)] [∀ j, Nonempty (V j)]
    (hinjW : ∀ W₀ : Finset Γ, ∀ᶠ j in atTop, ∀ v : V j,
      Set.InjOn (fun w : Γ => w • v) (W₀ : Set Γ))
    (γ : Γ) (hγ : ∀ g : Γ, ∃ e : ℤ, γ ^ e = g) (n : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (v₀ : ∀ j, V j) (hcard : ∀ j, Nat.card (V j) = n j)
    (hinj : ∀ j t t', t < n j → t' < n j → γ ^ t • v₀ j = γ ^ t' • v₀ j → t = t')
    {L : Type} [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L] [MulAction Γ L]
    (ν : Measure L) [IsProbabilityMeasure ν] (hν : ∀ h : Γ, ν.map (h • ·) = ν) :
    partitionEntropy (Γ := Γ) V ν = 0 := by
  refine le_antisymm (partitionEntropy_finite_le_zero V hinjW ν)
    (partitionEntropy_nonneg_of_approx V ν fun E ε hε => ?_)
  classical
  obtain ⟨C, hC⟩ := exists_sequence_approx γ ν hν
  choose e he using hγ
  set R : ℝ := ∑ g ∈ E, |(e g : ℝ)| with hR
  have hR0 : 0 ≤ R := sum_nonneg fun g _ => abs_nonneg _
  have hev : ∀ᶠ j in atTop, (R + 1) * (|C| + 1) ≤ ε * n j := by
    filter_upwards [hn.eventually (eventually_ge_atTop ⌈(R + 1) * (|C| + 1) / ε⌉₊)] with j hj
    have h1 : (R + 1) * (|C| + 1) / ε ≤ n j := (Nat.le_ceil _).trans (by exact_mod_cast hj)
    rw [div_le_iff₀ hε] at h1
    linarith
  filter_upwards [hev] with j hj
  obtain ⟨ψ, hψ1, hψ2⟩ := hC (n j)
  obtain ⟨φ, hφ1, hφ2⟩ := exists_map_of_cycle γ (n j) (v₀ j) (hcard j) (hinj j) ψ
  have hC0 : 0 ≤ C := (Nat.cast_nonneg _).trans hψ1
  have hN : (0 : ℝ) < n j := by
    rw [← hcard j]
    exact Nat.cast_pos.2 Nat.card_pos
  rw [abs_of_nonneg hC0] at hj
  refine ⟨φ, fun g hg => ?_, ?_⟩
  · rw [hcard j]
    calc ({v | φ (g • v) ≠ g • φ v}.ncard : ℝ)
        = {v | φ (γ ^ e g • v) ≠ γ ^ e g • φ v}.ncard := by rw [he g]
      _ ≤ |(e g : ℝ)| * {v | φ (γ • v) ≠ γ • φ v}.ncard := ncard_ne_smul_zpow_le φ γ (e g)
      _ ≤ R * (C + 1) := mul_le_mul
          (single_le_sum (f := fun g => |(e g : ℝ)|) (fun g _ => abs_nonneg _) hg)
          (hφ1.trans (by linarith)) (Nat.cast_nonneg _) hR0
      _ ≤ ε * n j := by nlinarith
  · simp_rw [hφ2, hcard j, abs_div_sub_eq hN]
    rw [← sum_div, div_le_iff₀ hN]
    nlinarith

end B0195
