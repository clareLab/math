module

public import B0135.Coinduction.Automorphisms
public import B0135.Entropy.Patterns
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Prod

@[expose] public section

namespace B0135

open MulAction Finset

theorem abs_div_card_sub_le {T : Type*} [Fintype T] [DecidableEq T] (D : Finset T)
    (hD : D.Nonempty) (g : T → ℝ) (h0 : ∀ t, 0 ≤ g t) (h1 : ∀ t, g t ≤ 1) :
    |(∑ t ∈ D, g t) / D.card - (∑ t, g t) / Fintype.card T| ≤
      ((Fintype.card T : ℝ) - D.card) / Fintype.card T := by
  have hsplit : ∑ t, g t = ∑ t ∈ D, g t + ∑ t ∈ Dᶜ, g t := (Finset.sum_add_sum_compl D g).symm
  have hcardN : (Fintype.card T : ℝ) = D.card + Dᶜ.card := by
    rw [← Nat.cast_add, Finset.card_add_card_compl]
  have ha0 : 0 ≤ ∑ t ∈ D, g t := sum_nonneg fun t _ => h0 t
  have ha1 : ∑ t ∈ D, g t ≤ D.card := by
    calc ∑ t ∈ D, g t ≤ ∑ _t ∈ D, (1 : ℝ) := sum_le_sum fun t _ => h1 t
      _ = D.card := by rw [sum_const, nsmul_eq_mul, mul_one]
  have hb0 : 0 ≤ ∑ t ∈ Dᶜ, g t := sum_nonneg fun t _ => h0 t
  have hb1 : ∑ t ∈ Dᶜ, g t ≤ Dᶜ.card := by
    calc ∑ t ∈ Dᶜ, g t ≤ ∑ _t ∈ Dᶜ, (1 : ℝ) := sum_le_sum fun t _ => h1 t
      _ = Dᶜ.card := by rw [sum_const, nsmul_eq_mul, mul_one]
  have hd : (0 : ℝ) < D.card := by exact_mod_cast hD.card_pos
  rw [hsplit, hcardN]
  generalize ∑ t ∈ D, g t = a at ha0 ha1 ⊢
  generalize ∑ t ∈ Dᶜ, g t = b at hb0 hb1 ⊢
  generalize (D.card : ℝ) = d at hd ha1 ⊢
  generalize (Dᶜ.card : ℝ) = m at hb1 ⊢
  have hm : 0 ≤ m := hb0.trans hb1
  have hn : 0 < d + m := by linarith
  have hX : |a * (d + m) - d * (a + b)| ≤ d * m := by
    rw [abs_le]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hb1 hd.le, mul_nonneg ha0 hm]
    · nlinarith [mul_le_mul_of_nonneg_right ha1 hm, mul_nonneg hd.le hb0]
  rw [div_sub_div _ _ hd.ne' hn.ne', abs_div, abs_of_pos (mul_pos hd hn),
    div_le_div_iff₀ (mul_pos hd hn) hn, add_sub_cancel_left]
  nlinarith [mul_le_mul_of_nonneg_right hX hn.le]

theorem ncard_eq_card_filter {V : Type*} [Fintype V] (s : Set V) [DecidablePred (· ∈ s)] :
    s.ncard = (univ.filter (· ∈ s)).card :=
  ncard_setOf_eq_card_filter (· ∈ s)

section

variable (Γ : Type*) {V : Type*} [Group Γ] [MulAction Γ V]

open Classical in
noncomputable def distinctTuples [Fintype V] (κ : Type*) [Fintype κ] : Finset (κ → V) :=
  univ.filter fun t => DistinctOrbits Γ t

variable (V) in
def TuplesTransitive (κ : Type*) : Prop :=
  ∀ t t' : κ → V, DistinctOrbits Γ t → DistinctOrbits Γ t' →
    ∃ σ ∈ equivariantPerms Γ V, ∀ i, σ (t i) = t' i

variable {Γ}

theorem mem_distinctTuples [Fintype V] {κ : Type*} [Fintype κ] (t : κ → V) :
    t ∈ distinctTuples Γ κ ↔ DistinctOrbits Γ t := by
  classical
  simp [distinctTuples]

theorem card_compl_distinctTuples [Fintype V] {κ : Type*} [Fintype κ] [DecidableEq κ]
    [DecidableEq (κ → V)] :
    ((distinctTuples Γ (V := V) κ)ᶜ).card = {t : κ → V | ¬ DistinctOrbits Γ t}.ncard := by
  classical
  rw [ncard_setOf_eq_card_filter]
  congr 1
  ext t
  simp [mem_distinctTuples]

theorem sum_equivariantPerms_mul_card [Fintype V] {κ : Type*} [Fintype κ]
    [Fintype (equivariantPerms Γ V)] (htr : TuplesTransitive Γ V κ) (g : (κ → V) → ℝ)
    {t₀ : κ → V} (ht₀ : DistinctOrbits Γ t₀) :
    (∑ σ : equivariantPerms Γ V, g (σ • t₀)) * (distinctTuples Γ (V := V) κ).card =
      Fintype.card (equivariantPerms Γ V) * ∑ s ∈ distinctTuples Γ (V := V) κ, g s := by
  refine sum_smul_mul_card _ (fun σ t ht => ?_) (fun t ht t' ht' => ?_) g
    ((mem_distinctTuples t₀).2 ht₀)
  · rw [mem_distinctTuples] at ht ⊢
    exact (distinctOrbits_perm_iff σ.2 t).2 ht
  · rw [mem_distinctTuples] at ht ht'
    obtain ⟨σ, hσ, hσt⟩ := htr t t' ht ht'
    exact ⟨⟨σ, hσ⟩, funext hσt⟩

theorem sub_card_div_le [Fintype V] [Nonempty V] {κ : Type*} [Fintype κ] [DecidableEq κ]
    [DecidableEq (κ → V)] {β : ℝ} {e : ℕ} (he : Fintype.card (κ → V) = Fintype.card V ^ e)
    (h : ({t : κ → V | ¬ DistinctOrbits Γ t}.ncard : ℝ) ≤ β * Fintype.card V ^ e) :
    ((Fintype.card (κ → V) : ℝ) - (distinctTuples Γ (V := V) κ).card) /
      Fintype.card (κ → V) ≤ β := by
  have hT : (0 : ℝ) < Fintype.card (κ → V) := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hT]
  have e1 : ((Fintype.card (κ → V) : ℕ) : ℝ) - (distinctTuples Γ (V := V) κ).card =
      ((distinctTuples Γ (V := V) κ)ᶜ).card := by
    rw [← Finset.card_add_card_compl (distinctTuples Γ (V := V) κ)]
    push_cast
    ring
  rw [e1, card_compl_distinctTuples, he]
  push_cast
  exact h

theorem nonneg_of_ncard_le [Fintype V] [Nonempty V] {β : ℝ} {s : ℕ} {e : ℕ}
    (h : (s : ℝ) ≤ β * Fintype.card V ^ e) : 0 ≤ β := by
  have hV : (0 : ℝ) < Fintype.card V ^ e := by
    have : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
    positivity
  by_contra hβ
  have : β * Fintype.card V ^ e < 0 := mul_neg_of_neg_of_pos (not_le.1 hβ) hV
  linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]

theorem sum_prod_indicator {ι : Type*} [Fintype ι] [DecidableEq ι] [Fintype V]
    (Y : ι → Set V) [∀ i, DecidablePred (· ∈ Y i)] :
    ∑ t : ι → V, ∏ i, (if t i ∈ Y i then (1 : ℝ) else 0) =
      ∏ i, ((univ.filter (· ∈ Y i)).card : ℝ) := by
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ => (univ : Finset V))
    (fun i s => if s ∈ Y i then (1 : ℝ) else 0)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.natCast_card_filter]

theorem sum_sq_frequency_sub_le [Fintype V] {ι : Type*} [Fintype ι]
    [Fintype (equivariantPerms Γ V)] [Nonempty V]
    (htr₁ : TuplesTransitive Γ V ι) (htr₂ : TuplesTransitive Γ V (ι ⊕ ι))
    (u : V → ι → V) (hu : ∀ v, DistinctOrbits Γ (u v)) (Y : ι → Set V) {β₁ β₂ β : ℝ}
    (h₁ : ({t : ι → V | ¬ DistinctOrbits Γ t}.ncard : ℝ) ≤
      β₁ * Fintype.card V ^ Fintype.card ι)
    (h₂ : ({t : ι ⊕ ι → V | ¬ DistinctOrbits Γ t}.ncard : ℝ) ≤
      β₂ * Fintype.card V ^ (Fintype.card ι + Fintype.card ι))
    (hpairs : ({p : V × V | ¬ DistinctOrbits Γ (Sum.elim (u p.1) (u p.2))}.ncard : ℝ) ≤
      β * Fintype.card V ^ 2)
    {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) :
    ∑ σ : equivariantPerms Γ V,
      (({v | ∀ i, (σ : Equiv.Perm V) (u v i) ∈ Y i}.ncard : ℝ) / Fintype.card V - ν) ^ 2 ≤
    Fintype.card (equivariantPerms Γ V) *
      ((∏ i, ((Y i).ncard : ℝ) / Fintype.card V - ν) ^ 2 + 2 * β₁ + β₂ + β) := by
  classical
  set n : ℝ := ((Fintype.card V : ℕ) : ℝ) with hn_def
  set NR : ℝ := ((Fintype.card (equivariantPerms Γ V) : ℕ) : ℝ) with hNR_def
  have hn : 0 < n := Nat.cast_pos.2 (Fintype.card_pos (α := V))
  have hNR : 0 ≤ NR := Nat.cast_nonneg _
  set g : (ι → V) → ℝ := fun t => ∏ i, if t i ∈ Y i then (1 : ℝ) else 0 with hg_def
  have g0 : ∀ t, 0 ≤ g t := fun t => prod_nonneg fun i _ => by split_ifs <;> norm_num
  have g1 : ∀ t, g t ≤ 1 := fun t =>
    prod_le_one₀ (fun i _ => by split_ifs <;> norm_num) (fun i _ => by split_ifs <;> norm_num)
  have hcount : ∀ σ : equivariantPerms Γ V,
      ({v | ∀ i, (σ : Equiv.Perm V) (u v i) ∈ Y i}.ncard : ℝ) = ∑ v, g (σ • u v) := by
    intro σ
    rw [ncard_setOf_eq_card_filter, Finset.natCast_card_filter]
    refine sum_congr rfl fun v _ => ?_
    by_cases h : ∀ i, (σ : Equiv.Perm V) (u v i) ∈ Y i
    · rw [ite_eq_left h]
      exact (prod_eq_one fun i _ => ite_eq_left (h i)).symm
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨i, hi⟩ := h
      exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm
  set D₁ := distinctTuples Γ (V := V) ι with hD₁_def
  set D₂ := distinctTuples Γ (V := V) (ι ⊕ ι) with hD₂_def
  set g₂ : (ι ⊕ ι → V) → ℝ := fun t => g (fun i => t (Sum.inl i)) * g (fun i => t (Sum.inr i))
    with hg₂_def
  set e₁ : ℝ := (∑ s ∈ D₁, g s) / D₁.card with he₁_def
  set e₂ : ℝ := (∑ s ∈ D₂, g₂ s) / D₂.card with he₂_def
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hD₁ : ∀ v, u v ∈ D₁ := fun v => (mem_distinctTuples _).2 (hu v)
  have hD₁card : (0 : ℝ) < D₁.card := by exact_mod_cast Finset.card_pos.2 ⟨_, hD₁ v₀⟩
  have havg₁ : ∀ v, ∑ σ : equivariantPerms Γ V, g (σ • u v) = NR * e₁ := by
    intro v
    rw [he₁_def, mul_div_assoc', eq_div_iff hD₁card.ne']
    exact sum_equivariantPerms_mul_card htr₁ g (hu v)
  have hS1 : ∑ σ : equivariantPerms Γ V, ∑ v, g (σ • u v) = n * (NR * e₁) := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun v _ => havg₁ v, sum_const, card_univ,
      nsmul_eq_mul]
  have he₂0 : 0 ≤ e₂ :=
    div_nonneg (sum_nonneg fun t _ => mul_nonneg (g0 _) (g0 _)) (Nat.cast_nonneg _)
  have hpair : ∀ v v' : V, ∑ σ : equivariantPerms Γ V, g (σ • u v) * g (σ • u v') ≤
      NR * e₂ + NR * (if DistinctOrbits Γ (Sum.elim (u v) (u v')) then 0 else 1) := by
    intro v v'
    by_cases hw : DistinctOrbits Γ (Sum.elim (u v) (u v'))
    · rw [ite_eq_left hw, mul_zero, add_zero]
      have hw₂ : Sum.elim (u v) (u v') ∈ D₂ := (mem_distinctTuples _).2 hw
      have hcard₂ : (0 : ℝ) < D₂.card := by exact_mod_cast Finset.card_pos.2 ⟨_, hw₂⟩
      have heq : ∑ σ : equivariantPerms Γ V, g (σ • u v) * g (σ • u v') =
          ∑ σ : equivariantPerms Γ V, g₂ (σ • Sum.elim (u v) (u v')) := rfl
      have h2 : ∑ σ : equivariantPerms Γ V, g₂ (σ • Sum.elim (u v) (u v')) = NR * e₂ := by
        rw [he₂_def, mul_div_assoc', eq_div_iff hcard₂.ne']
        exact sum_equivariantPerms_mul_card htr₂ g₂ hw
      rw [heq, h2]
    · rw [ite_eq_right hw, mul_one]
      calc ∑ σ : equivariantPerms Γ V, g (σ • u v) * g (σ • u v')
          ≤ ∑ _σ : equivariantPerms Γ V, (1 : ℝ) :=
            sum_le_sum fun σ _ => le_trans (mul_le_of_le_one_left (g0 _) (g1 _)) (g1 _)
        _ = NR := by rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
        _ ≤ NR * e₂ + NR := by nlinarith
  have hbad : ∑ v : V, ∑ v' : V,
      (if DistinctOrbits Γ (Sum.elim (u v) (u v')) then (0 : ℝ) else 1) ≤ β * n ^ 2 := by
    refine le_trans (le_of_eq ?_) hpairs
    rw [ncard_setOf_eq_card_filter, Finset.natCast_card_filter, ← Fintype.sum_prod_type']
    refine sum_congr rfl fun p _ => ?_
    rw [ite_not]
  have hsq : ∑ σ : equivariantPerms Γ V, (∑ v, g (σ • u v)) ^ 2 ≤
      NR * (n ^ 2 * e₂ + β * n ^ 2) := by
    calc ∑ σ : equivariantPerms Γ V, (∑ v, g (σ • u v)) ^ 2
        = ∑ v, ∑ v', ∑ σ : equivariantPerms Γ V, g (σ • u v) * g (σ • u v') := by
          simp only [sq, Finset.sum_mul_sum]
          rw [Finset.sum_comm]
          exact sum_congr rfl fun v _ => Finset.sum_comm
      _ ≤ ∑ v : V, ∑ v' : V, (NR * e₂ +
            NR * (if DistinctOrbits Γ (Sum.elim (u v) (u v')) then 0 else 1)) :=
          sum_le_sum fun v _ => sum_le_sum fun v' _ => hpair v v'
      _ = n ^ 2 * (NR * e₂) + NR * ∑ v : V, ∑ v' : V,
            (if DistinctOrbits Γ (Sum.elim (u v) (u v')) then (0 : ℝ) else 1) := by
          simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
          ring
      _ ≤ NR * (n ^ 2 * e₂ + β * n ^ 2) := by
          nlinarith [mul_le_mul_of_nonneg_left hbad hNR]
  set p : ℝ := ∏ i, ((Y i).ncard : ℝ) / n with hp_def
  have hcardT : Fintype.card (ι → V) = Fintype.card V ^ Fintype.card ι := Fintype.card_fun
  have hcardT2 : Fintype.card (ι ⊕ ι → V) = Fintype.card V ^ (Fintype.card ι + Fintype.card ι) :=
    by rw [Fintype.card_fun, Fintype.card_sum]
  have hp1 : (∑ t, g t) / Fintype.card (ι → V) = p := by
    rw [hg_def, sum_prod_indicator Y, hcardT, hp_def, Finset.prod_div_distrib, prod_const,
      card_univ]
    push_cast
    congr 1
    exact Finset.prod_congr rfl fun i _ => by rw [ncard_eq_card_filter]
  have hp2 : (∑ t, g₂ t) / Fintype.card (ι ⊕ ι → V) = p ^ 2 := by
    have hsum : ∑ t, g₂ t = (∑ t, g t) * ∑ t, g t := by
      rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
      exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow ι ι V) _ _ fun t => rfl
    have hcard2 : (Fintype.card (ι ⊕ ι → V) : ℝ) =
        (Fintype.card (ι → V) : ℝ) * Fintype.card (ι → V) := by
      rw [hcardT2, hcardT, pow_add]
      push_cast
      ring
    rw [hsum, hcard2, mul_div_mul_comm, hp1, sq]
  have hβ₁ : 0 ≤ β₁ := nonneg_of_ncard_le h₁
  have he₁ : p - β₁ ≤ e₁ := by
    have h := abs_div_card_sub_le D₁ ⟨_, hD₁ v₀⟩ g g0 g1
    rw [hp1] at h
    have hc := sub_card_div_le (Γ := Γ) hcardT h₁
    have := (abs_sub_le_iff.1 h).2
    linarith
  have he₂ : e₂ ≤ p ^ 2 + β₂ := by
    have hβ₂ : 0 ≤ β₂ := nonneg_of_ncard_le h₂
    rcases D₂.eq_empty_or_nonempty with hE | hE
    · have : e₂ = 0 := by rw [he₂_def, hE, Finset.card_empty, Nat.cast_zero, div_zero]
      rw [this]
      positivity
    · have h := abs_div_card_sub_le D₂ hE g₂ (fun t => mul_nonneg (g0 _) (g0 _))
        (fun t => le_trans (mul_le_of_le_one_left (g0 _) (g1 _)) (g1 _))
      rw [hp2] at h
      have hc := sub_card_div_le (Γ := Γ) hcardT2 h₂
      have := (abs_sub_le_iff.1 h).1
      linarith
  have hexp : ∀ σ : equivariantPerms Γ V,
      (({v | ∀ i, (σ : Equiv.Perm V) (u v i) ∈ Y i}.ncard : ℝ) / n - ν) ^ 2 =
        (∑ v, g (σ • u v)) ^ 2 / n ^ 2 - 2 * ν / n * ∑ v, g (σ • u v) + ν ^ 2 := by
    intro σ
    rw [hcount σ]
    field_simp
    ring
  rw [Finset.sum_congr rfl fun σ _ => hexp σ, sum_add_distrib, sum_sub_distrib, ← sum_div,
    ← mul_sum, hS1, sum_const, card_univ, nsmul_eq_mul]
  have hq : (∑ σ : equivariantPerms Γ V, (∑ v, g (σ • u v)) ^ 2) / n ^ 2 ≤ NR * (e₂ + β) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hsq]
  have hmid : 2 * ν / n * (n * (NR * e₁)) = 2 * ν * NR * e₁ := by
    field_simp
  rw [hmid]
  have ha : NR * e₂ ≤ NR * (p ^ 2 + β₂) := mul_le_mul_of_nonneg_left he₂ hNR
  have hb : ν * NR * (p - β₁) ≤ ν * NR * e₁ := mul_le_mul_of_nonneg_left he₁ (by positivity)
  have hc : NR * (ν * β₁) ≤ NR * β₁ :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hβ₁ hν1) hNR
  nlinarith [hq, ha, hb, hc]

end

end B0135
