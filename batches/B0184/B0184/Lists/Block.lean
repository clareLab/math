module

public import B0184.Lists.Parity
public import B0184.Finite.Mixture

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {m : ℕ}

def OneErasure (z : Bits m × Bits m) : Prop :=
  (univ.filter fun i => z.1 i = false ∧ z.2 i = false).card = 1

def partner (x : Bits m) (s : Fin m) : Bits m := fun i => !(flipAt x s i)

theorem partner_same (x : Bits m) (s : Fin m) : partner x s s = x s := by
  simp [partner, flipAt_same]

theorem partner_ne (x : Bits m) {s i : Fin m} (h : s ≠ i) : partner x s i = !(x i) := by
  simp [partner, flipAt_of_ne _ h]

theorem partner_inj {x : Bits m} {s s' : Fin m} (h : partner x s = partner x s') : s = s' := by
  refine eq_of_flipAt_eq (u := x) (funext fun i => ?_)
  have := congrFun h i
  simp only [partner, Bool.not_inj_iff] at this
  exact this

theorem erasure_ff (ε : ℝ) : erasure ε (false, false) = ε := rfl

theorem erasure_tt (ε : ℝ) : erasure ε (true, true) = 0 := rfl

theorem erasure_not (ε : ℝ) (b : Bool) : erasure ε (b, !b) = (1 - ε) / 2 := by
  cases b <;> rfl

theorem erasure_nonneg {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (z : Bool × Bool) :
    0 ≤ erasure ε z := by
  rcases z with ⟨_ | _, _ | _⟩ <;> simp [erasure] <;> linarith

theorem isLaw_erasure {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : IsLaw (erasure ε) := by
  refine ⟨erasure_nonneg h0 h1, ?_⟩
  simp [Fintype.sum_prod_type, erasure]
  ring

theorem oneErasure_partner {x : Bits m} {s : Fin m} (hx : x s = false) :
    OneErasure (x, partner x s) := by
  unfold OneErasure
  rw [card_eq_one]
  refine ⟨s, ?_⟩
  ext i
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hne
    rw [partner_ne x (Ne.symm hne), h1] at h2
    simp at h2
  · rintro rfl
    exact ⟨hx, by rw [partner_same, hx]⟩

theorem power_partner (ε : ℝ) {x : Bits m} {s : Fin m} (hx : x s = false) :
    power (erasure ε) m (x, partner x s) = ε * ((1 - ε) / 2) ^ (m - 1) := by
  simp only [power]
  rw [← mul_prod_erase univ _ (mem_univ s), partner_same, hx, erasure_ff]
  rw [prod_congr rfl fun i hi => by rw [partner_ne x (ne_of_mem_erase hi).symm, erasure_not],
    prod_const, card_erase_of_mem (mem_univ s), card_univ, Fintype.card_fin]

theorem power_eq_zero_of {ε : ℝ} {x y : Bits m} (h : OneErasure (x, y))
    (hK : ∀ s, x s = false → y ≠ partner x s) : power (erasure ε) m (x, y) = 0 := by
  unfold OneErasure at h
  obtain ⟨s, hs⟩ := card_eq_one.1 h
  have hsm : s ∈ univ.filter fun i => (x, y).1 i = false ∧ (x, y).2 i = false := by
    rw [hs]; exact mem_singleton_self s
  simp only [mem_filter, mem_univ, true_and] at hsm
  have hother : ∀ i, i ≠ s → ¬ (x i = false ∧ y i = false) := by
    intro i hi hc
    have : i ∈ univ.filter fun i => (x, y).1 i = false ∧ (x, y).2 i = false := by
      simp only [mem_filter, mem_univ, true_and]
      exact hc
    rw [hs, mem_singleton] at this
    exact hi this
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ partner x s i := by
    by_contra hc
    push Not at hc
    exact hK s hsm.1 (funext hc)
  have his : i ≠ s := by
    rintro rfl
    rw [partner_same, hsm.1, hsm.2] at hi
    exact hi rfl
  rw [partner_ne x (Ne.symm his)] at hi
  have hxy : x i = true ∧ y i = true := by
    have := hother i his
    cases hx : x i <;> cases hy : y i <;> simp_all
  simp only [power]
  exact prod_eq_zero (mem_univ i) (by rw [hxy.1, hxy.2]; rfl)

def recordCode (r : ℕ × Bits m × ℕ) : ℕ := Nat.pair r.1 (Nat.pair (code r.2.1) r.2.2)

theorem recordCode_injective : Function.Injective (recordCode (m := m)) := by
  intro r r' h
  unfold recordCode at h
  obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.1 h
  obtain ⟨h3, h4⟩ := Nat.pair_eq_pair.1 h2
  exact Prod.ext h1 (Prod.ext (code_injective h3) h4)

theorem pair_tag_ne {a b c d : ℕ} (h : a ≠ c) : Nat.pair a b ≠ Nat.pair c d := by
  intro e
  exact h (Nat.pair_eq_pair.1 e).1

theorem sum_comp_fin {Ω : Type} [Fintype Ω] (μ : Ω → ℝ) (S : Ω → Fin m) (φ : Fin m → ℝ) :
    ∑ ω, μ ω * φ (S ω) = ∑ s, law μ S s * φ s := by
  symm
  simp only [law_def, sum_filter, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  rw [sum_ite_eq]
  simp

def blockCoeff (x y : Bits m) (b : ℝ) (s : Fin m) : ℝ :=
  if x s = false ∧ partner x s = y then b * (2 / 2 ^ m) else 0

section Block

variable (g : PositionLists m) (ε : ℝ)

def blockWeight : (g.Ω × Bits m) ⊕ (Bits m × Bits m) → ℝ :=
  sumWeight (fun z => oneErasureProb ε m * parityWeight g true z)
    (fun w => if OneErasure w then 0 else power (erasure ε) m w)

def blockX : (g.Ω × Bits m) ⊕ (Bits m × Bits m) → Bits m :=
  Sum.elim (fun z => z.2) (fun w => w.1)

def blockY : (g.Ω × Bits m) ⊕ (Bits m × Bits m) → Bits m :=
  Sum.elim (fun z => partner z.2 (g.S z.1)) (fun w => w.2)

def blockC : (g.Ω × Bits m) ⊕ (Bits m × Bits m) → ℕ :=
  Sum.elim (fun z => Nat.pair 0 (recordCode (parityData z.2 (g.A z.1) (g.left (g.A z.1)))))
    (fun w => Nat.pair 1 (code w.1))

def blockD : (g.Ω × Bits m) ⊕ (Bits m × Bits m) → ℕ :=
  Sum.elim (fun z => Nat.pair 0 (recordCode (parityData z.2 (g.B z.1) (g.right (g.B z.1)))))
    (fun _ => Nat.pair 1 0)

theorem law_block_left (hm : 0 < m) (x y : Bits m) :
    law (fun z => oneErasureProb ε m * parityWeight g true z)
      (fun z => (z.2, partner z.2 (g.S z.1))) (x, y) =
      if OneErasure (x, y) then power (erasure ε) m (x, y) else 0 := by
  have e1 : law (fun z => oneErasureProb ε m * parityWeight g true z)
      (fun z => (z.2, partner z.2 (g.S z.1))) (x, y) =
      ∑ ω, g.μ ω * blockCoeff x y (oneErasureProb ε m) (g.S ω) := by
    simp only [law_def, sum_filter, parityWeight_true, kernelWeight, Fintype.sum_prod_type,
      Prod.mk.injEq]
    refine sum_congr rfl fun ω _ => ?_
    rw [sum_eq_single x]
    · simp only [true_and]
      unfold blockCoeff
      by_cases h1 : x (g.S ω) = false
      · by_cases h2 : partner x (g.S ω) = y
        · simp [h1, h2, directedKernel]
          ring
        · simp [h1, h2]
      · simp [h1, directedKernel]
    · intro u _ hu
      simp [hu]
    · simp
  rw [e1, sum_comp_fin]
  simp only [g.uniform]
  by_cases hK : ∃ s, x s = false ∧ partner x s = y
  · obtain ⟨s, hs1, hs2⟩ := hK
    subst hs2
    simp only [oneErasure_partner hs1, ite_true]
    rw [power_partner ε hs1]
    rw [sum_eq_single s]
    · unfold blockCoeff
      simp only [hs1, and_self, ite_true]
      unfold oneErasureProb
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      simp only [Nat.succ_sub_one, pow_succ]
      rw [div_pow]
      field_simp
    · intro s' _ hs'
      unfold blockCoeff
      have : ¬ (x s' = false ∧ partner x s' = partner x s) := fun h => hs' (partner_inj h.2)
      simp only [this, ite_false]
      ring
    · simp
  · push Not at hK
    rw [sum_eq_zero fun s _ => by
      unfold blockCoeff
      have : ¬ (x s = false ∧ partner x s = y) := fun h => hK s h.1 h.2
      simp only [this, ite_false]
      ring]
    split_ifs with h
    · exact (power_eq_zero_of h fun s hs e => hK s hs e.symm).symm
    · rfl

theorem law_block (hm : 0 < m) :
    law (blockWeight g ε) (fun i => (blockX g i, blockY g i)) = power (erasure ε) m := by
  funext z
  obtain ⟨x, y⟩ := z
  rw [blockWeight, law_sumWeight]
  simp only [blockX, blockY, Sum.elim_inl, Sum.elim_inr]
  rw [law_block_left g ε hm]
  have e : law (fun w : Bits m × Bits m => if OneErasure w then 0 else power (erasure ε) m w)
      (fun w => (w.1, w.2)) (x, y) =
        if OneErasure (x, y) then 0 else power (erasure ε) m (x, y) := by
    rw [law_def, sum_filter]
    simp
  rw [e]
  split_ifs <;> ring

theorem blockWeight_nonneg (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (ω : (g.Ω × Bits m) ⊕ (Bits m × Bits m)) :
    0 ≤ blockWeight g ε ω := by
  refine sumWeight_nonneg (fun z => ?_) (fun w => ?_) ω
  · refine mul_nonneg ?_ ((isLaw_parityWeight g true).1 z)
    unfold oneErasureProb
    have : 0 ≤ 1 - ε := by linarith
    positivity
  · split_ifs
    · exact le_refl 0
    · exact (isLaw_power (isLaw_erasure h0 h1) m).1 w

theorem isLaw_blockWeight (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hm : 0 < m) : IsLaw (blockWeight g ε) := by
  refine ⟨blockWeight_nonneg g ε h0 h1, ?_⟩
  rw [← law_sum (blockWeight g ε) (fun i => (blockX g i, blockY g i)), law_block g ε hm]
  exact (isLaw_power (isLaw_erasure h0 h1) m).2

def oneErasureBlock (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hm : 0 < m) : Extension (power (erasure ε) m) where
  Ω := (g.Ω × Bits m) ⊕ (Bits m × Bits m)
  μ := blockWeight g ε
  isLaw := isLaw_blockWeight g ε h0 h1 hm
  X := blockX g
  Y := blockY g
  C := blockC g
  D := blockD g
  marginal := law_block g ε hm

theorem oneErasureBlock_deficit (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hm : 0 < m) :
    oneErasureProb ε m * parityDeficit g true - 2 * binEntropy (oneErasureProb ε m) ≤
      (oneErasureBlock g ε h0 h1 hm).ingletonDeficit := by
  set b := oneErasureProb ε m with hb
  have hb0 : 0 ≤ b := by
    rw [hb]
    unfold oneErasureProb
    have : 0 ≤ 1 - ε := by linarith
    positivity
  have hw := isLaw_parityWeight g true
  have hμ := isLaw_blockWeight g ε h0 h1 hm
  have hw₁ : ∀ z, 0 ≤ b * parityWeight g true z := fun z => mul_nonneg hb0 (hw.1 z)
  have hw₂ : ∀ w : Bits m × Bits m, 0 ≤ if OneErasure w then 0 else power (erasure ε) m w := by
    intro w
    split_ifs
    · exact le_refl 0
    · exact (isLaw_power (isLaw_erasure h0 h1) m).1 w
  have hs : ∑ z, b * parityWeight g true z +
      ∑ w : Bits m × Bits m, (if OneErasure w then 0 else power (erasure ε) m w) = 1 := by
    rw [← sum_sumWeight]
    exact hμ.2
  have hsum₁ : ∑ z, b * parityWeight g true z = b := by rw [← mul_sum, hw.2, mul_one]
  have hsum₂ : ∑ w : Bits m × Bits m, (if OneErasure w then 0 else power (erasure ε) m w) =
      1 - b := by linarith
  have hT : (oneErasureBlock g ε h0 h1 hm).costT =
      costTOf (fun z => b * parityWeight g true z) (fun z => z.2)
        (fun z => partner z.2 (g.S z.1))
        (fun z => Nat.pair 0 (recordCode (parityData z.2 (g.A z.1) (g.left (g.A z.1)))))
        (fun z => Nat.pair 0 (recordCode (parityData z.2 (g.B z.1) (g.right (g.B z.1))))) +
      costTOf (fun w : Bits m × Bits m => if OneErasure w then 0 else power (erasure ε) m w)
        (fun w => w.1) (fun w => w.2) (fun w => Nat.pair 1 (code w.1)) (fun _ => Nat.pair 1 0) :=
    costTOf_sumWeight hw₁ hw₂ _ _ _ _ _ _ _ _ (fun _ _ => pair_tag_ne zero_ne_one)
      (fun _ _ => pair_tag_ne zero_ne_one)
  have hinj : Function.Injective (fun r : ℕ × Bits m × ℕ => Nat.pair 0 (recordCode r)) :=
    fun r r' h => recordCode_injective (Nat.pair_eq_pair.1 h).2
  have hT₁ : costTOf (fun z => b * parityWeight g true z) (fun z => z.2)
        (fun z => partner z.2 (g.S z.1))
        (fun z => Nat.pair 0 (recordCode (parityData z.2 (g.A z.1) (g.left (g.A z.1)))))
        (fun z => Nat.pair 0 (recordCode (parityData z.2 (g.B z.1) (g.right (g.B z.1))))) =
      b * costTOf (parityWeight g true) (fun z => z.2) (fun z => partner z.2 (g.S z.1))
        (fun z => parityData z.2 (g.A z.1) (g.left (g.A z.1)))
        (fun z => parityData z.2 (g.B z.1) (g.right (g.B z.1))) - b * log b := by
    calc _ = costTOf (fun z => b * parityWeight g true z) (fun z => z.2)
          (fun z => partner z.2 (g.S z.1))
          (fun z => parityData z.2 (g.A z.1) (g.left (g.A z.1)))
          (fun z => parityData z.2 (g.B z.1) (g.right (g.B z.1))) :=
        costTOf_comp_aux hw₁ (fun z => z.2) (fun z => partner z.2 (g.S z.1))
          (fun z => parityData z.2 (g.A z.1) (g.left (g.A z.1)))
          (fun z => parityData z.2 (g.B z.1) (g.right (g.B z.1)))
          (χ := fun r => Nat.pair 0 (recordCode r)) (κ := fun r => Nat.pair 0 (recordCode r))
          hinj hinj
      _ = _ := costTOf_smul hw hb0 _ _ _ _
  have hT₂ : costTOf (fun w : Bits m × Bits m => if OneErasure w then 0 else
        power (erasure ε) m w) (fun w => w.1) (fun w => w.2) (fun w => Nat.pair 1 (code w.1))
        (fun _ => Nat.pair 1 0) =
      mutualInfo (fun w : Bits m × Bits m => if OneErasure w then 0 else power (erasure ε) m w)
        (fun w => w.1) (fun w => w.2) :=
    costTOf_copy_const hw₂ (fun w => w.1) (fun w => w.2) (φ := fun x => Nat.pair 1 (code x))
      (fun a b h => code_injective (Nat.pair_eq_pair.1 h).2) _
  have hM := mutualInfo_sumWeight_ge hw₁ hw₂ hs (fun z => z.2) (fun w => w.1)
    (fun z => partner z.2 (g.S z.1)) (fun w => w.2) (fun p => decide (OneErasure p))
    (fun z hz => by
      have hz' : 0 < parityWeight g true z := by
        by_contra hc
        have : parityWeight g true z = 0 := le_antisymm (not_lt.1 hc) (hw.1 z)
        rw [this, mul_zero] at hz
        exact lt_irrefl 0 hz
      have hu : z.2 (g.S z.1) = false := by
        by_contra hc
        have hc' : z.2 (g.S z.1) = true := by simpa using hc
        simp [parityWeight, hc'] at hz'
      simpa using oneErasure_partner hu)
    (fun w hw' => by
      by_cases h : OneErasure w
      · simp [h] at hw'
      · simpa using h)
  rw [hsum₁, hsum₂, mutualInfo_smul hw hb0] at hM
  have hnot : Function.Injective (fun v : Bits m => fun i => !(v i)) := by
    intro v v' h
    funext i
    have := congrFun h i
    simpa using this
  have hpd : mutualInfo (parityWeight g true) (fun z => z.2) (fun z => partner z.2 (g.S z.1)) -
      costTOf (parityWeight g true) (fun z => z.2) (fun z => partner z.2 (g.S z.1))
        (fun z => parityData z.2 (g.A z.1) (g.left (g.A z.1)))
        (fun z => parityData z.2 (g.B z.1) (g.right (g.B z.1))) = parityDeficit g true := by
    have e1 : mutualInfo (parityWeight g true) (fun z => z.2)
        (fun z => partner z.2 (g.S z.1)) =
        mutualInfo (parityWeight g true) (fun z => z.2) (fun z => flipAt z.2 (g.S z.1)) :=
      mutualInfo_comp (φ := id) (ψ := fun v : Bits m => fun i => !(v i)) hw.1 (fun z => z.2)
        (fun z => flipAt z.2 (g.S z.1)) Function.injective_id hnot
    have e2 : costTOf (parityWeight g true) (fun z => z.2) (fun z => partner z.2 (g.S z.1))
        (fun z => parityData z.2 (g.A z.1) (g.left (g.A z.1)))
        (fun z => parityData z.2 (g.B z.1) (g.right (g.B z.1))) =
        costTOf (parityWeight g true) (fun z => z.2) (fun z => flipAt z.2 (g.S z.1))
        (fun z => parityData z.2 (g.A z.1) (g.left (g.A z.1)))
        (fun z => parityData z.2 (g.B z.1) (g.right (g.B z.1))) :=
      costTOf_comp_source hw.1 (fun z => z.2) (fun z => flipAt z.2 (g.S z.1))
        (fun z => parityData z.2 (g.A z.1) (g.left (g.A z.1)))
        (fun z => parityData z.2 (g.B z.1) (g.right (g.B z.1)))
        (φ := id) (ψ := fun v : Bits m => fun i => !(v i)) Function.injective_id hnot
    rw [e1, e2]
    simp only [parityDeficit, costTOf]
    ring
  have hdef : (oneErasureBlock g ε h0 h1 hm).ingletonDeficit =
      mutualInfo (sumWeight (fun z => b * parityWeight g true z)
        (fun w : Bits m × Bits m => if OneErasure w then 0 else power (erasure ε) m w))
        (Sum.elim (fun z => z.2) (fun w => w.1))
        (Sum.elim (fun z => partner z.2 (g.S z.1)) (fun w => w.2)) -
        (oneErasureBlock g ε h0 h1 hm).costT := rfl
  have hbin : binEntropy b = negMulLog b + negMulLog (1 - b) :=
    binEntropy_eq_negMulLog_add_negMulLog_one_sub b
  rw [hdef, hT, hT₁, hT₂, hbin, ← hpd]
  linarith

theorem oneErasure_bound (h0 : 0 < ε) (h1 : ε < 1) (hm : 0 < m) :
    oneErasureProb ε m * (g.deficit - 4 * log 2) - 2 * binEntropy (oneErasureProb ε m) ≤
      (m : ℝ) * erasureDeficit ε m := by
  have hb0 : 0 ≤ oneErasureProb ε m := by
    unfold oneErasureProb
    have : 0 ≤ 1 - ε := by linarith
    positivity
  have hP := isLaw_erasure h0.le h1.le
  have hd := oneErasureBlock_deficit g ε h0.le h1.le hm
  have hpd := mul_le_mul_of_nonneg_left (parityDeficit_directed g hm) hb0
  have hT : T (power (erasure ε) m) ≤ (oneErasureBlock g ε h0.le h1.le hm).costT := T_le _
  have hMI : mutualInfo (oneErasureBlock g ε h0.le h1.le hm).μ
      (oneErasureBlock g ε h0.le h1.le hm).X (oneErasureBlock g ε h0.le h1.le hm).Y =
      M (power (erasure ε) m) :=
    (oneErasureBlock g ε h0.le h1.le hm).mutualInfo_source (isLaw_power hP m)
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have e : (m : ℝ) * erasureDeficit ε m = M (power (erasure ε) m) - T (power (erasure ε) m) := by
    unfold erasureDeficit deficitRate rate
    rw [M_power hP m, mul_sub, mul_div_assoc', mul_div_cancel_left₀ _ hm'.ne']
  have hdd : (oneErasureBlock g ε h0.le h1.le hm).ingletonDeficit =
      mutualInfo (oneErasureBlock g ε h0.le h1.le hm).μ (oneErasureBlock g ε h0.le h1.le hm).X
        (oneErasureBlock g ε h0.le h1.le hm).Y - (oneErasureBlock g ε h0.le h1.le hm).costT := rfl
  rw [e]
  linarith

end Block

end B0184
