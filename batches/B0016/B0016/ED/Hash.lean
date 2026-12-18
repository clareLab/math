module

public import B0016.Info.Entropy
public import B0016.Defs.Circuit
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

namespace B0016

open B0016.Statements Finset

section Distr

variable {κ α γ : Type} [Fintype κ] [Fintype α] [Fintype γ]

def cp (p : α → ℝ) : ℝ := ∑ a, p a ^ 2

def PairIndep [DecidableEq γ] (H : κ → α → γ) : Prop :=
  ∀ x x', x ≠ x' → ∀ y y',
    (univ.filter fun k => H k x = y ∧ H k x' = y').card * Fintype.card γ ^ 2 = Fintype.card κ

def Universal [DecidableEq γ] (H : κ → α → γ) : Prop :=
  ∀ x x', x ≠ x' → (univ.filter fun k => H k x = H k x').card * Fintype.card γ = Fintype.card κ

noncomputable def hashDistr [DecidableEq γ] (H : κ → α → γ) (p : α → ℝ) : κ × γ → ℝ :=
  fun z => (∑ x, if H z.1 x = z.2 then p x else 0) / Fintype.card κ

omit [Fintype α] in
theorem PairIndep.universal [DecidableEq γ] {H : κ → α → γ} (h : PairIndep H) :
    Universal H := by
  intro x x' hx
  have hc : (univ.filter fun k => H k x = H k x').card =
      ∑ y, (univ.filter fun k => H k x = y ∧ H k x' = y).card := by
    rw [card_eq_sum_card_fiberwise (f := fun k => H k x) (t := univ) (by intro k _; simp)]
    refine sum_congr rfl fun y _ => ?_
    congr 1
    ext k
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2, h1.symm.trans h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1.trans h2.symm, h1⟩
  rcases Nat.eq_zero_or_pos (Fintype.card γ) with h0 | hY
  · have : IsEmpty γ := Fintype.card_eq_zero_iff.1 h0
    have : IsEmpty κ := ⟨fun k => isEmptyElim (H k x)⟩
    simp
  · apply Nat.eq_of_mul_eq_mul_right hY
    rw [hc, mul_assoc, ← sq, sum_mul, sum_congr rfl fun y _ => h x x' hx y y, sum_const,
      card_univ, smul_eq_mul, mul_comm]

omit [Fintype γ] in
theorem hashDistr_nonneg [DecidableEq γ] (H : κ → α → γ) {p : α → ℝ} (hp : ∀ a, 0 ≤ p a)
    (z : κ × γ) : 0 ≤ hashDistr H p z :=
  div_nonneg (sum_nonneg fun x _ => by split_ifs <;> simp [hp x]) (Nat.cast_nonneg _)

theorem hashDistr_isDistr [Nonempty κ] [DecidableEq γ] (H : κ → α → γ) {p : α → ℝ}
    (hp : IsDistr p) : IsDistr (hashDistr H p) := by
  refine ⟨hashDistr_nonneg H hp.1, ?_⟩
  have hK : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  have h1 : ∀ k, ∑ y, (∑ x, if H k x = y then p x else 0) = 1 := by
    intro k
    rw [sum_comm]
    simp [hp.2]
  rw [Fintype.sum_prod_type]
  simp only [hashDistr]
  simp only [← sum_div, h1, sum_const, card_univ, nsmul_eq_mul]
  field_simp

theorem sum_sq_fiber (f : α → γ) [DecidableEq γ] (p : α → ℝ) :
    ∑ y, (∑ x, if f x = y then p x else 0) ^ 2 =
      ∑ x, ∑ x', if f x = f x' then p x * p x' else 0 := by
  simp_rw [sq, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x' _ => ?_
  rw [sum_eq_single (f x)]
  · by_cases h : f x = f x'
    · simp [h]
    · simp [h, Ne.symm h]
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

theorem sum_sq_hashDistr_le [Nonempty κ] [Nonempty γ] [DecidableEq γ] {H : κ → α → γ}
    (hH : Universal H) {p : α → ℝ} (hp : IsDistr p) :
    ∑ z, hashDistr H p z ^ 2 ≤ (cp p + 1 / Fintype.card γ) / Fintype.card κ := by
  classical
  have hK : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  have hY : (0 : ℝ) < Fintype.card γ := Nat.cast_pos.2 Fintype.card_pos
  have h1 : ∑ z, hashDistr H p z ^ 2 =
      (∑ k, ∑ y, (∑ x, if H k x = y then p x else 0) ^ 2) / (Fintype.card κ : ℝ) ^ 2 := by
    rw [Fintype.sum_prod_type, sum_div]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_div]
    refine sum_congr rfl fun y _ => ?_
    simp only [hashDistr, div_pow]
  have h2 : ∑ k, ∑ y, (∑ x, if H k x = y then p x else 0) ^ 2 =
      ∑ x, ∑ x', ((univ.filter fun k => H k x = H k x').card : ℝ) * (p x * p x') := by
    rw [sum_congr rfl fun k _ => sum_sq_fiber (H k) p, sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun x' _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hc : ∀ x x', ((univ.filter fun k => H k x = H k x').card : ℝ) ≤
      Fintype.card κ / Fintype.card γ + if x = x' then (Fintype.card κ : ℝ) else 0 := by
    intro x x'
    by_cases hx : x = x'
    · subst hx
      have e : ((univ.filter fun k => H k x = H k x).card : ℝ) = Fintype.card κ := by simp
      rw [e]
      simp only [↓reduceIte]
      have : (0 : ℝ) ≤ Fintype.card κ / Fintype.card γ := by positivity
      linarith
    · simp only [hx, ↓reduceIte, add_zero]
      rw [le_div_iff₀ hY]
      exact_mod_cast (hH x x' hx).le
  have h3 : ∑ x, ∑ x', ((univ.filter fun k => H k x = H k x').card : ℝ) * (p x * p x') ≤
      ∑ x, ∑ x', (Fintype.card κ / Fintype.card γ + if x = x' then (Fintype.card κ : ℝ) else 0) *
        (p x * p x') :=
    sum_le_sum fun x _ => sum_le_sum fun x' _ =>
      mul_le_mul_of_nonneg_right (hc x x') (mul_nonneg (hp.1 x) (hp.1 x'))
  have e1 : ∑ x, ∑ x', (Fintype.card κ / Fintype.card γ : ℝ) * (p x * p x') =
      Fintype.card κ / Fintype.card γ := by
    have : ∑ x, ∑ x', (Fintype.card κ / Fintype.card γ : ℝ) * (p x * p x') =
        (Fintype.card κ / Fintype.card γ : ℝ) * ((∑ x, p x) * ∑ x', p x') := by
      rw [sum_mul_sum, mul_sum]
      simp_rw [mul_sum]
    rw [this, hp.2]
    ring
  have e2 : ∑ x, ∑ x', (if x = x' then (Fintype.card κ : ℝ) else 0) * (p x * p x') =
      Fintype.card κ * cp p := by
    simp [ite_mul, cp, sq, mul_sum]
  have h4 : ∑ x, ∑ x', (Fintype.card κ / Fintype.card γ + if x = x' then (Fintype.card κ : ℝ)
      else 0) * (p x * p x') = Fintype.card κ / Fintype.card γ + Fintype.card κ * cp p := by
    simp only [add_mul, sum_add_distrib]
    rw [e1, e2]
  rw [h1, h2]
  calc _ ≤ (Fintype.card κ / Fintype.card γ + Fintype.card κ * cp p) /
        (Fintype.card κ : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right (h3.trans_eq h4) (by positivity)
    _ = _ := by
        field_simp
        ring

theorem tvd_hashDistr_le [Nonempty κ] [Nonempty γ] [DecidableEq γ] {H : κ → α → γ}
    (hH : Universal H) {p : α → ℝ} (hp : IsDistr p) :
    tvd (hashDistr H p) (prodDistr (uniform κ) (uniform γ)) ≤ √(Fintype.card γ * cp p) / 2 := by
  have hK : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  have hY : (0 : ℝ) < Fintype.card γ := Nat.cast_pos.2 Fintype.card_pos
  have hq := hashDistr_isDistr H hp
  have hu : ∀ z, prodDistr (uniform κ) (uniform γ) z =
      1 / ((Fintype.card κ : ℝ) * Fintype.card γ) := by
    intro z
    simp only [prodDistr, uniform]
    rw [one_div_mul_one_div]
  unfold tvd
  simp_rw [hu]
  have hs : ∑ z, (hashDistr H p z - 1 / ((Fintype.card κ : ℝ) * Fintype.card γ)) ^ 2 =
      ∑ z, hashDistr H p z ^ 2 - 1 / ((Fintype.card κ : ℝ) * Fintype.card γ) := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib]
    rw [← sum_mul, ← mul_sum, hq.2, sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul]
    push_cast
    field_simp
    ring
  have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (κ × γ)))
    (f := fun z => |hashDistr H p z - 1 / ((Fintype.card κ : ℝ) * Fintype.card γ)|)
  simp only [sq_abs, card_univ, Fintype.card_prod] at hcs
  have hb := sum_sq_hashDistr_le hH hp
  have key : (∑ z, |hashDistr H p z - 1 / ((Fintype.card κ : ℝ) * Fintype.card γ)|) ^ 2 ≤
      Fintype.card γ * cp p := by
    calc _ ≤ ((Fintype.card κ * Fintype.card γ : ℕ) : ℝ) *
          ∑ z, (hashDistr H p z - 1 / ((Fintype.card κ : ℝ) * Fintype.card γ)) ^ 2 := hcs
      _ = (Fintype.card κ : ℝ) * Fintype.card γ *
          (∑ z, hashDistr H p z ^ 2 - 1 / ((Fintype.card κ : ℝ) * Fintype.card γ)) := by
          rw [hs]
          push_cast
          ring
      _ ≤ (Fintype.card κ : ℝ) * Fintype.card γ *
          ((cp p + 1 / Fintype.card γ) / Fintype.card κ -
            1 / ((Fintype.card κ : ℝ) * Fintype.card γ)) := by
          gcongr
      _ = Fintype.card γ * cp p := by
          field_simp
          ring
  have := Real.abs_le_sqrt key
  have := le_abs_self (∑ z, |hashDistr H p z - 1 / ((Fintype.card κ : ℝ) * Fintype.card γ)|)
  linarith

theorem tvd_ge_of_support {p q : α → ℝ} (hp : IsDistr p) (hq : IsDistr q) (S : Finset α)
    (hS : ∀ a, a ∉ S → p a = 0) : 1 - ∑ a ∈ S, q a ≤ tvd p q := by
  classical
  have h1 := sum_add_sum_compl S p
  have h2 := sum_add_sum_compl S q
  have h3 : ∑ a ∈ Sᶜ, p a = 0 := sum_eq_zero fun a ha => hS a (mem_compl.1 ha)
  have h4 : ∑ a ∈ S, (p a - q a) ≤ ∑ a ∈ S, |p a - q a| :=
    sum_le_sum fun a _ => le_abs_self _
  have h5 : ∑ a ∈ Sᶜ, (q a - p a) ≤ ∑ a ∈ Sᶜ, |p a - q a| :=
    sum_le_sum fun a _ => by rw [abs_sub_comm]; exact le_abs_self _
  have h6 := sum_add_sum_compl S fun a => |p a - q a|
  rw [sum_sub_distrib] at h4 h5
  unfold tvd
  linarith [hp.2, hq.2]

theorem tvd_hashDistr_ge [Nonempty κ] [Nonempty γ] [DecidableEq κ] [DecidableEq γ]
    (H : κ → α → γ) {p : α → ℝ} (hp : IsDistr p) (S : Finset α) (hS : ∀ a, a ∉ S → p a = 0) :
    1 - (S.card : ℝ) / Fintype.card γ ≤
      tvd (hashDistr H p) (prodDistr (uniform κ) (uniform γ)) := by
  have hK : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  have hY : (0 : ℝ) < Fintype.card γ := Nat.cast_pos.2 Fintype.card_pos
  set T := ((univ : Finset κ) ×ˢ S).image fun z => (z.1, H z.1 z.2) with hTdef
  have hT : ∀ z, z ∉ T → hashDistr H p z = 0 := by
    intro z hzr
    obtain ⟨k, y⟩ := z
    simp only [hashDistr]
    rw [sum_eq_zero, zero_div]
    intro x _
    split_ifs with h
    · by_cases hx : x ∈ S
      · exfalso
        apply hzr
        rw [hTdef, mem_image]
        exact ⟨(k, x), mem_product.2 ⟨mem_univ _, hx⟩, by simp [h]⟩
      · exact hS x hx
    · rfl
  have h := tvd_ge_of_support (hashDistr_isDistr H hp)
    ((isDistr_uniform (α := κ)).prodDistr (isDistr_uniform (α := γ))) T hT
  have hcard : (T.card : ℝ) ≤ Fintype.card κ * S.card := by
    have := card_image_le (s := (univ : Finset κ) ×ˢ S) (f := fun z => (z.1, H z.1 z.2))
    rw [card_product, card_univ] at this
    exact_mod_cast this
  have e : ∑ z ∈ T, prodDistr (uniform κ) (uniform γ) z =
      (T.card : ℝ) / (Fintype.card κ * Fintype.card γ) := by
    simp only [prodDistr, uniform, sum_const, nsmul_eq_mul]
    field_simp
  rw [e] at h
  have : (T.card : ℝ) / (Fintype.card κ * Fintype.card γ) ≤ (S.card : ℝ) / Fintype.card γ := by
    rw [div_le_div_iff₀ (by positivity) hY]
    calc (T.card : ℝ) * Fintype.card γ ≤ Fintype.card κ * S.card * Fintype.card γ :=
          mul_le_mul_of_nonneg_right hcard hY.le
      _ = S.card * (Fintype.card κ * Fintype.card γ) := by ring
  linarith

theorem card_div_two_pow_le {ℓ Δ n : ℕ} (hΔ : Δ ≤ ℓ) (hn : n ≤ 2 ^ (ℓ - Δ)) :
    (n : ℝ) / 2 ^ ℓ ≤ 1 / 2 ^ Δ := by
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have e : (2 : ℝ) ^ ℓ = 2 ^ (ℓ - Δ) * 2 ^ Δ := by
    rw [← pow_add, Nat.sub_add_cancel hΔ]
  rw [e]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)

end Distr

section Toeplitz

variable {ℓ L : ℕ}

def toepLin (ℓ L : ℕ) (k : Fin (keyLen ℓ L) → Bool) (d : Fin L → Bool) : Fin ℓ → Bool :=
  fun o => ∑ r : Fin L,
    k ⟨o.1 + r.1, by have := o.2; have := r.2; unfold keyLen; omega⟩ * d r

def toep (ℓ L : ℕ) (k : Fin (keyLen ℓ L) → Bool) (x : Fin L → Bool) : Fin ℓ → Bool :=
  fun o => toepLin ℓ L k x o + k ⟨ℓ + L + o.1, by have := o.2; unfold keyLen; omega⟩

def offKey (ℓ L : ℕ) (y : Fin ℓ → Bool) : Fin (keyLen ℓ L) → Bool :=
  fun j => if h : ℓ + L ≤ j.1 then
    y ⟨j.1 - (ℓ + L), by have := j.2; unfold keyLen at this; omega⟩ else 0

def shiftKey (ℓ L r₀ : ℕ) (s : Fin ℓ → Bool) : Fin (keyLen ℓ L) → Bool :=
  fun j => if h : r₀ ≤ j.1 ∧ j.1 - r₀ < ℓ then s ⟨j.1 - r₀, h.2⟩ else 0

theorem bfun_add_self {ι : Type} (a : ι → Bool) : a + a = 0 := by
  funext i
  show a i + a i = 0
  cases a i <;> rfl

theorem bfun_eq_of_add_eq_zero {ι : Type} {a b : ι → Bool} (h : a + b = 0) : a = b := by
  funext i
  have := congrFun h i
  revert this
  show a i + b i = 0 → a i = b i
  cases a i <;> cases b i <;> decide

theorem toepLin_add_left (k k' : Fin (keyLen ℓ L) → Bool) (d : Fin L → Bool) :
    toepLin ℓ L (k + k') d = toepLin ℓ L k d + toepLin ℓ L k' d := by
  funext o
  simp only [toepLin, Pi.add_apply, add_mul, sum_add_distrib]

theorem toepLin_add_right (k : Fin (keyLen ℓ L) → Bool) (d d' : Fin L → Bool) :
    toepLin ℓ L k (d + d') = toepLin ℓ L k d + toepLin ℓ L k d' := by
  funext o
  simp only [toepLin, Pi.add_apply, mul_add, sum_add_distrib]

theorem toep_add (k k' : Fin (keyLen ℓ L) → Bool) (x : Fin L → Bool) :
    toep ℓ L (k + k') x = toep ℓ L k x + toep ℓ L k' x := by
  funext o
  simp only [toep, toepLin_add_left, Pi.add_apply]
  abel

theorem toep_add_toep (k : Fin (keyLen ℓ L) → Bool) (x x' : Fin L → Bool) :
    toep ℓ L k x + toep ℓ L k x' = toepLin ℓ L k (x + x') := by
  funext o
  simp only [toep, toepLin_add_right, Pi.add_apply]
  rw [add_add_add_comm, BooleanRing.add_self, add_zero]

theorem toep_offKey (y : Fin ℓ → Bool) (x : Fin L → Bool) : toep ℓ L (offKey ℓ L y) x = y := by
  funext o
  simp only [toep, toepLin, offKey]
  rw [sum_eq_zero, zero_add]
  · have hle : ℓ + L ≤ ℓ + L + o.1 := Nat.le_add_right _ _
    simp [hle]
  · intro r _
    have hr : ¬ ℓ + L ≤ o.1 + r.1 := by have := o.2; have := r.2; omega
    simp [hr]

theorem shiftKey_add (r₀ : ℕ) (s s' : Fin ℓ → Bool) :
    shiftKey ℓ L r₀ (s + s') = shiftKey ℓ L r₀ s + shiftKey ℓ L r₀ s' := by
  funext j
  simp only [shiftKey, Pi.add_apply]
  split_ifs <;> rfl

theorem shiftKey_apply_add (r₀ : ℕ) (s : Fin ℓ → Bool) (o : Fin ℓ) (h : o.1 + r₀ < keyLen ℓ L) :
    shiftKey ℓ L r₀ s ⟨o.1 + r₀, h⟩ = s o := by
  have hc : r₀ ≤ o.1 + r₀ ∧ o.1 + r₀ - r₀ < ℓ := ⟨by omega, by simp⟩
  simp [shiftKey, hc]

theorem shiftKey_eq_zero (r₀ : ℕ) (s : Fin ℓ → Bool) (j : Fin (keyLen ℓ L))
    (h : ∀ i : Fin ℓ, i.1 + r₀ = j.1 → s i = false) : shiftKey ℓ L r₀ s j = 0 := by
  simp only [shiftKey]
  split_ifs with hj
  · exact h _ (by simp only; omega)
  · rfl

theorem toepLin_shiftKey_ne {d : Fin L → Bool} {r₀ : Fin L} (hd : d r₀ = true)
    (hmax : ∀ r, d r = true → r.1 ≤ r₀.1) {s : Fin ℓ → Bool} (hs : s ≠ 0) :
    toepLin ℓ L (shiftKey ℓ L r₀.1 s) d ≠ 0 := by
  have hne : (univ.filter fun i => s i = true).Nonempty := by
    by_contra hn
    apply hs
    funext i
    by_contra hi
    exact hn ⟨i, mem_filter.2 ⟨mem_univ _, by simpa [Bool.zero_eq_false] using hi⟩⟩
  obtain ⟨o, ho, hmin⟩ : ∃ o : Fin ℓ, s o = true ∧ ∀ i, s i = true → o.1 ≤ i.1 :=
    ⟨_, (mem_filter.1 (min'_mem _ hne)).2,
      fun i hi => by
        have := min'_le (univ.filter fun j => s j = true) i (mem_filter.2 ⟨mem_univ _, hi⟩)
        exact this⟩
  intro h
  have h1 := congrFun h o
  simp only [toepLin, Pi.zero_apply] at h1
  rw [sum_eq_single r₀, shiftKey_apply_add, ho, hd] at h1
  · exact absurd h1 (by decide)
  · intro r _ hr
    by_cases hdr : d r = true
    · have hlt : r.1 < r₀.1 := lt_of_le_of_ne (hmax r hdr) fun e => hr (Fin.ext e)
      rw [shiftKey_eq_zero, zero_mul]
      intro i hi
      cases hsi : s i
      · rfl
      · have := hmin i hsi
        simp only at hi
        omega
    · have : d r = false := by simpa using hdr
      rw [this]
      exact mul_zero _
  · simp

theorem toepLin_surj {d : Fin L → Bool} (hd : d ≠ 0) (z : Fin ℓ → Bool) :
    ∃ k, toepLin ℓ L k d = z := by
  have hne : (univ.filter fun r => d r = true).Nonempty := by
    by_contra hn
    apply hd
    funext i
    by_contra hi
    exact hn ⟨i, mem_filter.2 ⟨mem_univ _, by simpa [Bool.zero_eq_false] using hi⟩⟩
  obtain ⟨r₀, hr₀, hmax⟩ : ∃ r₀ : Fin L, d r₀ = true ∧ ∀ r, d r = true → r.1 ≤ r₀.1 :=
    ⟨_, (mem_filter.1 (max'_mem _ hne)).2,
      fun r hr => by
        have := le_max' (univ.filter fun j => d j = true) r (mem_filter.2 ⟨mem_univ _, hr⟩)
        exact this⟩
  have hinj : Function.Injective fun s : Fin ℓ → Bool => toepLin ℓ L (shiftKey ℓ L r₀.1 s) d := by
    intro s s' h
    simp only at h
    by_contra hss
    apply toepLin_shiftKey_ne hr₀ hmax (s := s + s')
    · intro h0
      exact hss (bfun_eq_of_add_eq_zero h0)
    · rw [shiftKey_add, toepLin_add_left, h, bfun_add_self]
  obtain ⟨s, hs⟩ := Finite.injective_iff_surjective.1 hinj z
  exact ⟨shiftKey ℓ L r₀.1 s, hs⟩

theorem toep_surj {x x' : Fin L → Bool} (hx : x ≠ x') (y y' : Fin ℓ → Bool) :
    ∃ k, toep ℓ L k x = y ∧ toep ℓ L k x' = y' := by
  have hd : x + x' ≠ 0 := fun h => hx (bfun_eq_of_add_eq_zero h)
  obtain ⟨t, ht⟩ := toepLin_surj (ℓ := ℓ) hd (y + y')
  refine ⟨t + offKey ℓ L (toep ℓ L t x + y), ?_, ?_⟩
  · rw [toep_add, toep_offKey, ← add_assoc, bfun_add_self, zero_add]
  · rw [toep_add, toep_offKey]
    have h := toep_add_toep t x x'
    rw [ht] at h
    funext o
    have h' := congrFun h o
    simp only [Pi.add_apply] at h' ⊢
    revert h'
    generalize toep ℓ L t x o = a
    generalize toep ℓ L t x' o = b
    generalize y o = c
    generalize y' o = e
    cases a <;> cases b <;> cases c <;> cases e <;> decide

theorem card_fiber_of_surj {V W : Type} [AddCommGroup V] [Fintype V] [AddCommGroup W]
    [Fintype W] [DecidableEq W] (f : V →+ W) (hf : Function.Surjective f) (w : W) :
    (univ.filter fun v => f v = w).card * Fintype.card W = Fintype.card V := by
  have h : ∀ w, (univ.filter fun v => f v = w).card = (univ.filter fun v => f v = 0).card := by
    intro w
    obtain ⟨v₀, hv₀⟩ := hf w
    apply card_equiv (Equiv.subRight v₀)
    intro v
    simp [map_sub, hv₀, sub_eq_zero]
  have := card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ) (by intro v _; simp)
  rw [card_univ, sum_congr rfl fun w _ => h w, sum_const, card_univ, smul_eq_mul] at this
  rw [h w, this, mul_comm]

def toepHom (ℓ L : ℕ) (x x' : Fin L → Bool) :
    (Fin (keyLen ℓ L) → Bool) →+ (Fin ℓ → Bool) × (Fin ℓ → Bool) :=
  AddMonoidHom.mk' (fun k => (toep ℓ L k x, toep ℓ L k x'))
    (fun a b => by simp only [toep_add, Prod.mk_add_mk])

theorem toep_pairIndep : PairIndep (toep ℓ L) := by
  intro x x' hx y y'
  have h := card_fiber_of_surj (toepHom ℓ L x x')
    (fun w => (toep_surj hx w.1 w.2).imp fun k hk => Prod.ext hk.1 hk.2) (y, y')
  have e : (univ.filter fun k => toepHom ℓ L x x' k = (y, y')) =
      univ.filter fun k => toep ℓ L k x = y ∧ toep ℓ L k x' = y' := by
    ext k
    simp only [mem_filter, mem_univ, true_and]
    exact Prod.ext_iff
  rw [e, Fintype.card_prod, ← sq] at h
  exact h

theorem toep_universal : Universal (toep ℓ L) := toep_pairIndep.universal

theorem tvd_toep_le {p : (Fin L → Bool) → ℝ} (hp : IsDistr p) :
    tvd (hashDistr (toep ℓ L) p) (prodDistr (uniform (Fin (keyLen ℓ L) → Bool))
      (uniform (Fin ℓ → Bool))) ≤ √(2 ^ ℓ * cp p) / 2 := by
  have h := tvd_hashDistr_le (toep_universal (ℓ := ℓ) (L := L)) hp
  simp only [Fintype.card_pi, Fintype.card_bool, prod_const, card_univ, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat] at h
  exact h

theorem tvd_toep_ge {Δ : ℕ} (hΔ : Δ ≤ ℓ) {p : (Fin L → Bool) → ℝ} (hp : IsDistr p)
    (S : Finset (Fin L → Bool)) (hS : ∀ a, a ∉ S → p a = 0) (hc : S.card ≤ 2 ^ (ℓ - Δ)) :
    1 - 1 / 2 ^ Δ ≤ tvd (hashDistr (toep ℓ L) p) (prodDistr (uniform (Fin (keyLen ℓ L) → Bool))
      (uniform (Fin ℓ → Bool))) := by
  have h := tvd_hashDistr_ge (toep ℓ L) hp S hS
  have h2 := card_div_two_pow_le hΔ hc
  simp only [Fintype.card_pi, Fintype.card_bool, prod_const, card_univ, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat] at h
  linarith

end Toeplitz

end B0016
