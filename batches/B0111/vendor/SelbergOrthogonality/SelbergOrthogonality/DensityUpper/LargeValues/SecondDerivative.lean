module

public import SelbergOrthogonality.DensityUpper.LargeValues.KusminLandau

@[expose] public section

noncomputable section

namespace Selberg.LargeValues

theorem gap_of_step {d : ℕ → ℝ} {a b : ℕ} {lam : ℝ}
    (hstep : ∀ i, a ≤ i → i < b → lam ≤ d i - d (i + 1)) :
    ∀ k i, a ≤ i → i + k ≤ b → lam * k ≤ d i - d (i + k) := by
  intro k
  induction k with
  | zero => intro i _ _; simp
  | succ k ih =>
    intro i hi hk
    have h1 := ih i hi (by omega)
    have h2 := hstep (i + k) (by omega) (by omega)
    have e : i + (k + 1) = i + k + 1 := by omega
    rw [e]
    push_cast
    linarith

theorem floor_add_le_of_not_near {x β : ℝ} (h : ¬ ∃ q : ℤ, |x - q| < β) :
    (⌊x⌋ : ℝ) + β ≤ x ∧ x ≤ (⌊x⌋ : ℝ) + 1 - β := by
  push Not at h
  have h1 := h ⌊x⌋
  have h2 := h (⌊x⌋ + 1)
  have hf := Int.floor_le x
  have hf' := Int.lt_floor_add_one x
  push_cast at h2
  rw [abs_of_nonneg (by linarith)] at h1
  rw [abs_of_neg (by linarith)] at h2
  constructor <;> linarith

theorem not_near_of_mem {x β : ℝ} {q : ℤ} (h1 : (q : ℝ) + β ≤ x) (h2 : x ≤ (q : ℝ) + 1 - β) :
    ¬ ∃ p : ℤ, |x - p| < β := by
  rintro ⟨p, hp⟩
  rw [abs_lt] at hp
  rcases le_or_gt p q with hpq | hpq
  · have : (p : ℝ) ≤ q := by exact_mod_cast hpq
    linarith [hp.2]
  · have h' : q + 1 ≤ p := by omega
    have : (q : ℝ) + 1 ≤ p := by exact_mod_cast h'
    linarith [hp.1]

theorem finset_eq_Icc_of_convex {s : Finset ℕ} (hs : s.Nonempty)
    (hconv : ∀ x ∈ s, ∀ y ∈ s, ∀ z, x ≤ z → z ≤ y → z ∈ s) :
    s = Finset.Icc (s.min' hs) (s.max' hs) := by
  ext z
  rw [Finset.mem_Icc]
  constructor
  · intro hz
    exact ⟨Finset.min'_le s z hz, Finset.le_max' s z hz⟩
  · rintro ⟨h1, h2⟩
    exact hconv _ (Finset.min'_mem s hs) _ (Finset.max'_mem s hs) z h1 h2

theorem card_near_le {d : ℕ → ℝ} {a b : ℕ} {lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β)
    (hgap : ∀ k i, a ≤ i → i + k ≤ b → lam * k ≤ d i - d (i + k)) (q : ℤ) :
    ((Finset.filter (fun i => |d i - q| < β) (Finset.Icc a b)).card : ℝ) ≤ 2 * β / lam + 1 := by
  set s := Finset.filter (fun i => |d i - q| < β) (Finset.Icc a b) with hs_def
  have hpos : 0 ≤ 2 * β / lam := by positivity
  rcases s.eq_empty_or_nonempty with hs | hs
  · rw [hs, Finset.card_empty, Nat.cast_zero]
    linarith
  · set i0 := s.min' hs with hi0_def
    have hsub : s ⊆ Finset.Icc i0 (i0 + ⌊2 * β / lam⌋₊) := by
      intro j hj
      have hi0 := Finset.min'_mem s hs
      have hle : i0 ≤ j := Finset.min'_le s j hj
      rw [hs_def, Finset.mem_filter, Finset.mem_Icc] at hj
      rw [← hi0_def, hs_def, Finset.mem_filter, Finset.mem_Icc] at hi0
      rw [Finset.mem_Icc]
      refine ⟨hle, ?_⟩
      have g := hgap (j - i0) i0 hi0.1.1 (by omega)
      rw [show i0 + (j - i0) = j by omega] at g
      have a1 := abs_lt.mp hj.2
      have a2 := abs_lt.mp hi0.2
      have hreal : ((j - i0 : ℕ) : ℝ) ≤ 2 * β / lam := by
        rw [le_div_iff₀ hlam]
        nlinarith
      have := Nat.le_floor hreal
      omega
    have hcard : (Finset.Icc i0 (i0 + ⌊2 * β / lam⌋₊)).card = ⌊2 * β / lam⌋₊ + 1 := by
      rw [Nat.card_Icc]
      omega
    calc (s.card : ℝ) ≤ ((Finset.Icc i0 (i0 + ⌊2 * β / lam⌋₊)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ = (⌊2 * β / lam⌋₊ : ℝ) + 1 := by rw [hcard]; push_cast; ring
      _ ≤ 2 * β / lam + 1 := by linarith [Nat.floor_le hpos]

theorem int_card_Icc_cast {x y : ℤ} (h : x ≤ y + 1) :
    ((Finset.Icc x y).card : ℝ) = (y : ℝ) + 1 - x := by
  rw [Int.card_Icc]
  have h0 : 0 ≤ y + 1 - x := by omega
  have : (((y + 1 - x).toNat : ℕ) : ℤ) = y + 1 - x := Int.toNat_of_nonneg h0
  have h2 : (((y + 1 - x).toNat : ℕ) : ℝ) = ((y + 1 - x : ℤ) : ℝ) := by
    exact_mod_cast this
  rw [h2]
  push_cast
  ring

theorem second_derivative_sum_bound (f : ℕ → ℝ) (a b : ℕ) (β lam : ℝ) (hab : a ≤ b)
    (hβ : 0 < β) (hβ1 : β ≤ 1) (hlam : 0 < lam)
    (hstep : ∀ i, a ≤ i → i < b →
      lam ≤ (f (i + 1) - f i) - (f (i + 1 + 1) - f (i + 1))) :
    ‖∑ i ∈ Finset.Icc a b, phase (f i)‖ ≤
      ((f (a + 1) - f a) - (f (b + 1) - f b) + 3) * (2 / β + 2 * β / lam + 1) := by
  classical
  set d : ℕ → ℝ := fun i => f (i + 1) - f i with hd_def
  have hstep' : ∀ i, a ≤ i → i < b → lam ≤ d i - d (i + 1) := hstep
  have hgap := gap_of_step hstep'
  have hanti : ∀ i j, a ≤ i → i ≤ j → j ≤ b → d j ≤ d i := by
    intro i j hi hij hj
    have g := hgap (j - i) i hi (by omega)
    rw [show i + (j - i) = j by omega] at g
    have : 0 ≤ lam * ((j - i : ℕ) : ℝ) := by positivity
    linarith
  have hda : ∀ i ∈ Finset.Icc a b, d b ≤ d i ∧ d i ≤ d a := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    exact ⟨hanti i b hi.1 hi.2 le_rfl, hanti a i le_rfl hi.1 hi.2⟩
  have hfl : ⌊d b⌋ ≤ ⌊d a⌋ := Int.floor_le_floor (hanti a b le_rfl hab le_rfl)
  have hΔ : ((⌊d a⌋ : ℤ) : ℝ) - ⌊d b⌋ ≤ d a - d b + 1 := by
    linarith [Int.floor_le (d a), Int.lt_floor_add_one (d b)]
  have hΔ0 : (0 : ℝ) ≤ ((⌊d a⌋ : ℤ) : ℝ) - ⌊d b⌋ := by
    have : ((⌊d b⌋ : ℤ) : ℝ) ≤ ⌊d a⌋ := by exact_mod_cast hfl
    linarith
  set p : ℕ → Prop := fun i => ∃ q : ℤ, |d i - q| < β with hp_def
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc a b) p]
  have hE : ‖∑ i ∈ Finset.filter p (Finset.Icc a b), phase (f i)‖ ≤
      ((((⌊d a⌋ : ℤ) : ℝ) - ⌊d b⌋) + 2) * (2 * β / lam + 1) := by
    calc ‖∑ i ∈ Finset.filter p (Finset.Icc a b), phase (f i)‖
        ≤ ∑ i ∈ Finset.filter p (Finset.Icc a b), ‖phase (f i)‖ := norm_sum_le _ _
      _ = ((Finset.filter p (Finset.Icc a b)).card : ℝ) := by simp [phase_norm]
      _ ≤ (((Finset.Icc ⌊d b⌋ (⌊d a⌋ + 1)).biUnion
            (fun q : ℤ => Finset.filter (fun i => |d i - q| < β) (Finset.Icc a b))).card : ℝ) := by
          refine Nat.cast_le.mpr (Finset.card_le_card ?_)
          intro i hi
          rw [Finset.mem_filter] at hi
          obtain ⟨q, hq⟩ := hi.2
          rw [Finset.mem_biUnion]
          refine ⟨q, ?_, Finset.mem_filter.mpr ⟨hi.1, hq⟩⟩
          obtain ⟨h1, h2⟩ := hda i hi.1
          rw [abs_lt] at hq
          have f1 := Int.floor_le (d b)
          have f2 := Int.lt_floor_add_one (d a)
          have c1 : ((⌊d b⌋ : ℤ) : ℝ) - 1 < q := by linarith
          have c2 : (q : ℝ) < ((⌊d a⌋ : ℤ) : ℝ) + 2 := by linarith
          have c1' : ⌊d b⌋ - 1 < q := by exact_mod_cast c1
          have c2' : q < ⌊d a⌋ + 2 := by exact_mod_cast c2
          rw [Finset.mem_Icc]
          omega
      _ ≤ ∑ q ∈ Finset.Icc ⌊d b⌋ (⌊d a⌋ + 1),
            ((Finset.filter (fun i => |d i - q| < β) (Finset.Icc a b)).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ q ∈ Finset.Icc ⌊d b⌋ (⌊d a⌋ + 1), (2 * β / lam + 1) :=
          Finset.sum_le_sum (fun q _ => card_near_le hlam hβ hgap q)
      _ = ((((⌊d a⌋ : ℤ) : ℝ) - ⌊d b⌋) + 2) * (2 * β / lam + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul, int_card_Icc_cast (by omega)]
          push_cast
          ring
  have hM : ‖∑ i ∈ Finset.filter (fun i => ¬ p i) (Finset.Icc a b), phase (f i)‖ ≤
      ((((⌊d a⌋ : ℤ) : ℝ) - ⌊d b⌋) + 1) * (2 / β) := by
    set M := Finset.filter (fun i => ¬ p i) (Finset.Icc a b) with hM_def
    have hmaps : ∀ i ∈ M, ⌊d i⌋ ∈ Finset.Icc ⌊d b⌋ ⌊d a⌋ := by
      intro i hi
      rw [hM_def, Finset.mem_filter] at hi
      rw [Finset.mem_Icc]
      exact ⟨Int.floor_le_floor (hda i hi.1).1, Int.floor_le_floor (hda i hi.1).2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfib : ∀ q : ℤ, ‖∑ i ∈ Finset.filter (fun i => ⌊d i⌋ = q) M, phase (f i)‖ ≤ 2 / β := by
      intro q
      set Mq := Finset.filter (fun i => ⌊d i⌋ = q) M with hMq_def
      rcases Mq.eq_empty_or_nonempty with h | h
      · rw [h, Finset.sum_empty, norm_zero]
        positivity
      · have hmem : ∀ i ∈ Mq, a ≤ i ∧ i ≤ b ∧ (q : ℝ) + β ≤ d i ∧ d i ≤ (q : ℝ) + 1 - β := by
          intro i hi
          rw [hMq_def, Finset.mem_filter, hM_def, Finset.mem_filter, Finset.mem_Icc] at hi
          have hn := floor_add_le_of_not_near hi.1.2
          rw [hi.2] at hn
          exact ⟨hi.1.1.1, hi.1.1.2, hn.1, hn.2⟩
        have hconv : ∀ x ∈ Mq, ∀ y ∈ Mq, ∀ z, x ≤ z → z ≤ y → z ∈ Mq := by
          intro x hx y hy z hxz hzy
          obtain ⟨hx1, hx2, hx3, hx4⟩ := hmem x hx
          obtain ⟨hy1, hy2, hy3, hy4⟩ := hmem y hy
          have e1 : d z ≤ d x := hanti x z hx1 hxz (by omega)
          have e2 : d y ≤ d z := hanti z y (by omega) hzy hy2
          have lo : (q : ℝ) + β ≤ d z := by linarith
          have hi' : d z ≤ (q : ℝ) + 1 - β := by linarith
          rw [hMq_def, Finset.mem_filter, hM_def, Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨⟨by omega, by omega⟩, not_near_of_mem lo hi'⟩, ?_⟩
          rw [Int.floor_eq_iff]
          constructor <;> linarith
        have hEq := finset_eq_Icc_of_convex h hconv
        have hin : ∀ i, Mq.min' h ≤ i → i ≤ Mq.max' h → i ∈ Mq := by
          intro i h1 h2
          rw [hEq, Finset.mem_Icc]
          exact ⟨h1, h2⟩
        rw [hEq]
        refine first_derivative_sum_bound_Icc f _ _ β q hβ ?_ ?_ ?_
        · intro i h1 h2
          exact (hmem i (hin i h1 h2)).2.2.1
        · intro i h1 h2
          exact (hmem i (hin i h1 h2)).2.2.2
        · right
          intro x hx y hy hxy
          rw [Set.mem_Icc] at hx hy
          have := hmem x (hin x hx.1 hx.2)
          have := hmem y (hin y hy.1 hy.2)
          exact hanti x y (by omega) hxy (by omega)
    calc ‖∑ q ∈ Finset.Icc ⌊d b⌋ ⌊d a⌋, ∑ i ∈ Finset.filter (fun i => ⌊d i⌋ = q) M, phase (f i)‖
        ≤ ∑ q ∈ Finset.Icc ⌊d b⌋ ⌊d a⌋,
            ‖∑ i ∈ Finset.filter (fun i => ⌊d i⌋ = q) M, phase (f i)‖ := norm_sum_le _ _
      _ ≤ ∑ q ∈ Finset.Icc ⌊d b⌋ ⌊d a⌋, 2 / β := Finset.sum_le_sum (fun q _ => hfib q)
      _ = ((((⌊d a⌋ : ℤ) : ℝ) - ⌊d b⌋) + 1) * (2 / β) := by
          rw [Finset.sum_const, nsmul_eq_mul, int_card_Icc_cast (by omega)]
          ring
  have hb1 : 0 ≤ 2 / β := by positivity
  have hb2 : 0 ≤ 2 * β / lam := by positivity
  calc ‖∑ i ∈ Finset.filter p (Finset.Icc a b), phase (f i) +
        ∑ i ∈ Finset.filter (fun i => ¬ p i) (Finset.Icc a b), phase (f i)‖
      ≤ ‖∑ i ∈ Finset.filter p (Finset.Icc a b), phase (f i)‖ +
        ‖∑ i ∈ Finset.filter (fun i => ¬ p i) (Finset.Icc a b), phase (f i)‖ := norm_add_le _ _
    _ ≤ ((((⌊d a⌋ : ℤ) : ℝ) - ⌊d b⌋) + 2) * (2 * β / lam + 1) +
        ((((⌊d a⌋ : ℤ) : ℝ) - ⌊d b⌋) + 1) * (2 / β) := add_le_add hE hM
    _ ≤ (d a - d b + 3) * (2 / β + 2 * β / lam + 1) := by nlinarith
    _ = ((f (a + 1) - f a) - (f (b + 1) - f b) + 3) * (2 / β + 2 * β / lam + 1) := rfl

end Selberg.LargeValues
