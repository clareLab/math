module

public import B0016.Field.Frame
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace B0016

open Finset

section Contrast

variable {Ω T : Type} [Fintype Ω] [Fintype T]

theorem orthogonal_sum (v : T → Ω → ℝ)
    (orth : ∀ i j, i ≠ j → ∑ w, v i w * v j w = 0) :
    ∑ w, (∑ i, v i w) ^ 2 = ∑ i, ∑ w, (v i w) ^ 2 := by
  classical
  simp only [sq, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  exact sum_eq_single_of_mem i (mem_univ i)
    (fun j _ hji => orth j i hji)

theorem lower_tail (v : T → Ω → ℝ)
    (orth : ∀ i j, i ≠ j → ∑ w, v i w * v j w = 0)
    (bad : Finset Ω) (g : ℝ) (hg : 0 ≤ g)
    (miss : ∀ w ∈ bad, (∑ i, v i w) ≤ -g) :
    (bad.card : ℝ) * g ^ 2 ≤ ∑ i, ∑ w, (v i w) ^ 2 := by
  rw [← orthogonal_sum v orth]
  calc
    _ = ∑ _w ∈ bad, g ^ 2 := by simp
    _ ≤ ∑ w ∈ bad, (∑ i, v i w) ^ 2 := by
      apply sum_le_sum
      intro w hw
      have h := miss w hw
      nlinarith [mul_nonneg (show 0 ≤ -(∑ i, v i w) - g by linarith)
        (show 0 ≤ -(∑ i, v i w) + g by linarith)]
    _ ≤ _ := sum_le_univ_sum_of_nonneg fun w => sq_nonneg _

theorem single_probe {a b : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1) :
    (a - b) ^ 2 ≤ a + b := by
  nlinarith [mul_nonneg ha hb]

theorem centering (v : Ω → ℝ) (μ : ℝ) (h : ∑ w, v w = Fintype.card Ω * μ) :
    ∑ w, (v w - μ) ^ 2 ≤ ∑ w, (v w) ^ 2 := by
  have he (w : Ω) : (v w - μ) ^ 2 = (v w) ^ 2 - (2 * μ) * v w + μ ^ 2 := by ring
  simp_rw [he]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, h, sum_const, card_univ, nsmul_eq_mul]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card Ω)) (sq_nonneg μ)]

theorem tail_constant {p U V eta : ℝ} (hp : 0 ≤ p) (hU : 0 < U)
    (hη : 0 < eta) (hV : V ≤ (1 - eta) * U)
    (tail : p * ((U - V) / 2) ^ 2 ≤ U + V) :
    p * (eta ^ 2 * U) ≤ 8 := by
  have h1 : eta * U ≤ U - V := by linarith
  have h2 : (eta * U) ^ 2 ≤ (U - V) ^ 2 := by
    exact pow_le_pow_left₀ (mul_pos hη hU).le h1 2
  have h3 := mul_le_mul_of_nonneg_left h2 hp
  have h4 : V ≤ U := by nlinarith [mul_pos hη hU]
  apply le_of_mul_le_mul_right _ hU
  nlinarith

theorem one_gray {x a b : ℝ}
    (h₁ : |x - 4 * a| ≤ 1) (h₂ : |x - 4 * b| ≤ 1) : |a - b| < 1 := by
  rw [abs_le] at h₁ h₂
  rw [abs_lt]
  constructor <;> linarith

end Contrast

noncomputable def avgOf {α : Type} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ a, f a) / Fintype.card α

noncomputable def fracOf {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] : ℝ :=
  ((univ.filter p).card : ℝ) / Fintype.card α

theorem fracOf_nonneg {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
    0 ≤ fracOf p :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem avgOf_le {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) (M : ℝ)
    (h : ∀ a, f a ≤ M) : avgOf f ≤ M := by
  have hα : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  unfold avgOf
  rw [div_le_iff₀ hα]
  calc ∑ a, f a ≤ ∑ _a : α, M := Finset.sum_le_sum (fun a _ => h a)
    _ = M * Fintype.card α := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

theorem sq_tail {α : Type} [Fintype α] (h : α → ℝ) (p : α → Prop) [DecidablePred p] {g : ℝ}
    (hg : 0 ≤ g) (hp : ∀ w, p w → h w ≤ -g) :
    fracOf p * g ^ 2 ≤ avgOf (fun w => h w ^ 2) := by
  have hl := lower_tail (fun (_ : Unit) w => h w)
    (fun a b hab => absurd (Subsingleton.elim a b) hab) (univ.filter p) g hg
    (fun w hw => by simpa using hp w (mem_filter.mp hw).2)
  simp only [Finset.univ_unique, Finset.sum_singleton] at hl
  unfold fracOf avgOf
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hl (Nat.cast_nonneg _)

theorem frac_union {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] (P : ι → α → Prop)
    [∀ i, DecidablePred (P i)] [DecidablePred fun w => ∃ i, P i w] :
    fracOf (fun w => ∃ i, P i w) ≤ ∑ i, fracOf (P i) := by
  unfold fracOf
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h1 : univ.filter (fun w => ∃ i, P i w) ⊆ univ.biUnion (fun i => univ.filter (P i)) := by
    intro w hw
    obtain ⟨i, hi⟩ := (mem_filter.mp hw).2
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  calc ((univ.filter fun w => ∃ i, P i w).card : ℝ)
      ≤ ((univ.biUnion fun i => univ.filter (P i)).card : ℝ) := by
        exact_mod_cast card_le_card h1
    _ ≤ ∑ i, ((univ.filter (P i)).card : ℝ) := by
        exact_mod_cast card_biUnion_le

section Pivots

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {n : ℕ}

noncomputable def scoreK (I : (Fin n → K) → K → ℝ) (A₀ A₁ : Fin n → K) (i : Fin n) (u v : K)
    (b : Bool) : ℝ :=
  ∑ t ∈ univ.filter (fun t : K => t ≠ 0), I (pointK A₀ A₁ i t) (u + t * (v + bitK b))

noncomputable def gapK (I : (Fin n → K) → K → ℝ) (x : Fin n → Bool) (i : Fin n)
    (w : (Fin n → K) × (Fin n → K)) : ℝ :=
  scoreK I w.1 w.2 i (tagK w.1 x) (tagK w.2 x) (x i) -
    scoreK I w.1 w.2 i (tagK w.1 x) (tagK w.2 x) (!x i)

noncomputable def probeK (I : (Fin n → K) → K → ℝ) (x : Fin n → Bool) (δ t : K)
    (z : Fin n → K) : ℝ :=
  I z (tagK z x) - I z (tagK z x + t * δ)

noncomputable def uK (I : (Fin n → K) → K → ℝ) (x : Fin n → Bool) : ℝ :=
  ((Fintype.card K : ℝ) - 1) * avgOf (fun z => I z (tagK z x))

noncomputable def vK (I : (Fin n → K) → K → ℝ) (x : Fin n → Bool) : ℝ :=
  avgOf (fun z => ∑ j ∈ univ.filter (fun j => j ≠ tagK z x), I z j)

theorem sum_nz (F : K → ℝ) :
    ∑ t ∈ univ.filter (fun t : K => t ≠ 0), F t = ∑ t : {t : K // t ≠ 0}, F t.val :=
  Finset.sum_subtype _ (fun t => by simp) F

theorem sum_nz_const (c : ℝ) :
    ∑ _t : {t : K // t ≠ 0}, c = ((Fintype.card K : ℝ) - 1) * c := by
  have h1 : 1 ≤ Fintype.card K := Fintype.card_pos
  rw [← sum_nz (fun _ => c), Finset.sum_const, filter_ne' univ (0 : K),
    card_erase_of_mem (mem_univ _), Finset.card_univ, nsmul_eq_mul, Nat.cast_sub h1,
    Nat.cast_one]

theorem sum_shift {c : K} (hc : c ≠ 0) (a : K) (F : K → ℝ) :
    ∑ t : {t : K // t ≠ 0}, F (a + t.val * c) =
      ∑ j ∈ univ.filter (fun j => j ≠ a), F j := by
  rw [← sum_nz (fun t => F (a + t * c))]
  refine Finset.sum_nbij' (fun t => a + t * c) (fun j => (j - a) / c) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    simp only [mem_filter, mem_univ, true_and] at ht ⊢
    intro h
    apply ht
    have h2 : t * c = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_right hc
  · intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    exact div_ne_zero (sub_ne_zero.mpr hj) hc
  · intro t _
    rw [show a + t * c - a = t * c by ring]
    exact mul_div_cancel_right₀ t hc
  · intro j _
    rw [div_mul_cancel₀ _ hc]
    ring
  · intro t _
    rfl

omit [DecidableEq K] in
theorem sum_point (i : Fin n) (t : K) (F : (Fin n → K) → ℝ) :
    ∑ w : (Fin n → K) × (Fin n → K), F (pointK w.1 w.2 i t) =
      Fintype.card (Fin n → K) * ∑ z, F z := by
  have h : ∀ B : Fin n → K, ∑ A : Fin n → K, F (pointK A B i t) = ∑ z, F z := fun B =>
    Fintype.sum_equiv (Equiv.addRight (fun l => t * (B l + unitK i l))) _ _ (fun _ => rfl)
  calc ∑ w : (Fin n → K) × (Fin n → K), F (pointK w.1 w.2 i t)
      = ∑ B : Fin n → K, ∑ A : Fin n → K, F (pointK A B i t) :=
        Fintype.sum_prod_type_right' (fun A B => F (pointK A B i t))
    _ = ∑ _B : Fin n → K, ∑ z, F z := Finset.sum_congr rfl (fun B _ => h B)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

omit [DecidableEq K] in
theorem sum_pair (i : Fin n) {t u : K} (h : t ≠ u) (F G : (Fin n → K) → ℝ) :
    ∑ w : (Fin n → K) × (Fin n → K), F (pointK w.1 w.2 i t) * G (pointK w.1 w.2 i u) =
      (∑ z, F z) * ∑ z, G z := by
  calc _ = ∑ p : (Fin n → K) × (Fin n → K), F p.1 * G p.2 :=
        Fintype.sum_equiv (twoPoints (unitK i) t u h) _ (fun p => F p.1 * G p.2)
          (fun _ => rfl)
    _ = ∑ a, ∑ b, F a * G b := Fintype.sum_prod_type' (fun a b => F a * G b)
    _ = _ := (Finset.sum_mul_sum _ _ _ _).symm

theorem gapK_eq (I : (Fin n → K) → K → ℝ) (x : Fin n → Bool) (i : Fin n)
    (w : (Fin n → K) × (Fin n → K)) :
    gapK I x i w = ∑ t : {t : K // t ≠ 0},
      probeK I x (bitK (!x i) - bitK (x i)) t.val (pointK w.1 w.2 i t.val) := by
  unfold gapK scoreK
  rw [← Finset.sum_sub_distrib, sum_nz]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  unfold probeK
  rw [correct, show tagK w.1 x + t.val * (tagK w.2 x + bitK (x i)) +
      t.val * (bitK (!x i) - bitK (x i)) = tagK w.1 x + t.val * (tagK w.2 x + bitK (!x i)) by
    ring]

theorem probe_var {Z S : Type} [Fintype Z] [Fintype S] [Nonempty Z] (φ : S → Z × Z → Z)
    (f : S → Z → ℝ)
    (marg : ∀ t (F : Z → ℝ), ∑ w, F (φ t w) = Fintype.card Z * ∑ z, F z)
    (pair : ∀ t u, t ≠ u → ∀ F G : Z → ℝ,
      ∑ w, F (φ t w) * G (φ u w) = (∑ z, F z) * ∑ z, G z) :
    ∑ w, (∑ t, f t (φ t w) - ∑ t, (∑ z, f t z) / Fintype.card Z) ^ 2 ≤
      ∑ t, ∑ w, (f t (φ t w)) ^ 2 := by
  have hZr : (0 : ℝ) < Fintype.card Z := by exact_mod_cast Fintype.card_pos
  have hcm : ∀ t, (∑ z, f t z) / Fintype.card Z * Fintype.card Z = ∑ z, f t z :=
    fun t => div_mul_cancel₀ _ hZr.ne'
  have hm : ∀ t, ∑ z, (f t z - (∑ z, f t z) / Fintype.card Z) = 0 := by
    intro t
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm,
      hcm, sub_self]
  have orth : ∀ t u, t ≠ u → ∑ w, (f t (φ t w) - (∑ z, f t z) / Fintype.card Z) *
      (f u (φ u w) - (∑ z, f u z) / Fintype.card Z) = 0 := by
    intro t u htu
    exact (pair t u htu (fun z => f t z - (∑ z, f t z) / Fintype.card Z)
      (fun z => f u z - (∑ z, f u z) / Fintype.card Z)).trans (by rw [hm t, zero_mul])
  have hcent : ∀ t, ∑ w, (f t (φ t w) - (∑ z, f t z) / Fintype.card Z) ^ 2 ≤
      ∑ w, (f t (φ t w)) ^ 2 := by
    intro t
    refine centering (fun w => f t (φ t w)) _ ?_
    rw [marg t (f t), Fintype.card_prod, Nat.cast_mul]
    linear_combination (-(Fintype.card Z : ℝ)) * hcm t
  calc ∑ w, (∑ t, f t (φ t w) - ∑ t, (∑ z, f t z) / Fintype.card Z) ^ 2
      = ∑ w, (∑ t, (f t (φ t w) - (∑ z, f t z) / Fintype.card Z)) ^ 2 := by
        simp only [Finset.sum_sub_distrib]
    _ = ∑ t, ∑ w, (f t (φ t w) - (∑ z, f t z) / Fintype.card Z) ^ 2 :=
        orthogonal_sum (fun t w => f t (φ t w) - (∑ z, f t z) / Fintype.card Z) orth
    _ ≤ ∑ t, ∑ w, (f t (φ t w)) ^ 2 := Finset.sum_le_sum (fun t _ => hcent t)

theorem probe_bound (I : (Fin n → K) → K → ℝ) (h0 : ∀ z j, 0 ≤ I z j)
    (h1 : ∀ z j, I z j ≤ 1) (x : Fin n → Bool) (i : Fin n) (δ : K) (hδ : δ ≠ 0) :
    ∑ w : (Fin n → K) × (Fin n → K),
        (∑ t : {t : K // t ≠ 0}, probeK I x δ t.val (pointK w.1 w.2 i t.val) -
          (uK I x - vK I x)) ^ 2 ≤
      Fintype.card ((Fin n → K) × (Fin n → K)) * (uK I x + vK I x) := by
  have hZr : (Fintype.card (Fin n → K) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have e1 : ∑ _t : {t : K // t ≠ 0}, ∑ z, I z (tagK z x) =
      ((Fintype.card K : ℝ) - 1) * ∑ z, I z (tagK z x) := sum_nz_const _
  have e2 : ∑ t : {t : K // t ≠ 0}, ∑ z, I z (tagK z x + t.val * δ) =
      ∑ z, ∑ j ∈ univ.filter (fun j => j ≠ tagK z x), I z j :=
    Finset.sum_comm.trans (Finset.sum_congr rfl (fun z _ => sum_shift hδ (tagK z x) (I z)))
  have hc : ∑ t : {t : K // t ≠ 0}, (∑ z, probeK I x δ t.val z) / Fintype.card (Fin n → K) =
      uK I x - vK I x := by
    rw [← Finset.sum_div]
    simp only [probeK, Finset.sum_sub_distrib]
    rw [e1, e2]
    simp only [uK, vK, avgOf]
    ring
  have hpv := probe_var (fun (t : {t : K // t ≠ 0}) (w : (Fin n → K) × (Fin n → K)) =>
      pointK w.1 w.2 i t.val) (fun t z => probeK I x δ t.val z)
      (fun t F => sum_point i t.val F)
      (fun t u htu F G => sum_pair i (fun h => htu (Subtype.ext h)) F G)
  rw [hc] at hpv
  have hsum : ∑ t : {t : K // t ≠ 0}, ∑ w : (Fin n → K) × (Fin n → K),
      (I (pointK w.1 w.2 i t.val) (tagK (pointK w.1 w.2 i t.val) x) +
        I (pointK w.1 w.2 i t.val) (tagK (pointK w.1 w.2 i t.val) x + t.val * δ)) =
      Fintype.card (Fin n → K) * (((Fintype.card K : ℝ) - 1) * ∑ z, I z (tagK z x) +
        ∑ z, ∑ j ∈ univ.filter (fun j => j ≠ tagK z x), I z j) := by
    rw [← e1, ← e2, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [sum_point i t.val (fun z => I z (tagK z x) + I z (tagK z x + t.val * δ)),
      Finset.sum_add_distrib]
  calc _ ≤ _ := hpv
    _ ≤ ∑ t : {t : K // t ≠ 0}, ∑ w : (Fin n → K) × (Fin n → K),
        (I (pointK w.1 w.2 i t.val) (tagK (pointK w.1 w.2 i t.val) x) +
          I (pointK w.1 w.2 i t.val) (tagK (pointK w.1 w.2 i t.val) x + t.val * δ)) := by
        refine Finset.sum_le_sum (fun t _ => Finset.sum_le_sum (fun w _ => ?_))
        exact single_probe (h0 _ _) (h1 _ _) (h0 _ _) (h1 _ _)
    _ = _ := hsum
    _ = Fintype.card ((Fin n → K) × (Fin n → K)) * (uK I x + vK I x) := by
        rw [Fintype.card_prod, Nat.cast_mul]
        simp only [uK, vK, avgOf]
        field_simp

theorem pivot_var (I : (Fin n → K) → K → ℝ) (h0 : ∀ z j, 0 ≤ I z j)
    (h1 : ∀ z j, I z j ≤ 1) (x : Fin n → Bool) (i : Fin n) :
    avgOf (fun w => (gapK I x i w - (uK I x - vK I x)) ^ 2) ≤ uK I x + vK I x := by
  have hΩ : (0 : ℝ) < Fintype.card ((Fin n → K) × (Fin n → K)) := by
    exact_mod_cast Fintype.card_pos
  unfold avgOf
  rw [div_le_iff₀ hΩ, mul_comm]
  simp only [gapK_eq]
  exact probe_bound I h0 h1 x i _ (bitK_not_sub_ne (x i))

theorem pivot_tail_mul (I : (Fin n → K) → K → ℝ) (h0 : ∀ z j, 0 ≤ I z j)
    (h1 : ∀ z j, I z j ≤ 1) (x : Fin n → Bool) (i : Fin n) {c : ℝ}
    (hle : vK I x ≤ uK I x) (hc : c ≤ (uK I x - vK I x) / 2) :
    fracOf (fun w => gapK I x i w ≤ c) * ((uK I x - vK I x) / 2) ^ 2 ≤ uK I x + vK I x := by
  refine (sq_tail (fun w => gapK I x i w - (uK I x - vK I x)) (fun w => gapK I x i w ≤ c)
    (by linarith) (fun w hw => ?_)).trans (pivot_var I h0 h1 x i)
  have hw' : gapK I x i w ≤ c := hw
  show gapK I x i w - (uK I x - vK I x) ≤ -((uK I x - vK I x) / 2)
  linarith

theorem pivot_kappa (I : (Fin n → K) → K → ℝ) (h0 : ∀ z j, 0 ≤ I z j)
    (h1 : ∀ z j, I z j ≤ 1) (x : Fin n → Bool) {η M c : ℝ} (hη : 0 < η) (hM0 : 0 < M)
    (hM : ∀ z, ∑ j, I z j ≤ M) (hgap : (1 + η) * M ≤ uK I x) (hc : 2 * c ≤ η * M) :
    fracOf (fun w => ∃ i, gapK I x i w ≤ c) ≤ n * (8 / ((η / (1 + η)) ^ 2 * uK I x)) := by
  have hV : vK I x ≤ M := avgOf_le _ M
    (fun z => (Finset.sum_le_univ_sum_of_nonneg (fun j => h0 z j)).trans (hM z))
  have hηM := mul_pos hη hM0
  have hU : 0 < uK I x := by linarith
  have hlt : vK I x < uK I x := by linarith
  have hc' : c ≤ (uK I x - vK I x) / 2 := by linarith
  have h1η : (0 : ℝ) < 1 + η := by linarith
  have hκ : 0 < η / (1 + η) := div_pos hη h1η
  have hpos : 0 < (η / (1 + η)) ^ 2 * uK I x := mul_pos (pow_pos hκ 2) hU
  have e : 1 - η / (1 + η) = 1 / (1 + η) := by
    rw [eq_div_iff h1η.ne', sub_mul, div_mul_cancel₀ _ h1η.ne']
    ring
  have hV' : vK I x ≤ (1 - η / (1 + η)) * uK I x := by
    rw [e, one_div, ← div_eq_inv_mul, le_div_iff₀ h1η]
    nlinarith [mul_le_mul_of_nonneg_right hV hη.le]
  have each : ∀ i, fracOf (fun w => gapK I x i w ≤ c) ≤ 8 / ((η / (1 + η)) ^ 2 * uK I x) := by
    intro i
    have ht := pivot_tail_mul I h0 h1 x i hlt.le hc'
    have := tail_constant (fracOf_nonneg _) hU hκ hV' ht
    rw [le_div_iff₀ hpos]
    linarith
  refine (frac_union (fun i w => gapK I x i w ≤ c)).trans ?_
  calc ∑ i, fracOf (fun w => gapK I x i w ≤ c)
      ≤ ∑ _i : Fin n, 8 / ((η / (1 + η)) ^ 2 * uK I x) := Finset.sum_le_sum (fun i _ => each i)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end Pivots

end B0016
