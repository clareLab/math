module

public import B0105.Multilinear.Character
public import Mathlib.Algebra.Order.BigOperators.Expect

@[expose] public section

namespace B0105

open B0057

open Finset Function
open scoped BigOperators

noncomputable section

variable {ι V : Type*} [DecidableEq ι] [AddCommGroup V] [Fintype V]

def convolution (c : ι) (f : (ι → V) → ℝ) (x : ι → V) : ℝ :=
  𝔼 y, f (update x c (x c + y)) * f (update x c y)

def iteratedConvolution (cs : List ι) (f : (ι → V) → ℝ) : (ι → V) → ℝ :=
  cs.foldl (fun g c => convolution c g) f

theorem iteratedConvolution_nil (f : (ι → V) → ℝ) : iteratedConvolution [] f = f := rfl

theorem iteratedConvolution_cons (c : ι) (cs : List ι) (f : (ι → V) → ℝ) :
    iteratedConvolution (c :: cs) f = iteratedConvolution cs (convolution c f) := rfl

theorem iteratedConvolution_append_singleton (cs : List ι) (c : ι) (f : (ι → V) → ℝ) :
    iteratedConvolution (cs ++ [c]) f = convolution c (iteratedConvolution cs f) := by
  simp [iteratedConvolution, List.foldl_append]

theorem expect_add_left {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M] (a : V) (F : V → M) :
    𝔼 y, F (a + y) = 𝔼 y, F y :=
  Fintype.expect_equiv (Equiv.addLeft a) _ _ fun _ => rfl

theorem convolution_nonneg {f : (ι → V) → ℝ} (hf : ∀ x, 0 ≤ f x) (c : ι) (x : ι → V) :
    0 ≤ convolution c f x :=
  expect_nonneg fun _ _ => mul_nonneg (hf _) (hf _)

theorem convolution_le_one {f : (ι → V) → ℝ} (hf : ∀ x, 0 ≤ f x) (hf' : ∀ x, f x ≤ 1)
    (c : ι) (x : ι → V) : convolution c f x ≤ 1 :=
  (expect_le_expect (g := fun _ => (1 : ℝ)) fun y _ => by
    nlinarith [hf' (update x c (x c + y)), hf (update x c (x c + y)), hf' (update x c y),
      hf (update x c y)]).trans (Fintype.expect_const (1 : ℝ)).le

theorem convolution_mono {f f' : (ι → V) → ℝ} (h0 : ∀ x, 0 ≤ f' x) (h : ∀ x, f' x ≤ f x)
    (c : ι) (x : ι → V) : convolution c f' x ≤ convolution c f x :=
  expect_le_expect fun _ _ => mul_le_mul (h _) (h _) (h0 _) ((h0 _).trans (h _))

theorem iteratedConvolution_nonneg (cs : List ι) {f : (ι → V) → ℝ} (hf : ∀ x, 0 ≤ f x)
    (x : ι → V) : 0 ≤ iteratedConvolution cs f x := by
  induction cs generalizing f with
  | nil => exact hf x
  | cons c cs ih => exact ih (convolution_nonneg hf c)

theorem iteratedConvolution_le_one (cs : List ι) {f : (ι → V) → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hf' : ∀ x, f x ≤ 1) (x : ι → V) : iteratedConvolution cs f x ≤ 1 := by
  induction cs generalizing f with
  | nil => exact hf' x
  | cons c cs ih => exact ih (convolution_nonneg hf c) (convolution_le_one hf hf' c)

theorem iteratedConvolution_mono (cs : List ι) {f f' : (ι → V) → ℝ} (h0 : ∀ x, 0 ≤ f' x)
    (h : ∀ x, f' x ≤ f x) (x : ι → V) :
    iteratedConvolution cs f' x ≤ iteratedConvolution cs f x := by
  induction cs generalizing f f' with
  | nil => exact h x
  | cons c cs ih => exact ih (convolution_nonneg h0 c) (convolution_mono h0 h c)

section Average

variable [Fintype ι]

theorem expect_convolution (c : ι) (f : (ι → V) → ℝ) :
    𝔼 x, convolution c f x = 𝔼 x, (𝔼 t, f (update x c t)) ^ 2 := by
  rw [expect_eq_expect_update _ c]
  refine expect_congr rfl fun x _ => ?_
  have e : ∀ s, convolution c f (update x c s) =
      𝔼 y, f (update x c (s + y)) * f (update x c y) := fun s => by
    simp only [convolution, update_self, update_idem]
  simp only [e]
  rw [expect_comm, sq, Finset.expect_mul]
  refine expect_congr rfl fun y _ => ?_
  rw [← Finset.expect_mul univ (fun s => f (update x c (s + y))) (f (update x c y))]
  have h := expect_add_right (fun t => f (update x c t)) y
  rw [h, mul_comm]

theorem sq_expect_le_expect_convolution (c : ι) (f : (ι → V) → ℝ) :
    (𝔼 x, f x) ^ 2 ≤ 𝔼 x, convolution c f x := by
  rw [expect_convolution, expect_eq_expect_update f c]
  exact sq_expect_le_expect_sq _

theorem pow_expect_le_expect_iteratedConvolution (cs : List ι) {f : (ι → V) → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    (𝔼 x, f x) ^ 2 ^ cs.length ≤ 𝔼 x, iteratedConvolution cs f x := by
  induction cs generalizing f with
  | nil => simp [iteratedConvolution_nil]
  | cons c cs ih =>
    rw [iteratedConvolution_cons, List.length_cons, pow_succ', pow_mul]
    refine le_trans ?_ (ih (convolution_nonneg hf c))
    exact pow_le_pow_left₀ (sq_nonneg _) (sq_expect_le_expect_convolution c f) _

end Average

section Comparison

variable [Fintype ι]

def sliceAverage (S : Finset ι) (F : (ι → V) → ℝ) (x : ι → V) : ℝ :=
  𝔼 z, F (S.piecewise z x)

theorem sliceAverage_empty (F : (ι → V) → ℝ) (x : ι → V) : sliceAverage ∅ F x = F x := by
  unfold sliceAverage
  simp only [piecewise_empty]
  exact Fintype.expect_const _

theorem expect_sliceAverage_update {S : Finset ι} {c : ι} (hc : c ∉ S) (F : (ι → V) → ℝ)
    (x : ι → V) : 𝔼 t, sliceAverage S F (update x c t) = sliceAverage (insert c S) F x := by
  unfold sliceAverage
  conv_rhs => rw [expect_eq_expect_update _ c]
  rw [expect_comm]
  refine expect_congr rfl fun z _ => expect_congr rfl fun t _ => ?_
  rw [piecewise_insert, piecewise_update_of_notMem_left hc, update_self,
    piecewise_update_right_of_notMem hc]

omit [AddCommGroup V] in
theorem sliceAverage_eq_expect {S I : Finset ι} (hIS : I ⊆ S) {F : (ι → V) → ℝ}
    (hF : ∀ x x', (∀ i ∈ I, x i = x' i) → F x = F x') (x : ι → V) :
    sliceAverage S F x = 𝔼 z, F z :=
  expect_congr rfl fun _ _ => hF _ _ fun _ hi => piecewise_eq_of_mem _ _ _ (hIS hi)

omit [Fintype ι] in
theorem convolution_sub_le {F F' : (ι → V) → ℝ} (h : ∀ x, F' x ≤ F x)
    (h1 : ∀ x, F x ≤ 1) (c : ι) (x : ι → V) :
    convolution c F x - convolution c F' x ≤ 2 * 𝔼 t, (F (update x c t) - F' (update x c t)) := by
  unfold convolution
  rw [← expect_sub_distrib]
  have e := expect_add_left (x c) fun t => F (update x c t) - F' (update x c t)
  calc 𝔼 y, (F (update x c (x c + y)) * F (update x c y) -
        F' (update x c (x c + y)) * F' (update x c y)) ≤
      𝔼 y, ((F (update x c (x c + y)) - F' (update x c (x c + y))) +
        (F (update x c y) - F' (update x c y))) := by
        refine expect_le_expect fun y _ => ?_
        set a := update x c (x c + y)
        set b := update x c y
        have e1 : F a * F b - F' a * F' b = (F a - F' a) * F b + F' a * (F b - F' b) := by ring
        rw [e1]
        have ha := sub_nonneg.2 (h a)
        have hb := sub_nonneg.2 (h b)
        nlinarith [mul_nonneg ha (sub_nonneg.2 (h1 b)),
          mul_nonneg hb (sub_nonneg.2 ((h a).trans (h1 a)))]
    _ = 2 * 𝔼 t, (F (update x c t) - F' (update x c t)) := by
        rw [expect_add_distrib, e, two_mul]

theorem iteratedConvolution_sub_le {cs : List ι} (hcs : cs.Nodup) {f f' : (ι → V) → ℝ}
    (h0 : ∀ x, 0 ≤ f' x) (h : ∀ x, f' x ≤ f x) (h1 : ∀ x, f x ≤ 1) (x : ι → V) :
    iteratedConvolution cs f x - iteratedConvolution cs f' x ≤
      2 ^ cs.length * sliceAverage cs.toFinset (fun z => f z - f' z) x := by
  induction cs using List.reverseRecOn generalizing x with
  | nil => simp [iteratedConvolution_nil, sliceAverage_empty]
  | append_singleton cs c ih =>
    have hnd : (c :: cs).Nodup := by
      have h' := List.nodup_append_comm.1 hcs
      simpa using h'
    obtain ⟨hc', hcs'⟩ := List.nodup_cons.1 hnd
    have hc : c ∉ cs.toFinset := fun h' => hc' (List.mem_toFinset.1 h')
    have ih' := ih hcs'
    have ht : (cs ++ [c]).toFinset = insert c cs.toFinset := by
      ext i
      simp
    rw [iteratedConvolution_append_singleton, iteratedConvolution_append_singleton,
      List.length_append, List.length_singleton, ht, ← expect_sliceAverage_update hc]
    calc _ ≤ 2 * 𝔼 t, (iteratedConvolution cs f (update x c t) -
          iteratedConvolution cs f' (update x c t)) :=
          convolution_sub_le
            (iteratedConvolution_mono cs h0 h) (iteratedConvolution_le_one cs
              (fun z => (h0 z).trans (h z)) h1) c x
      _ ≤ 2 * 𝔼 t, (2 ^ cs.length *
          sliceAverage cs.toFinset (fun z => f z - f' z) (update x c t)) :=
          mul_le_mul_of_nonneg_left (expect_le_expect fun t _ => ih' _) (by norm_num)
      _ = _ := by
          rw [← Finset.mul_expect, pow_succ]
          ring

omit [Fintype ι] in
theorem eq_zero_of_iteratedConvolution_pos {H : Type*} [AddCommGroup H] {A : (ι → V) → H}
    {cs : List ι} (hA : ∀ c ∈ cs, ∀ x s t, A (update x c (s + t)) =
      A (update x c s) + A (update x c t))
    {f : (ι → V) → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf : ∀ x, 0 < f x → A x = 0) (x : ι → V)
    (hx : 0 < iteratedConvolution cs f x) : A x = 0 := by
  induction cs generalizing f with
  | nil => exact hf x hx
  | cons c cs ih =>
    refine ih (fun d hd => hA d (List.mem_cons_of_mem c hd)) (convolution_nonneg hf0 c)
      (fun z hz => ?_) hx
    obtain ⟨y, hy⟩ : ∃ y, 0 < f (update z c (z c + y)) * f (update z c y) := by
      by_contra hne
      simp only [not_exists, not_lt] at hne
      exact absurd ((expect_le_expect (g := fun _ => (0 : ℝ)) fun y _ => hne y).trans
        (Fintype.expect_const (0 : ℝ)).le) (not_le.2 hz)
    have ha := hf0 (update z c (z c + y))
    have hb := hf0 (update z c y)
    have hpa : 0 < f (update z c (z c + y)) := lt_of_le_of_ne ha fun h => by
      rw [← h, zero_mul] at hy; exact lt_irrefl 0 hy
    have hpb : 0 < f (update z c y) := lt_of_le_of_ne hb fun h => by
      rw [← h, mul_zero] at hy; exact lt_irrefl 0 hy
    have e := hA c (by simp) z (z c) y
    rw [update_eq_self, hf _ hpa, hf _ hpb, add_zero] at e
    exact e.symm

end Comparison

end

end B0105
